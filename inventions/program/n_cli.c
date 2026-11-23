#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#include "n_program.h"
#include "n_cli_sha256.h"

#ifndef N_INSPECT_ONLY
#include "n_embedded.h"
#include <sys/file.h>
#endif
#include <ctype.h>
#include <sys/wait.h>

extern int n_compiler_main(int argc, char **argv);

enum {
    SOURCE_LIMIT = 1024 * 1024,
    INSPECTION_LIMIT = 24 * 1024 * 1024,
    COMMAND_LIMIT = 2 * SOURCE_LIMIT + 4096,
};

static const char usage[] =
    "Usage:\n"
    "  N                   Start an interactive session on stdin and stdout\n"
#ifndef N_INSPECT_ONLY
    "  N pack INPUT|- -o FILE.n\n"
#endif
    "  N inspect FILE.n\n"
#ifndef N_INSPECT_ONLY
    "  N edit FILE.n /PATH (--atom VALUE | --text VALUE | --form VALUE)"
    " [-o FILE.n] [--expect REVISION]\n"
    "  N build FILE.n -o OUTPUT [--target native|model|manifest]\n"
    "  N run FILE.n [-- ARGS...]\n"
#endif
    ;

typedef struct {
    unsigned char *bytes;
    size_t size;
} Bytes;

static const char *scratch;
static pid_t scratch_owner;
static const char *const scratch_files[] = {
    "input", "object", "report", "patch", "program.s", "executable",
    "runtime.o", "entry.o",
};

static _Noreturn void error(const char *message) {
    fprintf(stderr, "N: %s\n", message);
    exit(2);
}

static _Noreturn void system_error(const char *operation, const char *path) {
    int problem = errno;
    fprintf(stderr, "N: %s %s: %s\n", operation, path, strerror(problem));
    exit(2);
}

static const char *scratch_path(const char *name) {
    return rt_join(scratch, rt_join("/", name));
}

static void remove_scratch(void) {
    if (getpid() != scratch_owner) return;
    for (size_t i = 0; i < sizeof(scratch_files) / sizeof(*scratch_files); ++i)
        unlink(scratch_path(scratch_files[i]));
    rmdir(scratch);
}

static const char *parent_directory(const char *path) {
    const char *slash = strrchr(path, '/');
    if (!slash) return ".";
    if (slash == path) return "/";
    return rt_slice(path, 0, slash - path);
}

static void make_scratch(const char *output) {
    const char *parent = output ? parent_directory(output) : getenv("TMPDIR");
    if (!parent || !*parent) parent = "/tmp";
    char *template = (char *)rt_join(parent, "/.n-stage-XXXXXX");
    if (!mkdtemp(template)) system_error("create temporary directory in", parent);
    scratch = template;
    scratch_owner = getpid();
    if (atexit(remove_scratch) != 0) {
        rmdir(scratch);
        error("cannot register temporary directory cleanup");
    }
}

static Bytes read_stream(FILE *stream, size_t limit, const char *name) {
    unsigned char *bytes = rt_allocate(limit + 1);
    size_t size = fread(bytes, 1, limit + 1, stream);
    if (ferror(stream)) system_error("read", name);
    if (size > limit) error("input exceeds its size limit");
    return (Bytes){bytes, size};
}

static Bytes read_file(const char *path, size_t limit) {
    off_t size;
    FILE *input = rt_blob_open(path, &size);
    if (!input) system_error("open regular file", path);
    if (size < 0 || (uintmax_t)size > limit) error("input exceeds its size limit");
    Bytes bytes = read_stream(input, (size_t)size, path);
    if (fclose(input) != 0) system_error("close", path);
    if (bytes.size != (size_t)size) error("file changed while it was being read");
    return bytes;
}

static void write_bytes(const char *path, const void *bytes, size_t size) {
    FILE *file = fopen(path, "wb");
    if (!file) system_error("create", path);
    bool wrote = fwrite(bytes, 1, size, file) == size;
    if (fclose(file) != 0 || !wrote) system_error("write", path);
}

static Bytes snapshot(const char *path, bool binary) {
    size_t limit = binary ? RT_BLOB_LIMIT : SOURCE_LIMIT;
    Bytes bytes = !binary && strcmp(path, "-") == 0
        ? read_stream(stdin, limit, "stdin")
        : read_file(path, limit);
    if (binary && (bytes.size < sizeof(rt_blob_magic) ||
                   memcmp(bytes.bytes, rt_blob_magic, sizeof(rt_blob_magic) - 1) != 0))
#ifdef N_INSPECT_ONLY
        error("expected a binary .n object");
#else
        error("expected a binary .n object; use N pack to import source");
#endif
    write_bytes(scratch_path("input"), bytes.bytes, bytes.size);
    return bytes;
}

static int wait_child(pid_t child) {
    int status;
    while (waitpid(child, &status, 0) < 0)
        if (errno != EINTR) system_error("wait for", "child process");
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    if (WIFSIGNALED(status)) return 128 + WTERMSIG(status);
    return 2;
}

static void compile_object(char **arguments, int count) {
    pid_t child = fork();
    if (child < 0) system_error("start", "N compiler");
    if (child == 0) _exit(n_compiler_main(count, arguments));
    int status = wait_child(child);
    if (status != 0) exit(status);
}

#ifndef N_INSPECT_ONLY
typedef enum { OBJECT, EXECUTABLE, INTERMEDIATE } OutputKind;

static int execute(char **arguments) {
    pid_t child = fork();
    if (child < 0) system_error("start", arguments[0]);
    if (child == 0) {
        execvp(arguments[0], arguments);
        system_error("execute", arguments[0]);
    }
    return wait_child(child);
}

static void emit_object(const char *input, const char *output, const char *mode) {
    if (mode) {
        char *emit[] = {(char *)"N", (char *)mode, (char *)input, (char *)output, NULL};
        compile_object(emit, 4);
    } else {
        char *emit[] = {(char *)"N", (char *)input, (char *)output, NULL};
        compile_object(emit, 3);
    }
}

static void link_object(const char *input) {
    const char *assembly = scratch_path("program.s");
    const char *runtime = scratch_path("runtime.o");
    const char *entry = scratch_path("entry.o");
    emit_object(input, assembly, "--arm64");

    write_bytes(runtime, n_runtime_object, sizeof(n_runtime_object));
    write_bytes(entry, n_entry_object, sizeof(n_entry_object));
    const char *cc = getenv("CC");
    if (!cc || !*cc) cc = "cc";
    char *link[] = {
        (char *)cc, (char *)"-arch", (char *)"arm64",
        (char *)assembly, (char *)runtime, (char *)entry,
        (char *)"-o", (char *)scratch_path("executable"), NULL,
    };
    int status = execute(link);
    if (status != 0) exit(status);
}

static void check_object(const char *input) {
    NTree object = rt_read_blob(input);
    const char *kind = rt_text(rt_at(object, 0));
    if (strcmp(kind, "program") == 0) {
        link_object(input);
        return;
    }
    const char *mode = strcmp(kind, "application") == 0 ? "--desktop" : "--project";
    emit_object(input, scratch_path("report"), mode);
}

static void protect_input(const char *input, const char *output) {
    if (strcmp(input, "-") != 0 && rt_same_file(input, output))
        error("the input and output refer to the same file");
}

static void publish(const char *candidate, const char *output, const Bytes *previous, OutputKind kind) {
    const char *parent = parent_directory(output);
    int directory = open(parent, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (directory < 0) system_error("open directory", parent);
    while (flock(directory, LOCK_EX) < 0)
        if (errno != EINTR) system_error("lock directory", parent);

    struct stat current;
    bool exists = lstat(output, &current) == 0;
    if (!exists && errno != ENOENT) system_error("inspect", output);
    if (exists && !S_ISREG(current.st_mode)) error("output must be a regular file");
    if (previous) {
        if (!exists) error("object changed during the edit; inspect it and retry");
        Bytes live = read_file(output, RT_BLOB_LIMIT);
        bool matches = live.size == previous->size &&
            memcmp(live.bytes, previous->bytes, live.size) == 0;
        free(live.bytes);
        if (!matches) error("object changed during the edit; inspect it and retry");
    } else if (kind == OBJECT) {
        if (exists) error("output already exists; edit the object in place or choose a new path");
    } else if (exists && rt_is_blob(output)) {
        error("a build cannot replace a binary .n object");
    } else if (exists && kind == EXECUTABLE && !(current.st_mode & (S_IXUSR | S_IXGRP | S_IXOTH))) {
        error("output already exists and is not a replaceable executable");
    }
    if (rename(candidate, output) != 0) system_error("publish", output);
    close(directory);
}

static int pack(const char *input, const char *output) {
    protect_input(input, output);
    make_scratch(output);
    Bytes source = snapshot(input, false);
    free(source.bytes);
    const char *object = scratch_path("object");
    char *parse[] = {(char *)"N", (char *)"--pack", (char *)scratch_path("input"), (char *)object, NULL};
    compile_object(parse, 4);
    check_object(object);
    publish(object, output, NULL, OBJECT);
    return 0;
}
#endif

static int inspect(const char *input) {
    make_scratch(NULL);
    Bytes object = snapshot(input, true);
    char revision[65];
    n_cli_sha256(object.bytes, object.size, revision);
    free(object.bytes);
    const char *report = scratch_path("report");
    char *describe[] = {(char *)"N", (char *)"--inspect", (char *)scratch_path("input"), (char *)report, NULL};
    compile_object(describe, 4);
    Bytes json = read_file(report, INSPECTION_LIMIT);
    if (!json.size || json.bytes[0] != '{') error("compiler did not produce an object description");
    if (printf("{\"revision\":\"%s\",", revision) < 0 ||
        fwrite(json.bytes + 1, 1, json.size - 1, stdout) != json.size - 1 ||
        fflush(stdout) != 0)
        system_error("write", "stdout");
    free(json.bytes);
    return 0;
}

#ifndef N_INSPECT_ONLY
static void write_patch(const char *mode, const char *value) {
    const char *path = scratch_path("patch");
    size_t size = strlen(value);
    if (size > SOURCE_LIMIT) error("edit exceeds the source size limit");
    if (strcmp(mode, "--form") == 0) {
        while (isspace((unsigned char)*value)) ++value;
        if (*value != '(') error("--form expects one parenthesized N form");
        write_bytes(path, value, strlen(value));
        return;
    }
    if (strcmp(mode, "--atom") == 0) {
        if (!size) error("--atom expects one N atom");
        for (size_t i = 0; i < size; ++i)
            if ((unsigned char)value[i] <= 32 || strchr("();\"", value[i]))
                error("--atom expects one N atom");
        write_bytes(path, value, size);
        return;
    }
    char *quoted = rt_allocate(2 * size + 3);
    char *end = quoted;
    *end++ = '"';
    for (size_t i = 0; i < size; ++i) {
        switch (value[i]) {
        case '\\': *end++ = '\\'; *end++ = '\\'; break;
        case '"': *end++ = '\\'; *end++ = '"'; break;
        case '\n': *end++ = '\\'; *end++ = 'n'; break;
        case '\r': *end++ = '\\'; *end++ = 'r'; break;
        case '\t': *end++ = '\\'; *end++ = 't'; break;
        default: *end++ = value[i]; break;
        }
    }
    *end++ = '"';
    write_bytes(path, quoted, (size_t)(end - quoted));
    free(quoted);
}

static int edit(int argc, char **argv) {
    const char *input = argv[2];
    const char *output = input;
    const char *mode = NULL;
    const char *value = NULL;
    const char *expected = NULL;
    bool output_set = false;
    for (int i = 4; i < argc; i += 2) {
        if (i + 1 >= argc) error("edit requires a value for each option");
        const char *option = argv[i];
        if (strcmp(option, "-o") == 0 && !output_set) {
            output = argv[i + 1];
            output_set = true;
        } else if (strcmp(option, "--expect") == 0 && !expected) {
            expected = argv[i + 1];
        } else if (!mode && (strcmp(option, "--atom") == 0 || strcmp(option, "--text") == 0 ||
                             strcmp(option, "--form") == 0)) {
            mode = option;
            value = argv[i + 1];
        } else {
            error("unknown or repeated edit option");
        }
    }
    if (!mode) error("edit requires one of --atom, --text or --form");
    bool in_place = strcmp(input, output) == 0;
    if (!in_place) protect_input(input, output);
    make_scratch(output);
    Bytes original = snapshot(input, true);
    if (expected) {
        char revision[65];
        n_cli_sha256(original.bytes, original.size, revision);
        if (strcmp(expected, revision) != 0) error("revision mismatch; inspect the object and retry");
    }
    write_patch(mode, value);
    const char *object = scratch_path("object");
    char *replace[] = {(char *)"N", (char *)"--replace", (char *)scratch_path("input"), (char *)object,
                       argv[3], (char *)scratch_path("patch"), NULL};
    compile_object(replace, 6);
    check_object(object);
    publish(object, output, in_place ? &original : NULL, OBJECT);
    free(original.bytes);
    return 0;
}

static int build(const char *input, const char *output, const char *target, char **arguments) {
    if (output) protect_input(input, output);
    make_scratch(output);
    Bytes object = snapshot(input, true);
    free(object.bytes);
    const char *object_path = scratch_path("input");
    if (target && strcmp(target, "native") != 0) {
        const char *mode;
        if (strcmp(target, "model") == 0) mode = "--desktop";
        else if (strcmp(target, "manifest") == 0) mode = "--project";
        else error("expected target native, model, or manifest");
        const char *artifact = scratch_path("report");
        emit_object(object_path, artifact, mode);
        publish(artifact, output, NULL, INTERMEDIATE);
        return 0;
    }
    link_object(object_path);
    const char *executable = scratch_path("executable");
    if (output) {
        publish(executable, output, NULL, EXECUTABLE);
        return 0;
    }
    arguments[0] = (char *)executable;
    return execute(arguments);
}

static int build_command(int argc, char **argv) {
    const char *output = NULL;
    const char *target = NULL;
    for (int i = 3; i < argc; i += 2) {
        if (i + 1 >= argc) error("build requires a value for each option");
        if (!output && strcmp(argv[i], "-o") == 0) output = argv[i + 1];
        else if (!target && strcmp(argv[i], "--target") == 0) target = argv[i + 1];
        else error("unknown or repeated build option");
    }
    if (!output) error("build requires -o OUTPUT");
    return build(argv[2], output, target, NULL);
}
#endif

static int dispatch(int argc, char **argv) {
    if (argc == 2 && (strcmp(argv[1], "--help") == 0 || strcmp(argv[1], "-h") == 0)) {
        fputs(usage, stdout);
        return 0;
    }
    if (argc == 3 && strcmp(argv[1], "inspect") == 0) return inspect(argv[2]);
#ifndef N_INSPECT_ONLY
    if (argc == 5 && strcmp(argv[1], "pack") == 0 && strcmp(argv[3], "-o") == 0)
        return pack(argv[2], argv[4]);
    if (argc >= 3 && strcmp(argv[1], "build") == 0) return build_command(argc, argv);
    if (argc >= 6 && strcmp(argv[1], "edit") == 0) return edit(argc, argv);
    if (argc >= 3 && strcmp(argv[1], "run") == 0) {
        int first_argument = argc >= 4 && strcmp(argv[3], "--") == 0 ? 4 : 3;
        return build(argv[2], NULL, NULL, argv + first_argument - 1);
    }
#endif
    fputs(usage, stderr);
    return 2;
}

static int session_error(const char *message) {
    fprintf(stderr, "N: %s\n", message);
    return 2;
}

static int split_command(char *line, char **argv) {
    char *read = line;
    char *write = line;
    int argc = 1;
    argv[0] = (char *)"N";
    while (isspace((unsigned char)*read)) ++read;
    while (*read) {
        char quote = 0;
        argv[argc++] = write;
        while (*read && (quote || !isspace((unsigned char)*read))) {
            char next = *read++;
            if (next == quote) {
                quote = 0;
            } else if (!quote && (next == '\'' || next == '"')) {
                quote = next;
            } else if (next == '\\' && quote != '\'') {
                if (!*read) return -1;
                *write++ = *read++;
            } else {
                *write++ = next;
            }
        }
        if (quote) return -1;
        while (isspace((unsigned char)*read)) ++read;
        *write++ = '\0';
    }
    argv[argc] = NULL;
    return argc;
}

static int session_child(int argc, char **argv) {
    // The operations can exit on failure. A child keeps the current selection
    // live and prevents a compiled program from consuming session commands.
    pid_t child = fork();
    if (child < 0) system_error("start", "N command");
    if (child == 0) {
        int empty = open("/dev/null", O_RDONLY);
        if (empty < 0 || dup2(empty, STDIN_FILENO) < 0)
            system_error("redirect", "stdin");
        if (empty != STDIN_FILENO) close(empty);
        exit(dispatch(argc, argv));
    }
    return wait_child(child);
}

static void session_help(bool selected) {
#ifdef N_INSPECT_ONLY
    puts("open FILE.n | help | quit");
    if (selected) puts("inspect | close");
#else
    puts("open FILE.n | pack INPUT -o FILE.n | help | quit");
    if (selected)
        puts("inspect | run [-- ARGS...] | close\n"
             "edit /PATH (--atom VALUE | --text VALUE | --form VALUE)"
             " [-o FILE.n] [--expect REVISION]\n"
             "build -o OUTPUT [--target native|model|manifest]");
#endif
}

static int session_command(int argc, char **argv, char **selected) {
    const char *command = argv[1];
    if (strcmp(command, "help") == 0 && argc == 2) {
        session_help(*selected != NULL);
        return 0;
    }
    if (strcmp(command, "open") == 0) {
        if (argc != 3) return session_error("open requires one .n file");
        argv[1] = (char *)"inspect";
        int status = session_child(argc, argv);
        if (status == 0) {
            char *path = strdup(argv[2]);
            if (!path) system_error("remember", argv[2]);
            free(*selected);
            *selected = path;
        }
        return status;
    }
#ifndef N_INSPECT_ONLY
    if (strcmp(command, "pack") == 0) {
        if (argc != 5 || strcmp(argv[3], "-o") != 0 || strcmp(argv[2], "-") == 0)
            return session_error("pack requires a source file and -o FILE.n in a session");
        return session_child(argc, argv);
    }
#endif
    if (!*selected) return session_error("open a .n object first, or enter help");
    if (strcmp(command, "close") == 0 && argc == 2) {
        free(*selected);
        *selected = NULL;
        return 0;
    }
    if (strcmp(command, "inspect") != 0
#ifndef N_INSPECT_ONLY
        && strcmp(command, "edit") != 0 && strcmp(command, "build") != 0 && strcmp(command, "run") != 0
#endif
    )
        return session_error("unknown command; enter help");
    memmove(argv + 3, argv + 2, (size_t)(argc - 1) * sizeof(*argv));
    argv[2] = *selected;
    return session_child(argc + 1, argv);
}

static int session(void) {
    char *selected = NULL;
    char *line = NULL;
    size_t capacity = 0;
    int result = 0;
    int status = 0;
    for (;;) {
        if (fflush(stdout) != 0) system_error("write", "stdout");
        if (fprintf(stderr, "N [%s] status=%d\n", selected ? "object open" : "no object", status) < 0 ||
            fflush(stderr) != 0) system_error("write", "stderr");
        ssize_t length = getline(&line, &capacity, stdin);
        if (length < 0) {
            if (ferror(stdin)) system_error("read", "stdin");
            break;
        }
        if (length > COMMAND_LIMIT || memchr(line, '\0', (size_t)length)) {
            status = session_error("invalid or oversized command");
            if (!result) result = status;
            continue;
        }
        if (length && line[length - 1] == '\n') line[--length] = '\0';
        char **argv = rt_allocate(((size_t)length / 2 + 4) * sizeof(*argv));
        int argc = split_command(line, argv);
        status = 0;
        if (argc < 0) {
            status = session_error("unclosed quote or escape in command");
        } else if (argc > 1) {
            if (*argv[1] == ':') ++argv[1];
            if (strcmp(argv[1], "o") == 0) argv[1] = (char *)"open";
            if (strcmp(argv[1], "q") == 0) argv[1] = (char *)"quit";
            if (argc == 2 && strcmp(argv[1], "quit") == 0) {
                free(argv);
                break;
            }
            status = session_command(argc, argv, &selected);
        }
        if (status && !result) result = status;
        free(argv);
    }
    free(line);
    free(selected);
    return result;
}

int main(int argc, char **argv) {
    return argc == 1 ? session() : dispatch(argc, argv);
}
