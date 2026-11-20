#ifndef N_HYPERTUI_HOST_H
#define N_HYPERTUI_HOST_H

#ifndef _DARWIN_C_SOURCE
#define _DARWIN_C_SOURCE
#endif
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif

#include "n_program.h"
#include "n_desktop.h"
#include <sys/file.h>

/* All model strings are borrowed from the immutable, Lean-extracted table. */
static inline const NDesktopScreen *n_screen_at(NInt page) {
    if (page < 0 || (uint64_t)page >= n_desktop.screen_count)
        rt_fail("Invalid page in the desktop model.");
    return &n_desktop.screens[page];
}

static inline const NDesktopAction *n_control_at(NInt page, NInt index) {
    const NDesktopScreen *screen = n_screen_at(page);
    if (index < 0 || (uint64_t)index >= screen->action_count)
        rt_fail("Invalid control index in the desktop model.");
    return &screen->actions[index];
}

static inline NInt n_initial_page(void) {
    return (NInt)n_desktop.initial;
}

static inline NText n_bundle_id(void) {
    return n_desktop.bundle_id;
}

static inline NText n_page_id(NInt page) {
    return n_screen_at(page)->id;
}

static inline NText n_heading(NInt page) {
    return n_screen_at(page)->heading;
}

static inline NInt n_block_count(NInt page) {
    return (NInt)n_screen_at(page)->text_count;
}

static inline NText n_block_at(NInt page, NInt index) {
    const NDesktopScreen *screen = n_screen_at(page);
    if (index < 0 || (uint64_t)index >= screen->text_count)
        rt_fail("Invalid text index in the desktop model.");
    return screen->texts[index];
}

static inline NInt n_control_count(NInt page) {
    return (NInt)n_screen_at(page)->action_count;
}

static inline NText n_control_id(NInt page, NInt index) {
    return n_control_at(page, index)->id;
}

static inline NText n_control_label(NInt page, NInt index) {
    return n_control_at(page, index)->label;
}

static inline bool n_is_link(NInt page, NInt index) {
    return n_control_at(page, index)->is_link;
}

static inline bool n_is_primary(NInt page, NInt index) {
    return n_control_at(page, index)->primary;
}

static inline NInt n_destination(NInt page, NText id, bool link) {
    const NDesktopAction *control = n_desktop_control(&n_desktop, (size_t)page, id);
    if (!control || control->is_link != link)
        return -1;
    size_t destination = n_desktop_transition(&n_desktop, (size_t)page, id);
    return destination == SIZE_MAX ? -1 : (NInt)destination;
}

/* These byte operations borrow static model strings and the current input line.
   A suffix is valid only for the lifetime of its source. */
static inline bool n_begins(NText text, NText prefix) {
    return strncmp(text, prefix, strlen(prefix)) == 0;
}

static inline NText n_suffix(NText text, NInt skip) {
    if (skip < 0 || strnlen(text, (size_t)skip) < (size_t)skip)
        rt_fail("Invalid text offset.");
    return text + skip;
}

static inline NInt n_until(NText text, NText any) {
    return (NInt)strcspn(text, any);
}

static inline NInt n_out(NText text) {
    if (fputs(text, stdout) == EOF)
        rt_fail("Could not write terminal output.");
    return 0;
}

static inline NInt n_out_prefix(NText text, NInt bytes) {
    if (bytes < 0 || strnlen(text, (size_t)bytes) < (size_t)bytes)
        rt_fail("Invalid output range.");
    if (fwrite(text, 1, (size_t)bytes, stdout) != (size_t)bytes)
        rt_fail("Could not write terminal output.");
    return 0;
}

static inline NInt n_finish_frame(bool framed) {
    if ((framed && fputc(0, stdout) == EOF) || fflush(stdout) == EOF)
        rt_fail("Could not flush terminal output.");
    return 0;
}

/* The operator supplies the state path. Commands never take filesystem paths. */
static inline NInt n_lock_state(NText path) {
    if (!*path) return -1;
    const char *slash = strrchr(path, '/');
    if (*path != '/' || !slash[1]) rt_fail("Expected an absolute state file path.");
    NText parent = rt_slice(path, 0, slash == path ? 1 : slash - path);
    int directory = open(parent, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    free((void *)parent);
    if (directory < 0) rt_fail("Could not open the state directory.");
    while (flock(directory, LOCK_EX) < 0)
        if (errno != EINTR) rt_fail("Could not lock the state directory.");
    return directory;
}

static inline NInt n_unlock_state(NInt directory) {
    if (directory >= 0 && close((int)directory) != 0)
        rt_fail("Could not release the state directory lock.");
    return 0;
}

static inline void n_dispose_state(NTree node, bool owns_text) {
    if (!node) return;
    if (node->kind == 2) {
        for (size_t i = 0; i < node->count; ++i)
            n_dispose_state(node->items[i], owns_text);
        free(node->items);
    } else if (owns_text) {
        free((void *)node->text);
    }
    free(node);
}

static NTree n_loaded_state;
static struct NNode n_empty_state = { .kind = -1 };

/* The returned tree remains available until the next read. */
static inline NTree n_load_state(NText path) {
    n_dispose_state(n_loaded_state, true);
    n_loaded_state = NULL;
    if (*path) {
        struct stat info;
        if (lstat(path, &info) == 0) {
            if (!S_ISREG(info.st_mode)) rt_fail("The state file must be regular.");
            n_loaded_state = rt_read_blob(path);
        } else if (errno != ENOENT) {
            rt_fail("Could not inspect the state file.");
        }
    }
    return n_loaded_state ? n_loaded_state : &n_empty_state;
}

/* The N blob writer stages and atomically renames in the locked directory. */
static inline bool n_store_state(NText path, NTree state) {
    bool stored = rt_write_blob(path, state);
    n_dispose_state(state, false);
    return stored;
}

static char n_input_buffer[65536 + 1];

static inline NText n_input_line(void) {
    return n_input_buffer;
}

/* Returns 1 for a line, 0 at EOF and -1 for a discarded malformed line.
   Always consume through the delimiter before handing control back to N. */
static inline NInt n_read_line(void) {
    size_t size = 0;
    bool invalid = false;
    int byte;
    while ((byte = fgetc(stdin)) != '\n' && byte != EOF) {
        if (size == sizeof(n_input_buffer) - 1 || byte == 0)
            invalid = true;
        else if (!invalid)
            n_input_buffer[size++] = (char)byte;
    }
    if (byte == EOF && ferror(stdin))
        rt_fail("Could not read terminal input.");
    if (byte == EOF && size == 0 && !invalid)
        return 0;
    if (size && n_input_buffer[size - 1] == '\r')
        --size;
    n_input_buffer[size] = '\0';
    return (!invalid && rt_source_utf8((const unsigned char *)n_input_buffer, size)) ? 1 : -1;
}

#endif
