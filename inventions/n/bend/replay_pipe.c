#ifndef N_REPLAY_PIPE
#define N_REPLAY_PIPE
#include <errno.h>
#include <signal.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;
static pid_t n_replay_pid;
static FILE *n_replay_input;
static FILE *n_replay_output;

static Term n_replay_unit(Env e) {
  return io_done(e, term_pak(CID(Unit), 0));
}
#endif

#ifdef CID(start_pipe)
static int n_replay_start(char *argv[]) {
  int input[2], output[2];
  if (n_replay_pid) return EBUSY;
  if (pipe(input)) return errno;
  if (pipe(output)) {
    int error = errno;
    close(input[0]);
    close(input[1]);
    return error;
  }
  posix_spawn_file_actions_t actions;
  int error = posix_spawn_file_actions_init(&actions);
  if (!error) {
    error = posix_spawn_file_actions_adddup2(&actions, input[0], STDIN_FILENO);
    if (!error) error = posix_spawn_file_actions_adddup2(&actions, output[1], STDOUT_FILENO);
    int ends[] = {input[0], input[1], output[0], output[1]};
    for (size_t i = 0; !error && i < sizeof ends / sizeof ends[0]; i++) {
      error = posix_spawn_file_actions_addclose(&actions, ends[i]);
    }
    if (!error) error = posix_spawnp(&n_replay_pid, argv[0], &actions, NULL, argv, environ);
    posix_spawn_file_actions_destroy(&actions);
  }
  close(input[0]);
  close(output[1]);
  if (!error) {
    n_replay_input = fdopen(input[1], "w");
    n_replay_output = fdopen(output[0], "r");
    if (n_replay_input && n_replay_output) {
      signal(SIGPIPE, SIG_IGN);
      return 0;
    }
    error = errno;
    kill(n_replay_pid, SIGTERM);
    while (waitpid(n_replay_pid, NULL, 0) < 0 && errno == EINTR) {}
    n_replay_pid = 0;
  }
  if (n_replay_input) fclose(n_replay_input); else close(input[1]);
  if (n_replay_output) fclose(n_replay_output); else close(output[0]);
  n_replay_input = n_replay_output = NULL;
  return error;
}

static Term start_pipe_run(Env e, Term *fields, IoWork *work) {
  (void)work;
  u64 size;
  char *argv[] = {io_cstr(e, fields[0], &size), "--lean-worker",
                  io_cstr(e, fields[1], &size), io_cstr(e, fields[2], &size),
                  io_cstr(e, fields[3], &size), NULL};
  int error = !argv[0] || !argv[2] || !argv[3] || !argv[4] ? ENOMEM : n_replay_start(argv);
  free(argv[0]);
  free(argv[2]);
  free(argv[3]);
  free(argv[4]);
  return error ? io_fail(e, error, NULL) : n_replay_unit(e);
}

static void __attribute__((constructor)) n_replay_start_use(void) {
  io_eff(CID(start_pipe), start_pipe_run, 0);
}
#endif

#ifdef CID(send_line)
static Term send_line_run(Env e, Term *fields, IoWork *work) {
  (void)work;
  if (!n_replay_input) return io_fail(e, EPIPE, "The Lean replay worker is not running.");
  u64 length;
  char *line = io_cstr(e, fields[0], &length);
  if (!line) return io_fail(e, ENOMEM, NULL);
  int error = 0;
  if (fwrite(line, 1, length, n_replay_input) != length ||
      fputc('\n', n_replay_input) == EOF || fflush(n_replay_input)) error = errno;
  free(line);
  return error ? io_fail(e, error, NULL) : n_replay_unit(e);
}

static void __attribute__((constructor)) n_replay_send_use(void) {
  io_eff(CID(send_line), send_line_run, 0);
}
#endif

#ifdef CID(receive_line)
static Term receive_line_run(Env e, Term *fields, IoWork *work) {
  (void)fields;
  (void)work;
  if (!n_replay_output) return io_fail(e, EPIPE, "The Lean replay worker is not running.");
  char *buffer = NULL;
  size_t capacity = 0;
  ssize_t length = getline(&buffer, &capacity, n_replay_output);
  Term result;
  if (length <= 0) {
    result = io_fail(e, EPIPE, "The Lean replay worker stopped.");
  } else {
    if (buffer[length - 1] == '\n') --length;
    result = io_done(e, io_str(e, buffer, (u64)length));
  }
  free(buffer);
  return result;
}

static void __attribute__((constructor)) n_replay_receive_use(void) {
  io_eff(CID(receive_line), receive_line_run, 0);
}
#endif

#ifdef CID(stop_pipe)
static Term stop_pipe_run(Env e, Term *fields, IoWork *work) {
  (void)fields;
  (void)work;
  if (!n_replay_pid) return io_fail(e, EPIPE, "The Lean replay worker is not running.");
  fclose(n_replay_input);
  fclose(n_replay_output);
  n_replay_input = n_replay_output = NULL;
  int status = 0;
  pid_t waited;
  do { waited = waitpid(n_replay_pid, &status, 0); } while (waited < 0 && errno == EINTR);
  n_replay_pid = 0;
  if (waited < 0) return io_fail(e, errno, NULL);
  return io_done(e, (Term)(WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status)));
}

static void __attribute__((constructor)) n_replay_stop_use(void) {
  io_eff(CID(stop_pipe), stop_pipe_run, 0);
}
#endif
