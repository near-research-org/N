#include <poll.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

static Term n_process_run(Env e, Term *f, IoWork *w) {
  uint64_t n, arg_size;
  char *cmd = io_cstr(e, f[0], &n);
  char *args = io_cstr(e, f[1], &arg_size);
  char *cwd = io_cstr(e, f[2], &n);
  char *search_path = io_cstr(e, f[3], &n);
  uint32_t timeout = (uint32_t)f[4];
  char **argv = calloc(arg_size + 3, sizeof *argv);
  unsigned argc = 0;
  if (!argv) abort();
  argv[argc++] = cmd;
  if (arg_size) argv[argc++] = args;
  for (uint64_t i = 0; i < arg_size; i++) {
    if (args[i] == 31) {
      args[i] = 0;
      argv[argc++] = args + i + 1;
    }
  }
  int fd[2];
  int error = pipe(fd) < 0 ? errno : 0;
  pid_t pid = error ? -1 : fork();
  if (!error && pid == 0) {
    setpgid(0, 0);
    close(fd[0]);
    dup2(fd[1], STDOUT_FILENO);
    dup2(fd[1], STDERR_FILENO);
    close(fd[1]);
    if ((*cwd && chdir(cwd)) || (*search_path && setenv("LEAN_PATH", search_path, 1))) _exit(126);
    execvp(cmd, argv);
    _exit(errno == ENOENT ? 127 : 126);
  }
  if (!error) {
    if (pid < 0) {
      error = errno;
      close(fd[0]);
    } else {
      setpgid(pid, pid);
    }
    close(fd[1]);
  }
  free(argv);
  free(cmd);
  free(args);
  free(cwd);
  free(search_path);
  if (error) return io_fail(e, error, NULL);
  uint64_t deadline = io_tick() / 1000000 + timeout;
  size_t used = 0, cap = 4096;
  char *out = malloc(cap + 1);
  if (!out) abort();
  for (;;) {
    uint64_t now = io_tick() / 1000000;
    if (timeout && now >= deadline) { error = 124; break; }
    struct pollfd stream = {fd[0], POLLIN, 0};
    int delay = timeout ? (int)((deadline - now) > INT_MAX ? INT_MAX : deadline - now) : -1;
    int ready = poll(&stream, 1, delay);
    if (!ready) { error = 124; break; }
    if (ready < 0) {
      if (errno == EINTR) continue;
      error = errno;
      break;
    }
    ssize_t count = read(fd[0], out + used, cap - used);
    if (!count) break;
    if (count < 0) {
      if (errno == EINTR) continue;
      error = errno;
      break;
    }
    used += count;
    if (used == cap) {
      cap *= 2;
      char *grown = realloc(out, cap + 1);
      if (!grown) abort();
      out = grown;
    }
  }
  close(fd[0]);
  int status = 0;
  for (;;) {
    if (error) kill(-pid, SIGKILL);
    pid_t waited = waitpid(pid, &status, timeout && !error ? WNOHANG : 0);
    if (waited == pid) break;
    if (waited < 0 && errno != EINTR) { error = errno; break; }
    if (timeout && io_tick() / 1000000 >= deadline) error = 124;
    if (!waited && !error) poll(NULL, 0, 1);
  }
  int code = error ? error : WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
  out[used] = 0;
  Term result = code ? io_fail(e, code, used && error != 124 ? out : "Process failed or timed out.")
                     : io_done(e, io_str(e, out, used));
  free(out);
  return result;
}

#ifdef CID(run)
static void __attribute__((constructor)) n_process_register(void) {
  io_eff(CID(run), n_process_run, 0);
}
#endif
