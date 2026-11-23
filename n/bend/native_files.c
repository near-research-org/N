#include <sys/stat.h>
#include <unistd.h>

#ifdef CID(atomic_write)
static Term n_atomic_write(Env e, Term *f, IoWork *w) {
  uint64_t n, size;
  char *path = io_cstr(e, f[0], &n);
  char *contents = io_cstr(e, f[1], &size);
  char *part = malloc(n + sizeof ".n.XXXXXXXX");
  if (!part) abort();
  memcpy(part, path, n);
  memcpy(part + n, ".n.XXXXXXXX", sizeof ".n.XXXXXXXX");
  int fd = mkstemp(part);
  int code = fd < 0 ? errno : 0;
  size_t offset = 0;
  while (!code && offset < size) {
    ssize_t count = write(fd, contents + offset, size - offset);
    if (count < 0 && errno == EINTR) continue;
    if (count <= 0) code = count ? errno : EIO;
    else offset += count;
  }
  if (fd >= 0) {
    if (close(fd) < 0 && !code) code = errno;
    if (!code && rename(part, path) < 0) code = errno;
    if (code) unlink(part);
  }
  free(path);
  free(part);
  free(contents);
  return code ? io_fail(e, code, NULL) : io_done(e, term_pak(CID(Unit), 0));
}

static void __attribute__((constructor)) n_atomic_write_register(void) {
  io_eff(CID(atomic_write), n_atomic_write, 0);
}
#endif

#ifdef CID(same_file)
static Term n_same_file(Env e, Term *f, IoWork *w) {
  uint64_t n;
  char *first = io_cstr(e, f[0], &n);
  char *second = io_cstr(e, f[1], &n);
  struct stat a, b;
  bool same = !strcmp(first, second) ||
    (!stat(first, &a) && !stat(second, &b) && a.st_dev == b.st_dev && a.st_ino == b.st_ino);
  free(first);
  free(second);
  return same ? term_pak(CID(True), 0) : term_pak(CID(False), 0);
}

static void __attribute__((constructor)) n_same_file_register(void) {
  io_eff(CID(same_file), n_same_file, 0);
}
#endif

#ifdef CID(read_text)
static Term n_read_text(Env e, Term *f, IoWork *w) {
  uint64_t n;
  char *path = io_cstr(e, f[0], &n);
  FILE *input = fopen(path, "rb");
  int code = input ? 0 : errno;
  free(path);
  if (code) return io_fail(e, code, NULL);
  char *text = NULL;
  size_t cap = 0;
  ssize_t size = getdelim(&text, &cap, 0, input);
  code = ferror(input) ? errno : 0;
  if (size > 0 && text[size - 1] == 0) code = EINVAL;
  fclose(input);
  Term result = code ? io_fail(e, code, NULL) :
    io_done(e, io_str(e, size > 0 ? text : "", size > 0 ? size : 0));
  free(text);
  return result;
}

static void __attribute__((constructor)) n_read_text_register(void) {
  io_eff(CID(read_text), n_read_text, 0);
}
#endif
