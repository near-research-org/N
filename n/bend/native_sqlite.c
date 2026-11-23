#include <fcntl.h>
#include <sqlite3.h>
#include <sys/file.h>
#include <unistd.h>
#pragma push_macro("FAR")
#undef FAR
#include <zlib.h>
#pragma pop_macro("FAR")

static sqlite3 *n_db[2];

static void n_scope(sqlite3_context *ctx, int argc, sqlite3_value **args) {
  if (sqlite3_value_type(args[0]) != SQLITE_BLOB) {
    sqlite3_result_value(ctx, args[0]);
    return;
  }
  const void *blob = sqlite3_value_blob(args[0]);
  int length = sqlite3_value_bytes(args[0]);
  uLongf cap = 4096;
  while (cap <= 64 * 1024 * 1024) {
    unsigned char *text = malloc(cap);
    if (!text) { sqlite3_result_error_nomem(ctx); return; }
    uLongf size = cap;
    int rc = uncompress(text, &size, blob, length);
    if (rc == Z_OK) {
      sqlite3_result_text(ctx, (char *)text, (int)size, free);
      return;
    }
    free(text);
    if (rc != Z_BUF_ERROR) break;
    cap *= 2;
  }
  sqlite3_result_error(ctx, "Invalid compressed N scope", -1);
}

#ifdef CID(open)
static Term n_db_open(Env e, Term *f, IoWork *w) {
  uint64_t n;
  unsigned slot = (uint32_t)f[0];
  if (slot >= 2 || n_db[slot]) return io_fail(e, EINVAL, "Invalid SQLite connection slot");
  char *path = io_cstr(e, f[1], &n);
  int flags = f[2] ? SQLITE_OPEN_READONLY : SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE;
  int rc = sqlite3_open_v2(path, &n_db[slot], flags, NULL);
  free(path);
  if (rc == SQLITE_OK) {
    sqlite3_busy_timeout(n_db[slot], 250);
    rc = sqlite3_create_function(n_db[slot], "n_scope", 1, SQLITE_UTF8 | SQLITE_DETERMINISTIC, NULL, n_scope, NULL, NULL);
  }
  if (rc == SQLITE_OK) return io_done(e, term_pak(CID(Unit), 0));
  Term error = io_fail(e, rc, n_db[slot] ? sqlite3_errmsg(n_db[slot]) : NULL);
  sqlite3_close(n_db[slot]);
  n_db[slot] = NULL;
  return error;
}

static void __attribute__((constructor)) n_db_open_register(void) {
  io_eff(CID(open), n_db_open, 0);
}
#endif

#ifdef CID(query)
static int n_db_row(void *context, int count, char **fields, char **names) {
  sqlite3_str *text = context;
  for (int i = 0; i < count; i++) {
    if (i) sqlite3_str_appendchar(text, 1, 31);
    if (fields[i]) sqlite3_str_appendall(text, fields[i]);
  }
  sqlite3_str_appendchar(text, 1, '\n');
  return 0;
}

static Term n_db_query(Env e, Term *f, IoWork *w) {
  uint64_t n;
  unsigned slot = (uint32_t)f[0];
  if (slot >= 2 || !n_db[slot]) return io_fail(e, EINVAL, "Missing SQLite connection");
  char *sql = io_cstr(e, f[1], &n);
  sqlite3_str *builder = sqlite3_str_new(n_db[slot]);
  char *message = NULL;
  int rc = sqlite3_exec(n_db[slot], sql, n_db_row, builder, &message);
  free(sql);
  if (rc == SQLITE_OK) rc = sqlite3_str_errcode(builder);
  size_t length = sqlite3_str_length(builder);
  char *value = sqlite3_str_finish(builder);
  Term result = rc ? io_fail(e, rc, message ? message : sqlite3_errmsg(n_db[slot]))
                   : io_done(e, io_str(e, value ? value : "", length));
  sqlite3_free(value);
  sqlite3_free(message);
  return result;
}

static void __attribute__((constructor)) n_db_query_register(void) {
  io_eff(CID(query), n_db_query, 0);
}
#endif

#ifdef CID(lock)
static Term n_db_lock(Env e, Term *f, IoWork *w) {
  uint64_t n;
  char *path = io_cstr(e, f[0], &n);
  int fd = open(path, O_WRONLY | O_CREAT | O_CLOEXEC, 0600);
  free(path);
  if (fd < 0) return io_fail(e, errno, NULL);
  if (flock(fd, LOCK_EX | LOCK_NB)) {
    int code = errno;
    close(fd);
    return io_fail(e, code, "This N search checkpoint is already in use.");
  }
  // Keep the lock while the Bend executable owns its checkpoint.
  return io_done(e, term_pak(CID(Unit), 0));
}

static void __attribute__((constructor)) n_db_lock_register(void) {
  io_eff(CID(lock), n_db_lock, 0);
}
#endif
