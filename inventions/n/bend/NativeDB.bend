# SQLite transports UTF-8 fields separated by US and rows separated by LF.
import Base

def open(slot: U32, path: String, readonly: U32) -> IO(Result<&1, &1, U32 & String, Unit>):
  import "./native_sqlite.c"

def query(slot: U32, sql: String) -> IO(Result<&1, &1, U32 & String, String>):
  import "./native_sqlite.c"

def lock(path: String) -> IO(Result<&1, &1, U32 & String, Unit>):
  import "./native_sqlite.c"

def quote_piece(s: String) -> String:
  match s:
    case SNil{}: ""
    case SCon{Chr{39}, rest}: "''" ++ quote_piece(rest)
    case SCon{ch, rest}: SCon{ch, quote_piece(rest)}

def quote(s: String) -> String:
  "'" ++ quote_piece(s) ++ "'"
