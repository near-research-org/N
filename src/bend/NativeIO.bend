# Native host services. The Bend caller owns commands, SQL, and result policy.
import Base

def run(cmd: String, args: String, cwd: String, search_path: String, timeout_ms: U32) -> IO(Result<&1, &1, U32 & String, String>):
  import "./native_process.c"

def atomic_write(path: String, contents: String) -> IO(Result<&1, &1, U32 & String, Unit>):
  import "./native_files.c"

def same_file(first: String, second: String) -> IO(Bool):
  import "./native_files.c"

def read_text(path: String) -> IO(Result<&1, &1, U32 & String, String>):
  import "./native_files.c"
