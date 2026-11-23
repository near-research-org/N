# Process transport. The shortest search policy and replay protocol live in Bend.
import Base

def start_pipe(wrapper: String, root: String, project: String, driver: String)
    -> IO(Result<&1, &1, U32 & String, Unit>):
  import "./replay_pipe.c"

def send_line(line: String) -> IO(Result<&1, &1, U32 & String, Unit>):
  import "./replay_pipe.c"

def receive_line() -> IO(Result<&1, &1, U32 & String, String>):
  import "./replay_pipe.c"

def stop_pipe() -> IO(Result<&1, &1, U32 & String, U32>):
  import "./replay_pipe.c"
