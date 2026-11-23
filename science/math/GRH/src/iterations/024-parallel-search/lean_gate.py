"""Bound aggregate Lean processes across this research round to three.

Usage: python3 -B /absolute/path/lean_gate.py -- COMMAND ARG...
Preserves the caller's cwd and environment. Advisory slots live beside this file.
"""
from pathlib import Path
import fcntl
import os
import signal
import subprocess
import sys
import time

args = sys.argv[1:]
if args[:1] == ['--']:
    args = args[1:]
if not args:
    raise SystemExit('Expected a command after --')
slots = Path(__file__).resolve().parent / '.lean-slots'
slots.mkdir(exist_ok=True)
held = None
waiting = False
while held is None:
    for i in range(3):
        handle = (slots / str(i)).open('a+')
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            held = handle
            break
        except BlockingIOError:
            handle.close()
    if held is None:
        if not waiting:
            print('Lean gate: waiting for a build slot', file=sys.stderr, flush=True)
            waiting = True
        time.sleep(0.25)
print('Lean gate: acquired slot ' + held.name.rsplit('/', 1)[-1], file=sys.stderr, flush=True)
env = dict(os.environ, LEAN_NUM_THREADS='1')
child = subprocess.Popen(args, env=env)
def stop(signum, frame):
    if child.poll() is None:
        child.send_signal(signum)
signal.signal(signal.SIGTERM, stop)
signal.signal(signal.SIGINT, stop)
try:
    result = child.wait()
finally:
    held.close()
raise SystemExit(result if result >= 0 else 128 - result)
