"""Run the particle viewer and its real Bash stdin/stdout loop on localhost."""
import argparse
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
from pathlib import Path
import subprocess
import time

PAGE = Path(__file__).with_name("index.html")
PROGRAM = """while IFS= read -r bit; do
  printf '%d\\n' "$((1 - bit))"
done
"""


class Viewer(BaseHTTPRequestHandler):
    def reply(self, status, mime, data):
        self.send_response(status)
        self.send_header("Content-Type", mime)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        if self.path == "/":
            self.reply(200, "text/html; charset=utf-8", PAGE.read_bytes())
        else:
            self.send_error(404)

    def do_POST(self):
        if self.path != "/pipe":
            self.send_error(404)
            return
        if self.headers.get("Origin") != f"http://{self.headers.get('Host')}":
            self.send_error(403)
            return
        if self.headers.get("Content-Length") != "1":
            self.send_error(400)
            return
        bit = self.rfile.read(1)
        if bit not in (b"0", b"1"):
            self.send_error(400)
            return
        bash = self.server.bash
        bash.stdin.write(bit + b"\n")
        bash.stdin.flush()
        answer = bash.stdout.readline()
        if answer not in (b"0\n", b"1\n"):
            self.send_error(502, "Bash closed its output")
            return
        self.server.samples += 1
        data = {"pid": bash.pid, "exchange": self.server.samples,
                "stdin": bit.decode(), "stdout": answer.decode().strip(),
                "received": time.monotonic()}
        self.reply(200, "application/json", json.dumps(data).encode())

    def log_message(self, fmt, *args):
        if self.command != "POST" or args[1] != "200":
            super().log_message(fmt, *args)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=0)
    args = parser.parse_args()
    with HTTPServer(("127.0.0.1", args.port), Viewer) as server:
        with subprocess.Popen(["/bin/bash", "--noprofile", "--norc", "-c", PROGRAM],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as bash:
            server.bash = bash
            server.samples = 0
            print(f"http://127.0.0.1:{server.server_port}/   bash PID {bash.pid}", flush=True)
            try:
                server.serve_forever()
            finally:
                bash.stdin.close()
