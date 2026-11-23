#!/usr/bin/env python3
"""Expose one N workspace as a HyperTUI MCP tool over private stdio."""

import argparse
import json
import os
import select
import subprocess
import sys
import time


URI_PREFIX = "hypertui://dev.n.workspace/"
REQUEST_LIMIT = 64 * 1024
PAGE_LIMIT = 32 * 1024 * 1024
WORLD_TIMEOUT = 15
TOOL = {
    "name": "hyperTUI",
    "description": (
        "Read the N workspace page with empty keys, follow a displayed link "
        "with :o URI, or send one command advertised on the current page."
    ),
    "inputSchema": {
        "type": "object",
        "properties": {"keys": {"type": "string"}},
        "required": ["keys"],
        "additionalProperties": False,
    },
}


class World:
    def __init__(self, executable, state):
        self.process = subprocess.Popen(
            [executable, "--state", state, "--stdio"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
        )
        self.pending = bytearray()
        os.set_blocking(self.process.stdin.fileno(), False)
        try:
            self.read_page(time.monotonic() + WORLD_TIMEOUT)
        except (OSError, ValueError):
            self.close()
            raise

    def close(self):
        self.process.stdin.close()
        try:
            self.process.wait(timeout=1)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
        self.process.stdout.close()

    def read_page(self, deadline):
        fd = self.process.stdout.fileno()
        while True:
            boundary = self.pending.find(b"\0")
            if boundary >= 0:
                page = self.pending[:boundary].decode("utf-8")
                del self.pending[:boundary + 1]
                return page
            if not select.select([fd], [], [], max(0, deadline - time.monotonic()))[0]:
                raise TimeoutError("The N workspace did not return a page.")
            data = os.read(fd, 8192)
            if not data:
                raise OSError("The N workspace closed its output.")
            self.pending.extend(data)
            if len(self.pending) > PAGE_LIMIT:
                raise ValueError("The N workspace page exceeded its size limit.")

    def send(self, command):
        pending = memoryview(command + b"\n")
        fd = self.process.stdin.fileno()
        deadline = time.monotonic() + WORLD_TIMEOUT
        while pending:
            if not select.select([], [fd], [], max(0, deadline - time.monotonic()))[1]:
                raise TimeoutError("The N workspace did not accept the command.")
            try:
                pending = pending[os.write(fd, pending):]
            except BlockingIOError:
                continue
        return self.read_page(deadline)


def command_from(params):
    if not isinstance(params, dict) or params.get("name") != "hyperTUI":
        raise ValueError("Only hyperTUI is available.")
    args = params.get("arguments")
    if not isinstance(args, dict) or set(args) != {"keys"} or not isinstance(args["keys"], str):
        raise ValueError("hyperTUI requires a single keys string.")
    keys = args["keys"]
    encoded = keys.encode("utf-8")
    if len(encoded) > REQUEST_LIMIT or any(c in keys for c in "\r\n\0"):
        raise ValueError("keys must contain one bounded terminal command.")
    parts = keys.split(None, 1)
    if parts and parts[0] in (":o", ":o!"):
        if len(parts) != 2 or not parts[1].strip().startswith(URI_PREFIX):
            raise ValueError("Open a URI in the N workspace.")
    if parts and parts[0] == ":q":
        raise ValueError("The harness manages the workspace session lifetime.")
    return encoded


def tool_result(text, error=False):
    return {"content": [{"type": "text", "text": text}], "isError": error}


def reply(id_, **payload):
    output = {"jsonrpc": "2.0", "id": id_, **payload}
    print(json.dumps(output, separators=(",", ":")), flush=True)


def rpc_error(id_, code, message):
    reply(id_, error={"code": code, "message": message})


def serve(world):
    stream = sys.stdin.buffer
    while line := stream.readline(REQUEST_LIMIT + 1):
        if len(line) > REQUEST_LIMIT:
            while line and not line.endswith(b"\n"):
                line = stream.readline(REQUEST_LIMIT + 1)
            rpc_error(None, -32600, "Request exceeds 64 KiB.")
            continue
        try:
            request = json.loads(line)
        except ValueError:
            rpc_error(None, -32700, "Invalid JSON.")
            continue
        if not isinstance(request, dict) or request.get("jsonrpc") != "2.0":
            rpc_error(None, -32600, "Invalid JSON-RPC request.")
            continue
        if "id" not in request:
            continue
        id_ = request["id"]
        if id_ is not None and type(id_) not in (int, str):
            rpc_error(None, -32600, "Invalid request ID.")
            continue
        method = request.get("method")
        if method == "initialize":
            reply(id_, result={
                "protocolVersion": "2024-11-05",
                "capabilities": {"tools": {}},
                "serverInfo": {"name": "n-hypertui", "version": "1"},
            })
        elif method == "ping":
            reply(id_, result={})
        elif method == "tools/list":
            reply(id_, result={"tools": [TOOL]})
        elif method == "tools/call":
            try:
                command = command_from(request.get("params"))
            except ValueError as error:
                reply(id_, result=tool_result(str(error), error=True))
                continue
            try:
                page = world.send(command)
            except (OSError, ValueError):
                reply(id_, result=tool_result(
                    "The N workspace stopped responding. A write may have completed.",
                    error=True,
                ))
                return
            reply(id_, result=tool_result(page, error=page.startswith("Error:")))
        else:
            rpc_error(id_, -32601, "Method unavailable.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--world-executable", required=True)
    parser.add_argument("--state", required=True)
    args = parser.parse_args()
    try:
        world = World(args.world_executable, args.state)
    except (OSError, ValueError) as error:
        parser.exit(1, f"Could not start the N workspace. {error}\n")
    try:
        serve(world)
    finally:
        world.close()


if __name__ == "__main__":
    main()
