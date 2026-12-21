#!/usr/bin/env python3
"""Local N Studio server. Run only on a trusted network."""
import argparse
import base64
import hashlib
import ipaddress
import json
import mimetypes
import os
from pathlib import Path
import re
import shutil
import socket
import struct
import subprocess
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlsplit
from uuid import uuid4

STUDIO = Path(__file__).resolve().parent
ROOT = STUDIO.parent
LEAN = ROOT / 'Flake/Lean'
TEMP = LEAN / '.lake/studio-scratch'
SCRATCH = STUDIO / 'scratch'
KERNEL = 'N/Primes.lean'
FILES = (
    'Experimental/Hello.lean', 'Experimental/UNSAT.lean',
    'Langlands/Tensors.lean', 'Langlands/Lattice.lean', 'Langlands/Calculus.lean',
    'Langlands/Trigonometry.lean', 'Langlands/Primes.lean', 'Langlands/Lagrangian.lean',
    'StandardModel/Constants.lean', 'StandardModel/Higgs.lean', 'StandardModel/Photon.lean',
    'ComputerScience/IO.lean', 'ComputerScience/Process.lean', 'ComputerScience/QByte.lean',
    'ComputerScience/String/ASCII.lean', KERNEL,
)
NAME = re.compile(r'[A-Za-z][A-Za-z0-9_]{0,63}\.lean')
STARTER = """prelude
import N.Primes

structure Wave      as σ
     with Amplitude as θ
      and Rotation  as ε

dynamize Wave as  σ
    with    ↑ and ↻ as cos
    then    ─ and ↻ as sin
    then    ↓ and ↻ as cos'
     and    ─ and ↻ as sin'
"""
CONTAINER = ['docker', 'exec', '-w', '/workspace/N/Flake/Lean', 'n-dev', 'env',
          '-u', 'GIT_DIR', '-u', 'GIT_WORK_TREE']
DOCKER = CONTAINER + ['lake', 'env']
FLAGS = ['--trust=0', '-DwarningAsError=true', '-DautoImplicit=false',
         '-Dstructure.strictResolutionOrder=true', '-DstructureDiamondWarning=true',
         '-Dsimp.rfl.checkTransparency=true', '-Dlinter.all=true', '-Dlinter.defProp=true',
         '-Dlinter.extra=true', '-Dlinter.tacticCheckInstances=true',
         '-Dlinter.unusedVariables.analyzeTactics=true']
JOBS = threading.BoundedSemaphore(3)
WRITES = threading.Lock()
WS_GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11'
WS_CLIENTS = set()
WS_LOCK = threading.Lock()
STOP = threading.Event()


def ws_frame(opcode, payload=b''):
    head = bytearray([0x80 | opcode])
    n = len(payload)
    if n < 126:
        head.append(n)
    elif n < 65536:
        head.append(126)
        head.extend(struct.pack('!H', n))
    else:
        head.append(127)
        head.extend(struct.pack('!Q', n))
    return bytes(head) + payload


def ws_broadcast(message):
    frame = ws_frame(0x1, json.dumps(message).encode())
    dead = []
    with WS_LOCK:
        clients = list(WS_CLIENTS)
    for sock, lock in clients:
        try:
            with lock:
                sock.sendall(frame)
        except OSError:
            dead.append((sock, lock))
    if dead:
        with WS_LOCK:
            for item in dead:
                WS_CLIENTS.discard(item)


def snap_public():
    pub = STUDIO / 'public'
    return {p.name: (p.stat().st_mtime_ns, p.stat().st_size) for p in pub.iterdir() if p.is_file()}


def snap_sources():
    out = {}
    for entry in files():
        p = ROOT / entry['path']
        try:
            st = p.stat()
            out[entry['path']] = (st.st_mtime_ns, st.st_size)
        except OSError:
            pass
    return out


def watch_loop():
    pub = snap_public()
    src = snap_sources()
    while not STOP.wait(0.45):
        try:
            next_pub = snap_public()
            if next_pub != pub:
                pub = next_pub
                ws_broadcast({'type': 'reload'})
            next_src = snap_sources()
            if next_src != src:
                if set(next_src) != set(src):
                    ws_broadcast({'type': 'files-changed'})
                for path, meta in next_src.items():
                    if src.get(path) != meta:
                        ws_broadcast({'type': 'file-changed', 'path': path})
                src = next_src
        except OSError:
            pass


def route_is_page(route):
    if route == '/':
        return True
    clean = route.lstrip('/')
    if not clean or '..' in clean or '\\' in clean:
        return False
    candidate = clean if clean.endswith('.lean') else clean + '.lean'
    if candidate in FILES:
        return True
    if candidate.startswith('Scratch/'):
        return bool(NAME.fullmatch(candidate[8:]))
    if candidate.startswith('Studio/scratch/'):
        return bool(NAME.fullmatch(candidate[15:]))
    return False


class RequestError(Exception):
    def __init__(self, status, message):
        self.status = status
        super().__init__(message)


def require(condition, status=403, message='Forbidden path'):
    if not condition:
        raise RequestError(status, message)


def jailed(path):
    require(path.resolve() == path and not path.is_symlink())
    return path


def source(path, write=False):
    require(isinstance(path, str))
    if path in FILES:
        require(not write or path != KERNEL)
    else:
        require(path.startswith('Studio/scratch/') and NAME.fullmatch(path.removeprefix('Studio/scratch/')))
    target = jailed(ROOT / path)
    if target.exists():
        require(target.is_file() and target.stat().st_nlink == 1)
    return target


def files():
    paths = list(FILES)
    if jailed(SCRATCH).is_dir():
        paths.extend('Studio/scratch/' + p.name for p in sorted(SCRATCH.glob('*.lean'))
                     if NAME.fullmatch(p.name) and not p.is_symlink() and p.is_file()
                     and p.stat().st_nlink == 1)
    return [dict(path=p, name=Path(p).name, readonly=p == KERNEL,
                 group='Scratch' if p.startswith('Studio/') else p.split('/')[0]) for p in paths]


def field(body, key, default=None):
    value = body.get(key, default)
    require(isinstance(value, str) and '\x00' not in value, 400, 'Invalid ' + key)
    value.encode()
    return value


def write_file(body, new):
    if new:
        name = field(body, 'name')
        name = name if name.endswith('.lean') else name + '.lean'
        require(NAME.fullmatch(name), 400, 'Use a letter followed by letters, digits or underscores.')
        path = 'Studio/scratch/' + name
        content = field(body, 'template', STARTER)
    else:
        path = field(body, 'path')
        content = field(body, 'content')
    with WRITES:
        target = source(path, write=True)
        if target.parent == SCRATCH:
            jailed(SCRATCH).mkdir(exist_ok=True)
        if new:
            with target.open('x', encoding='utf-8') as f:
                f.write(content)
        else:
            require(target.exists() or target.parent == SCRATCH, 404, 'Missing source')
            if 'original' in body and target.read_text(encoding='utf-8') != body['original']:
                raise RequestError(409, 'File changed on disk. Reload before saving.')
            # Stage inside Studio so a failed write cannot truncate a source file.
            tmp = STUDIO / ('.save-' + uuid4().hex)
            try:
                with tmp.open('x', encoding='utf-8') as f:
                    f.write(content)
                tmp.replace(target)
            finally:
                tmp.unlink(missing_ok=True)
    return dict(ok=True, path=path, content=content, readonly=False)


def command(args, timeout=20, **options):
    try:
        return subprocess.run(args, shell=False, timeout=timeout, capture_output=True,
                              encoding='utf-8', errors='replace', **options)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(args, 124, '', f'Timed out after {timeout} seconds')
    except OSError as exc:
        return subprocess.CompletedProcess(args, 127, '', str(exc))


def messages(proc):
    output = '\n'.join([proc.stdout, proc.stderr]).strip()
    return re.sub(r'(?:/workspace/N/Flake/Lean/)?\.lake/studio-scratch/[a-f0-9]{32}/', '', output)


def diagnostic(message, line=1, col=0, severity='error'):
    return dict(line=line, col=col, severity=severity, message=message.strip())


def diagnostics(output):
    items = []
    for line in output.splitlines():
        if line.startswith('n-lint:'):
            continue
        m = re.match(r'^StudioScratch\.lean:(?:(\d+):(\d+):)?\s*(?:(error|warning|info)(?:\([^)]*\))?:\s*)?(.*)', line)
        if m:
            row, col, level, msg = m.groups()
            items.append(diagnostic(msg, int(row or 1), int(col or 0), level or 'error'))
        elif items:
            items[-1]['message'] += '\n' + line
    return items or [diagnostic(output or 'Tool failed without diagnostics')]


def elapsed(start):
    return round((time.monotonic() - start) * 1000)


def sync_file(args):
    proc = command(CONTAINER + args, 5)
    if proc.returncode:
        raise OSError(messages(proc))
    return proc.stdout


def pipeline(code, run):
    started = time.monotonic()
    token = uuid4().hex
    require(re.fullmatch('[a-f0-9]{32}', token))
    work = jailed(TEMP) / token
    rel = '.lake/studio-scratch/' + token
    work.mkdir(parents=True)
    mirrored = False
    try:
        # Some n-dev configurations overlay .lake with a private Docker volume.
        probe = command(CONTAINER + ['test', '-d', rel], 5)
        if probe.returncode:
            require(probe.returncode == 1 and not probe.stderr, 503, 'Cannot reach n-dev')
            mirrored = True
            sync_file(['mkdir', '-p', rel])
        stem = rel + '/StudioScratch'
        lean = work / 'StudioScratch.lean'

        def submit(text):
            lean.write_text(text, encoding='utf-8')
            if mirrored:
                dest = 'n-dev:/workspace/N/Flake/Lean/' + stem + '.lean'
                transfer = command(['docker', 'cp', str(lean), dest], 5)
                if transfer.returncode:
                    raise OSError(messages(transfer))

        submit(code)

        # Only generated hex and fixed commands enter sh. Never interpolate source or paths from HTTP.
        prefix = 'LEAN_PATH="' + rel + ':${LEAN_PATH:-}" exec '
        result = verify(code, submit, stem, prefix)
        result['elapsedMs'] = elapsed(started)
        if run:
            result.update(runOk=False, rawStdout='', stdout='', stderr='', exitCode=None, cCode='', compileError='')
            if result['ok']:
                execute(result, work, rel, prefix, mirrored)
            result['runElapsedMs'] = elapsed(started)
        return result
    finally:
        try:
            if mirrored:
                sync_file(['rm', '-rf', '--', rel])
        finally:
            shutil.rmtree(work)


def header_start(code):
    """Skip leading Lean comments so they cannot disguise a module header."""
    pos = depth = 0
    while pos < len(code):
        if code.startswith('/-', pos):
            depth += 1
            pos += 2
        elif depth and code.startswith('-/', pos):
            depth -= 1
            pos += 2
        elif depth or code[pos].isspace() or code[pos] == '\ufeff':
            pos += 1
        elif code.startswith('--', pos):
            pos = code.find('\n', pos)
            if pos < 0:
                return len(code)
        else:
            break
    return pos


def verify(code, submit, stem, prefix):
    result = dict(ok=False, lintOk=False, lintErrors=[], leanOk=False, diagnostics=[],
                  auditOk=False, auditSummary='', axiomsUsed=None, declarationsAudited=None)
    # Never elaborate arbitrary Lean commands. nLint is the N grammar and import gate.
    # Module headers are path-dependent. Check editable module bodies as N clients.
    start = header_start(code)
    module = re.match(r'module\b', code[start:])
    kernel = module and code == source(KERNEL).read_text(encoding='utf-8')
    if module:
        result['lintNote'] = 'Module header skipped' if not kernel else 'nLint skipped for kernel module'
    if not kernel:
        if module:
            client = code[:start] + re.sub(
                r'^(module\s+prelude\s+)(?:public\s+)?import\s+N\.Primes\b',
                lambda m: m[1].replace('module', '      ') + 'import N.Primes', code[start:], count=1)
            if client == code:
                result['diagnostics'] = [diagnostic('Expected a module with prelude and import N.Primes')]
                result['lintErrors'] = [result['diagnostics'][0]['message']]
                return result
            submit(client)
        lint = command(DOCKER + ['.lake/build/bin/nLint', stem + '.lean'])
        if lint.returncode:
            result['diagnostics'] = diagnostics(messages(lint))
            result['lintErrors'] = [d['message'] for d in result['diagnostics']]
            return result
        if module:
            submit(code)
    result['lintOk'] = True
    check = command(DOCKER + ['lean', *FLAGS, '-o', stem + '.olean', stem + '.lean'])
    if check.returncode:
        result['diagnostics'] = diagnostics(messages(check))
        return result
    result['leanOk'] = True
    audit = command(DOCKER + ['sh', '-c', prefix +
                    'axiom-audit --root StudioScratch --modules StudioScratch --allow='])
    summary = messages(audit)
    result['auditSummary'] = summary
    count = re.search(r'audited (\d+) declaration', summary)
    if count:
        result['declarationsAudited'] = int(count[1])
    if not audit.returncode and count and int(count[1]) and 'allowlist []' in summary:
        result.update(ok=True, auditOk=True, axiomsUsed=0)
    else:
        violations = re.findall(r'→ \[([^]]+)\]', summary)
        if violations:
            result['axiomsUsed'] = len({a.strip() for v in violations for a in v.split(',')})
        result['diagnostics'] = [diagnostic(summary or 'Audit failed')]
    return result


def execute(result, work, rel, prefix, mirrored):
    emit = command(DOCKER + ['sh', '-c', prefix +
                   '.lake/build/bin/nCompile StudioScratch --out ' + rel + '/out.c'])
    if emit.returncode:
        result['compileError'] = messages(emit)
        return
    if mirrored:
        (work / 'out.c').write_text(sync_file(['cat', rel + '/out.c']), encoding='utf-8')
    result['cCode'] = jailed(work / 'out.c').read_text(encoding='utf-8')
    build = command(['/usr/bin/clang', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror',
                     '-o', 'out.bin', 'out.c'], 10, cwd=work, env=dict(os.environ, TMPDIR=str(work)))
    if build.returncode:
        result['compileError'] = messages(build)
        return
    proc = command([str(jailed(work / 'out.bin'))], 2, cwd=work, env={})
    # Process writes bytes without a line terminator. Keep both exact and display output.
    stdout = proc.stdout
    if stdout and not stdout.endswith('\n'):
        stdout += '\n'
    result.update(runOk=proc.returncode == 0, rawStdout=proc.stdout, stdout=stdout, stderr=proc.stderr,
                  exitCode=proc.returncode)


class Handler(BaseHTTPRequestHandler):
    def send(self, status, data, mime='application/json'):
        if not isinstance(data, bytes):
            data = json.dumps(data).encode()
        self.send_response(status)
        self.send_header('Content-Type', mime + '; charset=utf-8')
        self.send_header('Content-Length', str(len(data)))
        self.send_header('Cache-Control', 'no-store')
        self.send_header('X-Content-Type-Options', 'nosniff')
        self.send_header('Content-Security-Policy', "default-src 'self'; connect-src 'self' ws: wss:; frame-ancestors 'none'; base-uri 'none'")
        self.end_headers()
        self.wfile.write(data)

    def handle_ws(self):
        key = self.headers.get('Sec-WebSocket-Key', '').strip()
        require(key and self.headers.get('Upgrade', '').lower() == 'websocket', 400, 'Bad WebSocket upgrade')
        accept = base64.b64encode(hashlib.sha1((key + WS_GUID).encode()).digest()).decode()
        self.wfile.write((
            'HTTP/1.1 101 Switching Protocols\r\n'
            'Upgrade: websocket\r\n'
            'Connection: Upgrade\r\n'
            f'Sec-WebSocket-Accept: {accept}\r\n\r\n'
        ).encode())
        self.wfile.flush()
        self.close_connection = True
        sock = self.connection
        lock = threading.Lock()
        client = (sock, lock)
        with WS_LOCK:
            WS_CLIENTS.add(client)
        last_ping = time.monotonic()
        sock.settimeout(0.5)
        try:
            while not STOP.is_set():
                try:
                    header = sock.recv(2)
                    if not header:
                        break
                    opcode = header[0] & 0x0F
                    masked = header[1] & 0x80
                    length = header[1] & 0x7F
                    if length == 126:
                        length = struct.unpack('!H', sock.recv(2))[0]
                    elif length == 127:
                        length = struct.unpack('!Q', sock.recv(8))[0]
                    mask = sock.recv(4) if masked else b''
                    payload = b''
                    while len(payload) < length:
                        chunk = sock.recv(length - len(payload))
                        if not chunk:
                            return
                        payload += chunk
                    if masked and payload:
                        payload = bytes(b ^ mask[i % 4] for i, b in enumerate(payload))
                    if opcode == 0x8:
                        break
                    if opcode == 0x9:
                        with lock:
                            sock.sendall(ws_frame(0xA, payload[:125]))
                except socket.timeout:
                    if time.monotonic() - last_ping >= 20:
                        with lock:
                            sock.sendall(ws_frame(0x9, b'n'))
                        last_ping = time.monotonic()
                except OSError:
                    break
        finally:
            with WS_LOCK:
                WS_CLIENTS.discard(client)
            try:
                with lock:
                    sock.sendall(ws_frame(0x8))
            except OSError:
                pass

    def dispatch(self):
        host = self.headers.get('Host', '')
        hostname = (urlsplit('http://' + host).hostname or '').lower()
        allowed = getattr(self.server, 'allowed_hosts', set())
        local = {'localhost', socket.gethostname().lower(), self.server.server_name.lower()} | allowed
        def trusted(name):
            if name in local:
                return True
            try:
                return ipaddress.ip_address(name) == ipaddress.ip_address(self.connection.getsockname()[0])
            except ValueError:
                return False
        require(trusted(hostname), 403, 'Invalid host')
        origin = self.headers.get('Origin')
        if origin:
            parsed = urlsplit(origin)
            require(parsed.scheme in ('http', 'https') and trusted((parsed.hostname or '').lower()), 403, 'Invalid origin')
        url = urlsplit(self.path)
        route = url.path
        if self.command == 'GET':
            if route == '/ws':
                self.handle_ws()
                return
            if route == '/api/health':
                version = command(DOCKER + ['lean', '--version'], 5)
                return dict(ok=version.returncode == 0, container='n-dev', leanToolchain=version.stdout.strip())
            if route == '/api/files':
                return files()
            if route == '/api/file':
                paths = parse_qs(url.query).get('path', [])
                require(len(paths) == 1)
                path = paths[0]
                return dict(path=path, content=source(path).read_text(encoding='utf-8'), readonly=path == KERNEL)
            if route_is_page(route):
                target = jailed(STUDIO / 'public/index.html')
                self.send(200, target.read_bytes(), 'text/html')
                return
            asset = route
            require(re.fullmatch(r'/[a-zA-Z0-9_-]+\.(html|css|js|svg)', asset))
            target = jailed(STUDIO / 'public' / asset[1:])
            self.send(200, target.read_bytes(), mimetypes.guess_type(asset)[0])
            return
        require(self.headers.get_content_type() == 'application/json', 415, 'Send JSON')
        length = int(self.headers.get('Content-Length', 0))
        require(0 < length <= 1_048_576, 413, 'Invalid request size')
        body = json.loads(self.rfile.read(length))
        require(isinstance(body, dict), 400, 'Expected an object')
        if route in ('/api/new', '/api/save'):
            return write_file(body, route == '/api/new')
        require(route in ('/api/format', '/api/verify', '/api/run'), 404, 'Unknown route')
        code = field(body, 'code')
        if 'path' in body:
            source(body['path'])
        with JOBS:
            if route == '/api/format':
                fmt = command(['python3', '-B', str(ROOT / 'N/Zed/bin/n-fmt.py')], 5, input=code)
                return dict(ok=False, error=messages(fmt), code=code) if fmt.returncode else dict(ok=True, code=fmt.stdout)
            return pipeline(code, route == '/api/run')

    def do_GET(self):
        self.connection.settimeout(10)
        try:
            result = self.dispatch()
            if result is not None:
                self.send(200, result)
        except RequestError as exc:
            self.send(exc.status, dict(error=str(exc)))
        except FileExistsError:
            self.send(409, dict(error='File already exists'))
        except FileNotFoundError:
            self.send(404, dict(error='File not found'))
        except (ValueError, RecursionError):
            self.send(400, dict(error='Invalid request'))
        except (BrokenPipeError, ConnectionResetError):
            pass
        except OSError:
            self.send(500, dict(error='Local file or tool unavailable'))

    do_POST = do_GET


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--host', default=os.getenv('STUDIO_HOST', '127.0.0.1'))
    parser.add_argument('--port', type=int, default=os.getenv('STUDIO_PORT', '4173'))
    parser.add_argument('--allowed-hosts', default=os.getenv('STUDIO_ALLOWED_HOSTS', ''))
    args = parser.parse_args()
    with ThreadingHTTPServer((args.host, args.port), Handler) as server:
        server.daemon_threads = False
        server.allowed_hosts = {h.strip().lower() for h in args.allowed_hosts.split(',') if h.strip()}
        STOP.clear()
        threading.Thread(target=watch_loop, daemon=True).start()
        print(f'N Studio http://{args.host}:{server.server_port}', flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass
        finally:
            STOP.set()


if __name__ == '__main__':
    main()
