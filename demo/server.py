"""serve the one bit instrument and compute each seed with the local arm64 binary."""
import argparse
import re
import subprocess
import sys
import tempfile
import threading
from array import array
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOLVER = HERE.parent / 'build' / 'solve'
CANDIDATES = 3072 * 352
MISSING = 0xffffffff
SOLVER_LOCK = threading.Lock()


def parse_seed(raw):
    if not re.fullmatch(r'[0-9]{1,10}', raw) or int(raw) > 0xffffffff:
        raise ValueError('Enter a seed from 0 to 4294967295.')
    return int(raw)


def solve(seed):
    process = subprocess.run([SOLVER, str(seed)], check=True, capture_output=True, timeout=30)
    data = process.stdout
    if len(data) != 8 + 65536*8:
        raise ValueError("Unexpected size of native index")
    duration = int.from_bytes(data[:8], "little")
    first = array("I", data[8:8+65536*4])
    counts = array("I", data[8+65536*4:])
    if sys.byteorder != "little":
        first.byteswap()
        counts.byteswap()
    if sum(counts) != CANDIDATES:
        raise ValueError("Incomplete native search")
    return first, counts, duration / 1_000_000


def compare(seed):
    """one byte per target, linear rule first. both runs sort full states."""
    result = bytearray()
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / 'targets.bin'
        for mode in ('linear', 'short'):
            run = subprocess.run([SOLVER.with_name('control'), mode, str(seed), '64', out],
                                 check=True, capture_output=True, text=True, timeout=30)
            row = run.stdout.strip().split(',')
            if row[:5] != [mode, str(seed), '64', '196608', '196608']:
                raise ValueError('Unexpected number of distinct boards')
            targets = array('H', out.read_bytes())
            if len(targets) != 196608:
                raise ValueError('Incomplete readout')
            seen = bytearray(65536)
            for shape in targets:
                seen[shape] = 1
            if sum(seen) != int(row[5]):
                raise ValueError('Unexpected target count')
            result.extend(seen)
    return bytes(result)


class Handler(BaseHTTPRequestHandler):
    def reply(self, status, body, mime='text/plain; charset=utf-8', **headers):
        try:
            self.send_response(status)
            self.send_header('Content-Type', mime)
            self.send_header('Content-Length', str(len(body)))
            self.send_header('Cache-Control', 'no-store')
            self.send_header('X-Content-Type-Options', 'nosniff')
            self.send_header('X-Frame-Options', 'DENY')
            for name, value in headers.items():
                self.send_header(name, str(value))
            self.end_headers()
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            # switching pages while a solve runs cancels the response.
            self.close_connection = True

    def do_GET(self):
        port = self.server.server_port
        if self.headers.get('Host') not in {f'localhost:{port}', f'127.0.0.1:{port}'}:
            return self.reply(403, b'Local users only.')
        pages = {'/': 'index.html', '/experiment': 'experiment.html', '/scale': 'scale.html'}
        if self.path in pages:
            filename = pages[self.path]
            header = (HERE / 'masthead.html').read_text()
            if self.path != '/':
                header = header.replace('<a href="/">', '<a href="/" aria-label="Back to solver">')
            current = f'<a href="{self.path}"'
            header = header.replace(current, current + ' aria-current="page"')
            page = (HERE / filename).read_text().replace('<!-- masthead -->', header)
            return self.reply(200, page.encode(), 'text/html; charset=utf-8')
        if self.path == '/instrument.css':
            return self.reply(200, (HERE / 'instrument.css').read_bytes(), 'text/css; charset=utf-8')
        if self.path == '/brush.js':
            return self.reply(200, (HERE / 'brush.js').read_bytes(), 'text/javascript; charset=utf-8')
        if self.path == '/favicon.ico':
            return self.reply(204, b'')
        datasets = ('/data/4x5', '/data/8x8')
        if self.path not in datasets and not self.path.startswith(('/solve/', '/compare/')):
            return self.reply(404, b'Unknown route.')
        if self.headers.get('Sec-Fetch-Site') not in (None, 'same-origin', 'none'):
            return self.reply(403, b'Use the local instrument.')
        if self.path in datasets:
            try:
                if self.path == '/data/4x5':
                    data = SOLVER.with_name('full-91001.bin').read_bytes()
                    expected = 4 * (1 << 20)
                else:
                    with SOLVER_LOCK:
                        data = subprocess.check_output(
                            [SOLVER.with_name('large_targets'), '91001', '352', '--raw'],
                            timeout=30)
                    expected = 8 * CANDIDATES
                if len(data) != expected:
                    raise ValueError('Wrong data length')
            except (OSError, subprocess.SubprocessError, ValueError) as exc:
                self.log_error('Large search failed. %s', exc)
                return self.reply(500, b'Rebuild the local data with make demo.')
            return self.reply(200, data, 'application/octet-stream')
        try:
            seed = parse_seed(self.path.split('/', 2)[2])
        except ValueError as exc:
            return self.reply(400, str(exc).encode())
        try:
            with SOLVER_LOCK:
                if self.path.startswith('/compare/'):
                    return self.reply(200, compare(seed), 'application/octet-stream')
                first, counts, ms = solve(seed)
        except (OSError, subprocess.SubprocessError, ValueError, IndexError) as exc:
            self.log_error('Solver failed. %s', exc)
            return self.reply(500, b'The solver failed. Check the terminal and rebuild with make demo.')
        if sys.byteorder != 'little':
            first.byteswap()
            counts.byteswap()
        self.reply(200, first.tobytes() + counts.tobytes(), 'application/octet-stream',
                   **{'X-Search-Ms': ms})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--port', default=61472, type=int)
    args = parser.parse_args()
    if not SOLVER.is_file() or not SOLVER.with_name('control').is_file():
        parser.error('Run make demo from the project root to build the solver.')
    with ThreadingHTTPServer(('127.0.0.1', args.port), Handler) as server:
        print(f'One Bit running at http://127.0.0.1:{server.server_port}/', flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == '__main__':
    main()
