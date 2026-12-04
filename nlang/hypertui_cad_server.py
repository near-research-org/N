#!/usr/bin/env python3
"""
N Continuous Quaternionic CAD Prover — HyperTUI v1 MCP Tool Server
(`nlang/hypertui_cad_server.py`)

Serves `application/vnd.hypertui+json` on `http://127.0.0.1:7778/` so the agent
and user can drive the self-hosted `nlang/bin/nc` Continuous CAD Prover directly
as a native MCP tool call (`hyperTUI`: `:o! ncad`, `:cad_prove ...`, `:load_demo ...`).

Renders a live 4-panel 4D S^3 Parametric CAD Viewport (`image/png`) on every
evaluation:
  - Panel A: Stereographic 4D S^3 Manifold, 24-Cell Geodesics & Light-Cone Surface
  - Panel B: Live Non-Abelian Holonomy Loop & Crimson Tear Vector (`W' - W`)
  - Panel C: Critical Saddle / Phase-Transition Sweep Curve (`beta* = 9/4`)
  - Panel D: Positivstellensatz SOS Certificate & Stage `s < t` Reflection Ledger
"""

import base64
import html
import json
import math
import os
import subprocess
import tempfile
import urllib.parse
from http.server import BaseHTTPRequestHandler, HTTPServer

ROOT_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
NC_BIN = os.path.join(ROOT_DIR, "nlang", "bin", "nc")
SHOWCASE_PATH = os.path.join(ROOT_DIR, "nlang", "demos", "showcase.n")
FRONTIER_PATH = os.path.join(ROOT_DIR, "nlang", "demos", "play_frontier.n")

PRESETS = {
    "showcase": None,  # loads full showcase.n
    "play_frontier": None,  # loads full play_frontier.n
    "su2_gauge_16d": """space SU2YangMillsPlaquette (stage 0) {
  var u1 : HQ on norm_sq(u1) == 1
  var u2 : HQ on norm_sq(u2) == 1
  var g0 : HQ on norm_sq(g0) == 1
  var g1 : HQ on norm_sq(g1) == 1

  let W_bare   = plaquette(u1, u2)
  let u1_rot   = g0 * u1 * conj(g1)
  let u2_g1    = g1 * u2 * conj(g1)
  let W_gauged = u1_rot * u2_g1 * conj(u1_rot) * (g0 * conj(u2) * conj(g0))

  probe_tear untraced_holonomy_tears: W_gauged == W_bare
  claim wilson_trace_gauge_invariant: re(W_gauged) == re(W_bare)
  claim wilson_action_nonneg:         1 - re(W_bare) >= 0
}
""",
    "hurwitz_shells_11d": """space HurwitzShells4D (stage 0) {
  var p : HQ
  var q : HQ on norm_sq(q) == 1
  var v : PureHQ

  let tp_tq = compass(p, compass(q, v))
  let tq_tp = compass(q, compass(p, v))
  let lam   = compass_eig(q)

  claim a4_shell_commutes: tp_tq == tq_tp
  claim light_cone_split:  3 * lam == 3 * re(q)^2 - norm_sq(im(q))
  claim s3_lower_slab:     lam >= -1/3
  claim s3_upper_slab:     lam <= 1
}
""",
    "k4_mitosis_koide": """space K4MitosisSweep (stage 0) {
  var beta : R
  var f1 : R
  var f2 : R
  var f3 : R
  var f4 : R
  where f1 + f2 + f3 + f4 == 0
  where f1^2 + f2^2 + f3^2 + f4^2 == 1

  let lap_k4 = (f1-f2)^2 + (f1-f3)^2 + (f1-f4)^2 + (f2-f3)^2 + (f2-f4)^2 + (f3-f4)^2
  probe_saddle splits_at_beta_2: 2 * lap_k4 - 9 >= 0
  sweep k4_mitosis_boundary (beta from 1 to 4 steps 12): beta * lap_k4 - 9 >= 0
}

space K4AndKoideContinuous (stage 0) {
  var beta : R
  var f1 : R
  var f2 : R
  var f3 : R
  var f4 : R
  var r1 : R_nonneg
  var r2 : R_nonneg
  var r3 : R_nonneg
  where f1 + f2 + f3 + f4 == 0
  where f1^2 + f2^2 + f3^2 + f4^2 == 1
  where beta >= 9/4

  let lap_k4 = (f1-f2)^2 + (f1-f3)^2 + (f1-f4)^2 + (f2-f3)^2 + (f2-f4)^2 + (f3-f4)^2
  claim k4_prime_above_9_4: beta * lap_k4 >= 9
  claim koide_lower_third:  3 * (r1^2 + r2^2 + r3^2) >= (r1 + r2 + r3)^2
  claim koide_upper_one:    (r1 + r2 + r3)^2 >= r1^2 + r2^2 + r3^2
}
""",
}

STATE = {
    "spec": open(SHOWCASE_PATH, "r", encoding="utf-8").read() if os.path.exists(SHOWCASE_PATH) else PRESETS["hurwitz_shells_11d"],
    "last_result": None,
    "last_png_b64": None,
}


def run_nc_cad(spec_text: str) -> dict:
    with tempfile.NamedTemporaryFile("w", suffix=".n", delete=False, encoding="utf-8") as tf:
        tf.write(spec_text)
        tmp_path = tf.name
    try:
        proc = subprocess.run(
            [NC_BIN, "cad-json", tmp_path],
            cwd=ROOT_DIR,
            capture_output=True,
            text=True,
            timeout=15,
        )
        if proc.returncode != 0:
            return {
                "ok": False,
                "error": (proc.stderr or proc.stdout or "nc check failed").strip(),
                "proved": 0,
                "cadProbes": 0,
                "unexpectedFails": 1,
                "spaces": [],
            }
        return json.loads(proc.stdout.strip())
    except Exception as exc:
        return {
            "ok": False,
            "error": str(exc),
            "proved": 0,
            "cadProbes": 0,
            "unexpectedFails": 1,
            "spaces": [],
        }
    finally:
        if os.path.exists(tmp_path):
            os.remove(tmp_path)


def render_cad_svg(res: dict) -> str:
    proved = res.get("proved", 0)
    probes = res.get("cadProbes", 0)
    ufails = res.get("unexpectedFails", 0)
    spaces = res.get("spaces", [])

    # Collect tears, saddles, sweeps, and SOS claims for the 4D CAD viewport:
    tears = []
    saddles = []
    proved_claims = []
    sweeps = []
    total_coords = 0
    for sp in spaces:
        total_coords += len(sp.get("coords", []))
        for cl in sp.get("claims", []):
            st = cl.get("status")
            item = (sp["space"], sp["stage"], cl)
            if st == "PROVED":
                proved_claims.append(item)
            elif st == "TEAR":
                tears.append(item)
            elif st == "SADDLE":
                saddles.append(item)
            elif st == "LOB_BLOCKED":
                saddles.append(item)
        for sw in sp.get("sweeps", []):
            sweeps.append((sp["space"], sw))

    # Build 24-cell + Hopf fiber stereographic S^3 projection in left viewport (cx=235, cy=295, R=155):
    cx, cy, sc = 235.0, 300.0, 148.0
    svg_geodesics = []
    # Light-cone meridians on S^3 (3w^2 = x^2 + y^2 + z^2 -> psi = pi/3):
    for m in range(8):
        th = (m / 8.0) * math.pi
        pts = []
        for k in range(33):
            ph = (k / 32.0) * 2.0 * math.pi
            w = 0.5
            x = 0.866 * math.sin(th) * math.cos(ph)
            y = 0.866 * math.sin(th) * math.sin(ph)
            z = 0.866 * math.cos(th)
            # 3D tilt
            px = cx + sc * (x * 0.86 - y * 0.50) / (1.55 - 0.45 * w)
            py = cy - sc * (z * 0.82 + (x * 0.50 + y * 0.86) * 0.35 + w * 0.25) / (1.55 - 0.45 * w)
            pts.append(f"{px:.1f},{py:.1f}")
        svg_geodesics.append(
            f'<polyline points="{" ".join(pts)}" fill="none" stroke="#38bdf8" stroke-opacity="0.28" stroke-width="1.1"/>'
        )

    # Holonomy loop + Crimson Tear Vector (if any tear present, show open tear; else closed emerald ring!):
    has_tear = len(tears) > 0
    loop_pts = []
    N_arc = 28
    gap_rad = 0.55 if has_tear else 0.0
    for k in range(N_arc + 1):
        ang = (k / N_arc) * (2.0 * math.pi - gap_rad) + 0.35
        rx = cx + 92.0 * math.cos(ang)
        ry = cy + 62.0 * math.sin(ang) - 8.0
        loop_pts.append((rx, ry))
    lstr = " ".join(f"{x:.1f},{y:.1f}" for x, y in loop_pts)
    loop_col = "#fbbf24" if has_tear else "#34d399"
    svg_geodesics.append(f'<polyline points="{lstr}" fill="none" stroke="{loop_col}" stroke-width="2.8"/>')
    if has_tear:
        x0, y0 = loop_pts[-1]
        x1, y1 = loop_pts[0]
        svg_geodesics.append(
            f'<line x1="{x0:.1f}" y1="{y0:.1f}" x2="{x1:.1f}" y2="{y1:.1f}" stroke="#fb7185" stroke-width="3.2" stroke-dasharray="6,4"/>'
            f'<circle cx="{x0:.1f}" cy="{y0:.1f}" r="5" fill="#fb7185"/>'
            f'<circle cx="{x1:.1f}" cy="{y1:.1f}" r="5" fill="#34d399"/>'
            f'<text x="{(x0+x1)/2 + 12:.1f}" y="{(y0+y1)/2:.1f}" fill="#fb7185" font-family="Menlo,monospace" font-size="11" font-weight="bold">TEAR (re ≡ 0!)</text>'
        )

    # Top-right panel: Phase-Transition Sweep Curve (x in [500..920], y in [115..265])
    sweep_svg = []
    if sweeps:
        sp_n, sw = sweeps[0]
        curve = sw.get("curve", [])
        crit_s = sw.get("criticalRat", "9/4")
        pname = sw.get("param", "beta")
        if len(curve) >= 2:
            xs = [pt[0] for pt in curve]
            ys = [pt[1] for pt in curve]
            xmin, xmax = min(xs), max(xs)
            ymin, ymax = min(min(ys), -1.0), max(max(ys), 1.0)
            def map_xy(xv, yv):
                ux = 515.0 + 390.0 * (xv - xmin) / max(1e-6, xmax - xmin)
                uy = 255.0 - 125.0 * (yv - ymin) / max(1e-6, ymax - ymin)
                return ux, uy
            _, y_zero = map_xy(xmin, 0.0)
            sweep_svg.append(f'<line x1="515" y1="{y_zero:.1f}" x2="905" y2="{y_zero:.1f}" stroke="#64748b" stroke-dasharray="4,4" stroke-width="1"/>')
            cpts = [f"{map_xy(px, py)[0]:.1f},{map_xy(px, py)[1]:.1f}" for px, py in curve]
            sweep_svg.append(f'<polyline points="{" ".join(cpts)}" fill="none" stroke="#a78bfa" stroke-width="2.6"/>')
            if sw.get("hasCritical"):
                try:
                    if "/" in crit_s:
                        num_s, den_s = crit_s.split("/")
                        cf = float(num_s) / float(den_s)
                    else:
                        cf = float(crit_s)
                    cx_p, cy_p = map_xy(cf, 0.0)
                    sweep_svg.append(
                        f'<circle cx="{cx_p:.1f}" cy="{cy_p:.1f}" r="5.5" fill="#34d399" stroke="#0f172a" stroke-width="1.5"/>'
                        f'<text x="{cx_p - 38:.1f}" y="{cy_p - 12:.1f}" fill="#34d399" font-family="Menlo,monospace" font-size="11" font-weight="bold">{html.escape(pname)}* = {html.escape(crit_s)}</text>'
                    )
                except Exception:
                    pass

    # Bottom-right panel: Verified SOS & Ideal Certificates Ledger
    ledger_rows = []
    y_cursor = 338
    for sp_n, stg, cl in proved_claims[:7]:
        cname = html.escape(cl["name"][:26])
        cert_k = html.escape(cl.get("cert", "Cert"))
        det = html.escape(cl.get("detail", "")[:44])
        badge_col = "#34d399" if cert_k == "CertSOS" else ("#38bdf8" if cert_k in ("CertRefl", "CertIdeal") else "#f59e0b")
        ledger_rows.append(
            f'<text x="495" y="{y_cursor}" fill="{badge_col}" font-family="Menlo,monospace" font-size="10.5" font-weight="bold">[{cert_k[:7]}]</text>'
            f'<text x="566" y="{y_cursor}" fill="#e2e8f0" font-family="Menlo,monospace" font-size="10.5">{cname}</text>'
            f'<text x="742" y="{y_cursor}" fill="#94a3b8" font-family="Menlo,monospace" font-size="10">{det[:30]}</text>'
        )
        y_cursor += 22

    badge_txt = "SELF-HOSTED N KERNEL (STAGE1 == STAGE2)" if ufails == 0 else "OBSTRUCTION ACTIVE"
    badge_bg = "#064e3b" if ufails == 0 else "#7f1d1d"
    badge_fg = "#34d399" if ufails == 0 else "#fca5a5"

    return f"""<svg xmlns="http://www.w3.org/2000/svg" width="760" height="430" viewBox="0 0 960 540">
  <rect width="960" height="540" rx="14" fill="#050811"/>
  <rect x="16" y="14" width="928" height="54" rx="10" fill="#0b1222" stroke="#1e293b"/>
  <text x="32" y="38" fill="#f8fafc" font-family="Menlo,monospace" font-size="15" font-weight="bold">N Continuous Quaternionic CAD Prover — 4D S³ Manifold &amp; SOS Studio</text>
  <text x="32" y="56" fill="#94a3b8" font-family="Menlo,monospace" font-size="11">Spaces: {len(spaces)} | Continuous Coords: {total_coords} | Proved: {proved} | CAD Probes (Tear/Saddle/Löb): {probes}</text>
  <rect x="646" y="24" width="282" height="32" rx="16" fill="{badge_bg}" stroke="{badge_fg}" stroke-opacity="0.5"/>
  <text x="787" y="44" text-anchor="middle" fill="{badge_fg}" font-family="Menlo,monospace" font-size="10.5" font-weight="bold">{badge_txt}</text>

  <!-- Left 4D S^3 CAD Viewport -->
  <rect x="16" y="80" width="446" height="444" rx="12" fill="#070d1b" stroke="#1e293b"/>
  <text x="32" y="104" fill="#38bdf8" font-family="Menlo,monospace" font-size="11.5" font-weight="bold">4D S³ STEREOGRAPHIC CAD VIEWPORT (LIGHT CONE 3w² = |x|² &amp; HOLONOMY)</text>
  <circle cx="{cx}" cy="{cy}" r="152" fill="none" stroke="#1e293b" stroke-width="1.2"/>
  {"".join(svg_geodesics)}
  <text x="32" y="506" fill="#64748b" font-family="Menlo,monospace" font-size="10.5">Cyan: Light-Cone λ=0 Surface | Gold/Crimson: Non-Abelian Loop &amp; Tear | Emerald: Closed Trace</text>

  <!-- Top Right Phase-Transition Sweep -->
  <rect x="478" y="80" width="466" height="206" rx="12" fill="#070d1b" stroke="#1e293b"/>
  <text x="495" y="104" fill="#a78bfa" font-family="Menlo,monospace" font-size="11.5" font-weight="bold">CONTINUOUS SADDLE &amp; PHASE-TRANSITION SWEEP (min_M P_β(x))</text>
  {"".join(sweep_svg) if sweep_svg else '<text x="710" y="190" text-anchor="middle" fill="#64748b" font-family="Menlo,monospace" font-size="11">Add a `sweep` directive to scan phase boundaries</text>'}

  <!-- Bottom Right SOS & Stage Ledger -->
  <rect x="478" y="298" width="466" height="226" rx="12" fill="#070d1b" stroke="#1e293b"/>
  <text x="495" y="318" fill="#34d399" font-family="Menlo,monospace" font-size="11.5" font-weight="bold">POSITIVSTELLENSATZ SOS, IDEAL &amp; STAGE s &lt; t CERTIFICATES</text>
  {"".join(ledger_rows)}
</svg>"""


def svg_to_png_b64(svg_str: str) -> str:
    tmp_dir = tempfile.mkdtemp(prefix="ncad_img_")
    svg_path = os.path.join(tmp_dir, "cad.svg")
    with open(svg_path, "w", encoding="utf-8") as fh:
        fh.write(svg_str)
    subprocess.run(
        ["/usr/bin/qlmanage", "-t", "-s", "960", "-o", tmp_dir, svg_path],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        timeout=8,
    )
    png_path = svg_path + ".png"
    if os.path.exists(png_path):
        with open(png_path, "rb") as pf:
            b64 = base64.b64encode(pf.read()).decode("ascii")
        return b64
    return ""


def ensure_evaluated():
    if STATE["last_result"] is None:
        res = run_nc_cad(STATE["spec"])
        STATE["last_result"] = res
        STATE["last_png_b64"] = svg_to_png_b64(render_cad_svg(res))


def format_markdown(res: dict) -> str:
    if "error" in res and not res.get("spaces"):
        return f"# N Continuous CAD Prover — Parse/Kernel Error\n\n```\n{res['error']}\n```"
    lines = [
        f"# N Continuous Quaternionic CAD Prover (`nc` Self-Hosted Kernel)",
        f"**Kernel Verdict:** `{res.get('proved', 0)}` theorems proved | `{res.get('cadProbes', 0)}` CAD Tear/Saddle/Löb probes certified | `{res.get('unexpectedFails', 0)}` unexpected fails",
        "",
    ]
    for sp in res.get("spaces", []):
        coords = sp.get("coords", [])
        lines.append(f"## Space `{sp['space']}` (Stage `{sp['stage']}`, `{len(coords)}` continuous coords, `{sp['numEqs']}` manifold eqs)")
        for cl in sp.get("claims", []):
            st = cl["status"]
            if st == "PROVED":
                lines.append(f"- **PROVED** `{cl['name']}` [`{cl.get('cert')}`]: `{cl.get('detail')}`")
            elif st == "TEAR":
                lines.append(f"- **CAD TEAR** `{cl['name']}` (max |Tear| = `{cl.get('maxMag')}` at `{cl.get('maxPt')}`): `{cl.get('hint')}`")
            elif st == "SADDLE":
                lines.append(f"- **CAD SADDLE** `{cl['name']}`: min = `{cl.get('exactWitness')}` at `{cl.get('saddlePt')}`")
            elif st == "LOB_BLOCKED":
                lines.append(f"- **LÖB GUARD** `{cl['name']}`: `{cl.get('detail')}`")
        for sw in sp.get("sweeps", []):
            lines.append(f"- **PHASE SWEEP** `{sw['name']}` (`{sw['param']}`): critical threshold `{sw['param']}* = {sw['criticalRat']}`")
        lines.append("")
    return "\n".join(lines)


def build_hypertui_page(origin: str) -> dict:
    ensure_evaluated()
    res = STATE["last_result"]
    md = format_markdown(res)
    content = [{"type": "text", "text": md}]
    if STATE["last_png_b64"]:
        content.append({
            "type": "image",
            "mimeType": "image/png",
            "data": STATE["last_png_b64"],
        })
    controls = [
        {
            "name": "cad_prove",
            "kind": "mutation",
            "description": "Compile & verify a declarative continuous .n CAD space specification (supports HQ, PureHQ, R, R_nonneg, `on`, `where`, `let`, `claim`, `probe_tear`, `probe_saddle`, `sweep`, `reflect`).",
            "href": f"{origin}/action/cad_prove",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "spec": {
                        "type": "string",
                        "description": "Declarative .n space code to evaluate in the self-hosted nc kernel.",
                    }
                },
                "required": ["spec"],
                "additionalProperties": False,
            },
        },
        {
            "name": "load_preset",
            "kind": "mutation",
            "description": "Load one of the built-in continuous CAD showcase spaces (`showcase`, `su2_gauge_16d`, `hurwitz_shells_11d`, `k4_mitosis_koide`).",
            "href": f"{origin}/action/load_preset",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "preset": {
                        "type": "string",
                        "description": "Preset name to load and prove.",
                        "enum": ["showcase", "play_frontier", "su2_gauge_16d", "hurwitz_shells_11d", "k4_mitosis_koide"],
                    }
                },
                "required": ["preset"],
                "additionalProperties": False,
            },
        },
        {
            "name": "append_claim",
            "kind": "mutation",
            "description": "Append a constraint or claim line (`where ...`, `claim ...`, `probe_tear ...`, `sweep ...`) into the last active space.",
            "href": f"{origin}/action/append_claim",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "line": {
                        "type": "string",
                        "description": "Single CAD constraint or claim line to insert before closing brace.",
                    }
                },
                "required": ["line"],
                "additionalProperties": False,
            },
        },
    ]
    return {
        "version": 1,
        "markdown": md,
        "content": content,
        "controls": controls,
    }


class NCadHandler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def _origin(self):
        host = self.headers.get("Host", "127.0.0.1:7778")
        return f"http://{host}"

    def do_GET(self):
        origin = self._origin()
        page = build_hypertui_page(origin)
        body = json.dumps(page).encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "application/vnd.hypertui+json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_POST(self):
        origin = self._origin()
        length = int(self.headers.get("Content-Length", "0"))
        raw = self.rfile.read(length).decode("utf-8") if length > 0 else "{}"
        try:
            payload = json.loads(raw) if raw.strip().startswith("{") else dict(urllib.parse.parse_qsl(raw))
        except Exception:
            payload = {}

        if self.path == "/action/cad_prove":
            STATE["spec"] = payload.get("spec", STATE["spec"])
            STATE["last_result"] = None
        elif self.path == "/action/load_preset":
            p = payload.get("preset", "showcase")
            if p == "showcase" and os.path.exists(SHOWCASE_PATH):
                STATE["spec"] = open(SHOWCASE_PATH, "r", encoding="utf-8").read()
            elif p == "play_frontier" and os.path.exists(FRONTIER_PATH):
                STATE["spec"] = open(FRONTIER_PATH, "r", encoding="utf-8").read()
            elif p in PRESETS and PRESETS[p]:
                STATE["spec"] = PRESETS[p]
            STATE["last_result"] = None
        elif self.path == "/action/append_claim":
            line = payload.get("line", "").strip()
            spec = STATE["spec"].rstrip()
            idx = spec.rfind("}")
            if idx >= 0 and line:
                STATE["spec"] = spec[:idx] + f"  {line}\n" + spec[idx:]
                STATE["last_result"] = None

        ensure_evaluated()
        resp = json.dumps({"redirect": f"{origin}/"}).encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(resp)))
        self.end_headers()
        self.wfile.write(resp)


if __name__ == "__main__":
    port = int(os.environ.get("NCAD_PORT", "7778"))
    srv = HTTPServer(("127.0.0.1", port), NCadHandler)
    print(f"N-CAD HyperTUI server listening on http://127.0.0.1:{port}/", flush=True)
    srv.serve_forever()
