const PAPER_REF = "__PAPER_REF__";
const PINNED_REF = PAPER_REF === "__PAPER_REF__" ? "main" : PAPER_REF;
const RAW_PDF_V2 = `https://raw.githubusercontent.com/near-research-org/N/${PINNED_REF}/PAPER_v2.pdf`;
const RAW_PDF_V1 = `https://raw.githubusercontent.com/near-research-org/N/${PINNED_REF}/PAPER.pdf`;

const HOME_HTML = `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Near</title>
  <meta name="description" content="My mission is to Change Human Nature and Free the World.">
  <style>
    * { box-sizing: border-box; }
    html, body {
      margin: 0;
      padding: 0;
      min-height: 100%;
      background: #ffffff;
      color: #111113;
      font-family: -apple-system, BlinkMacSystemFont, "Inter", "Helvetica Neue", sans-serif;
      -webkit-font-smoothing: antialiased;
      overflow-x: hidden;
    }
    .stage {
      position: fixed;
      inset: 0;
      pointer-events: none;
      z-index: 0;
      overflow: hidden;
      background: #ffffff;
    }
    #q-light {
      position: absolute;
      inset: -12%;
      width: 124%;
      height: 124%;
      filter: blur(72px) saturate(1.15);
      opacity: 0.92;
    }
    #q-wire {
      position: absolute;
      inset: 0;
      width: 100%;
      height: 100%;
      filter: blur(0.45px);
      opacity: 0.95;
    }
    .veil {
      position: absolute;
      inset: 0;
      background: radial-gradient(
        ellipse 58% 52% at 50% 46%,
        rgba(255, 255, 255, 0.72) 0%,
        rgba(255, 255, 255, 0.36) 55%,
        rgba(255, 255, 255, 0.04) 100%
      );
    }
    main {
      position: relative;
      z-index: 1;
      max-width: 640px;
      margin: 0 auto;
      padding: clamp(72px, 18vh, 180px) 28px 96px;
    }
    .brand {
      font-family: "Iowan Old Style", "Palatino Linotype", Georgia, serif;
      font-size: 1.05rem;
      letter-spacing: 0.04em;
      color: rgba(17, 17, 19, 0.56);
      margin: 0 0 28px;
      font-weight: 400;
    }
    h1 {
      font-family: "Iowan Old Style", "Palatino Linotype", "Book Antiqua", Georgia, serif;
      font-weight: 400;
      font-size: clamp(2.05rem, 4.8vw, 3.15rem);
      line-height: 1.18;
      letter-spacing: -0.022em;
      color: #111113;
      margin: 0 0 64px;
      max-width: 19ch;
    }
    .section-label {
      font-size: 0.7rem;
      font-weight: 500;
      letter-spacing: 0.16em;
      text-transform: uppercase;
      color: rgba(17, 17, 19, 0.44);
      margin: 0 0 14px;
    }
    .paper-row {
      display: flex;
      align-items: baseline;
      justify-content: space-between;
      gap: 20px;
      text-decoration: none;
      color: inherit;
      padding: 22px 18px;
      margin: 0 -18px;
      border-top: 1px solid rgba(17, 17, 19, 0.10);
      border-bottom: 1px solid rgba(17, 17, 19, 0.10);
      border-radius: 10px;
      background: rgba(255, 255, 255, 0.32);
      backdrop-filter: blur(10px);
      -webkit-backdrop-filter: blur(10px);
      transition: background 180ms ease, border-color 180ms ease, transform 180ms ease;
    }
    .paper-row:hover {
      background: rgba(255, 255, 255, 0.78);
      border-color: rgba(17, 17, 19, 0.18);
      transform: translateY(-1px);
    }
    .paper-title {
      font-family: "Iowan Old Style", "Palatino Linotype", Georgia, serif;
      font-size: clamp(1.16rem, 2.2vw, 1.32rem);
      line-height: 1.3;
      color: #111113;
      margin: 0 0 5px;
    }
    .paper-sub {
      font-size: 0.92rem;
      color: rgba(17, 17, 19, 0.56);
      margin: 0;
    }
    .paper-action {
      flex-shrink: 0;
      font-size: 0.82rem;
      letter-spacing: 0.06em;
      text-transform: uppercase;
      color: rgba(17, 17, 19, 0.48);
      transition: color 160ms ease, transform 160ms ease;
    }
    .paper-row:hover .paper-action {
      color: #111113;
      transform: translate(2px, -1px);
    }
    .meta-links {
      display: flex;
      gap: 22px;
      margin-top: 18px;
      font-size: 0.84rem;
    }
    .meta-links a {
      color: rgba(17, 17, 19, 0.48);
      text-decoration: none;
      border-bottom: 1px solid transparent;
      padding-bottom: 1px;
      transition: color 140ms ease, border-color 140ms ease;
    }
    .meta-links a:hover {
      color: #111113;
      border-bottom-color: rgba(17, 17, 19, 0.45);
    }
    @media (max-width: 520px) {
      .paper-row {
        flex-direction: column;
        gap: 10px;
      }
    }
  </style>
</head>
<body>
  <div class="stage" aria-hidden="true">
    <canvas id="q-light"></canvas>
    <canvas id="q-wire"></canvas>
    <div class="veil"></div>
  </div>
  <main>
    <p class="brand">Near</p>
    <h1>My mission is to Change Human Nature and Free the World.</h1>
    <p class="section-label">Research</p>
    <a class="paper-row" href="/quasi-toe.pdf">
      <div>
        <div class="paper-title">A Proof of the Mathematical Quasi-Theory of Everything</div>
        <p class="paper-sub">Version 2: The Four-Pillar Fundamental Theorem of N &middot; First step toward Hilbert's 6th Problem</p>
      </div>
      <span class="paper-action">PDF &#8599;</span>
    </a>
    <div class="meta-links">
      <a href="/proof">Lean 4 proof</a>
      <a href="/quasi-toe-v1.pdf">Version 1 PDF</a>
      <a href="/repo">GitHub</a>
    </div>
  </main>
  <script>
    (function () {
      const lightCanvas = document.getElementById("q-light");
      const wireCanvas = document.getElementById("q-wire");
      const lctx = lightCanvas.getContext("2d");
      const wctx = wireCanvas.getContext("2d");

      const verts = [];
      for (let axis = 0; axis < 4; axis++) {
        for (const s of [-1, 1]) {
          const v = [0, 0, 0, 0];
          v[axis] = s;
          verts.push(v);
        }
      }
      for (const a of [-0.5, 0.5]) {
        for (const b of [-0.5, 0.5]) {
          for (const c of [-0.5, 0.5]) {
            for (const d of [-0.5, 0.5]) {
              verts.push([a, b, c, d]);
            }
          }
        }
      }

      const edges = [];
      for (let i = 0; i < verts.length; i++) {
        for (let j = i + 1; j < verts.length; j++) {
          const dot =
            verts[i][0] * verts[j][0] +
            verts[i][1] * verts[j][1] +
            verts[i][2] * verts[j][2] +
            verts[i][3] * verts[j][3];
          if (Math.abs(dot - 0.5) < 1e-6) {
            edges.push([i, j]);
          }
        }
      }

      function qmul(a, b) {
        return [
          a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
          a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
          a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
          a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0]
        ];
      }

      function qaxis(angle, x, y, z) {
        const inv = 1 / Math.hypot(x, y, z);
        const s = Math.sin(angle);
        return [Math.cos(angle), x * inv * s, y * inv * s, z * inv * s];
      }

      const glowColors = [
        [186, 218, 255],
        [216, 210, 254],
        [254, 236, 198],
        [248, 216, 232]
      ];

      let width = 0, height = 0, dpr = 1;
      let mx = 0, my = 0, tx = 0, ty = 0;

      function resize() {
        dpr = Math.min(window.devicePixelRatio || 1, 2);
        width = window.innerWidth;
        height = window.innerHeight;
        wireCanvas.width = Math.round(width * dpr);
        wireCanvas.height = Math.round(height * dpr);
        wctx.setTransform(dpr, 0, 0, dpr, 0, 0);

        const lw = Math.round(width * 0.5);
        const lh = Math.round(height * 0.5);
        lightCanvas.width = lw;
        lightCanvas.height = lh;
      }

      window.addEventListener("resize", resize);
      window.addEventListener("pointermove", function (e) {
        tx = (e.clientX / Math.max(width, 1) - 0.5) * 0.45;
        ty = (e.clientY / Math.max(height, 1) - 0.5) * 0.45;
      }, { passive: true });

      resize();

      const reduced = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
      const start = performance.now();

      function render(now) {
        const t = reduced ? 12.0 : (now - start) * 0.00018;
        mx += (tx - mx) * 0.04;
        my += (ty - my) * 0.04;

        const qL = qaxis(t * 0.92 + mx * 0.6, 1, 1, 1);
        const qR = qaxis(t * 0.61 + my * 0.6, 1, 2, -1);

        const cx = width * 0.54;
        const cy = height * 0.48;
        const scale = Math.min(width, height) * 0.40;

        const projected = new Array(verts.length);
        for (let i = 0; i < verts.length; i++) {
          const r = qmul(qmul(qL, verts[i]), qR);
          const wPersp = 1 / (2.35 - r[0]);
          const x3 = r[1] * wPersp;
          const y3 = r[2] * wPersp;
          const z3 = r[3] * wPersp;
          const zPersp = 1 / (2.55 - z3);
          const x2 = cx + x3 * zPersp * scale * 2.15;
          const y2 = cy + y3 * zPersp * scale * 2.15;
          const depth = Math.max(0, Math.min(1, (r[0] + r[3] * 0.5 + 1.4) / 2.8));
          projected[i] = { x: x2, y: y2, depth: depth, w: r[0] };
        }

        const lw = lightCanvas.width;
        const lh = lightCanvas.height;
        const sx = lw / Math.max(width, 1);
        const sy = lh / Math.max(height, 1);
        lctx.clearRect(0, 0, lw, lh);
        for (let i = 0; i < 8; i++) {
          const p = projected[i];
          const col = glowColors[i % glowColors.length];
          const gx = p.x * sx;
          const gy = p.y * sy;
          const rad = Math.min(lw, lh) * (0.24 + p.depth * 0.14);
          const alpha = 0.16 + p.depth * 0.20;
          const grad = lctx.createRadialGradient(gx, gy, 0, gx, gy, rad);
          grad.addColorStop(0, "rgba(" + col[0] + "," + col[1] + "," + col[2] + "," + alpha.toFixed(3) + ")");
          grad.addColorStop(1, "rgba(" + col[0] + "," + col[1] + "," + col[2] + ",0)");
          lctx.fillStyle = grad;
          lctx.beginPath();
          lctx.arc(gx, gy, rad, 0, Math.PI * 2);
          lctx.fill();
        }

        wctx.clearRect(0, 0, width, height);
        wctx.lineCap = "round";
        for (let k = 0; k < edges.length; k++) {
          const a = projected[edges[k][0]];
          const b = projected[edges[k][1]];
          const d = (a.depth + b.depth) * 0.5;
          const alpha = 0.022 + d * d * 0.115;
          wctx.strokeStyle = "rgba(18, 22, 32, " + alpha.toFixed(3) + ")";
          wctx.lineWidth = 0.55 + d * 0.75;
          wctx.beginPath();
          wctx.moveTo(a.x, a.y);
          wctx.lineTo(b.x, b.y);
          wctx.stroke();
        }

        for (let i = 0; i < projected.length; i++) {
          const p = projected[i];
          const alpha = 0.05 + p.depth * p.depth * 0.22;
          const r = 1.1 + p.depth * 1.7;
          wctx.fillStyle = "rgba(18, 22, 32, " + alpha.toFixed(3) + ")";
          wctx.beginPath();
          wctx.arc(p.x, p.y, r, 0, Math.PI * 2);
          wctx.fill();
        }

        if (!reduced) {
          requestAnimationFrame(render);
        }
      }

      requestAnimationFrame(render);
    })();
  </script>
</body>
</html>`;

export default {
  async fetch(request) {
    const url = new URL(request.url);
    const path = url.pathname;

    if (path === "/" || path === "/index.html") {
      return new Response(request.method === "HEAD" ? null : HOME_HTML, {
        status: 200,
        headers: {
          "Content-Type": "text/html; charset=utf-8",
          "Cache-Control": "public, max-age=60"
        }
      });
    }

    if (path === "/proof" || path === "/FTN_v2_4Pillar.lean") {
      return Response.redirect(`https://github.com/near-research-org/N/blob/${PINNED_REF}/nc/lean_out/FTN_v2_4Pillar.lean`, 302);
    }

    if (path === "/FTN.lean" || path === "/proof-v1") {
      return Response.redirect(`https://github.com/near-research-org/N/blob/${PINNED_REF}/nc/lean_out/FTN.lean`, 302);
    }

    if (path === "/repo" || path === "/github") {
      return Response.redirect(`https://github.com/near-research-org/N/tree/${PINNED_REF}`, 302);
    }

    if (path === "/quasi-toe.pdf" || path === "/quasi-toe" || path === "/paper" || path === "/paper.pdf" || path === "/quasi-toe-v2.pdf") {
      const upstream = await fetch(RAW_PDF_V2, {
        cf: { cacheEverything: true, cacheTtl: 300 }
      });
      if (!upstream.ok) {
        return Response.redirect(`https://github.com/near-research-org/N/blob/${PINNED_REF}/PAPER_v2.pdf`, 302);
      }
      const headers = new Headers();
      headers.set("Content-Type", "application/pdf");
      headers.set("Content-Disposition", 'inline; filename="quasi-toe-v2.pdf"');
      headers.set("Cache-Control", "public, max-age=60");
      return new Response(request.method === "HEAD" ? null : upstream.body, {
        status: 200,
        headers
      });
    }

    if (path === "/quasi-toe-v1.pdf" || path === "/v1") {
      const upstream = await fetch(RAW_PDF_V1, {
        cf: { cacheEverything: true, cacheTtl: 300 }
      });
      if (!upstream.ok) {
        return Response.redirect(`https://github.com/near-research-org/N/blob/${PINNED_REF}/PAPER.pdf`, 302);
      }
      const headers = new Headers();
      headers.set("Content-Type", "application/pdf");
      headers.set("Content-Disposition", 'inline; filename="quasi-toe-v1.pdf"');
      headers.set("Cache-Control", "public, max-age=60");
      return new Response(request.method === "HEAD" ? null : upstream.body, {
        status: 200,
        headers
      });
    }

    return Response.redirect(new URL("/", url.origin).toString(), 302);
  }
};
