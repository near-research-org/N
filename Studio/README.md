# N Studio

From the repository root, run `python3 -B Studio/server.py` and open <http://127.0.0.1:4173>. The editor needs no package install or build. Verification uses the existing `n-dev` container and its prebuilt Lean tools. Run also needs macOS Clang at `/usr/bin/clang`.

For iPhone access on a trusted private network, bind to the Mac’s LAN address with `--host` and open `http://<Mac-LAN-IP>:4173` in Safari. The server has no authentication. Anyone who can reach it can edit the allowlisted files and run the compiler. Stop it with Control-C. The CLI accepts `--host` and `--port`, with defaults from `STUDIO_HOST` and `STUDIO_PORT`.

- Tap the file name to switch files or create a scratch file. Drafts survive file switching in the current tab. Save writes to disk, including for editable repository files. The kernel is read-only.
- Verify and Run use the current buffer. Imports use the prebuilt modules in Docker. Save does not rebuild dependencies.
- The symbol picker includes ranked aliases such as `𝒯₃¹` and `γ₂²`. Enter the Time subscript first, then the Memory superscript. Omit zero axes. When either count exceeds one, write every positive index.
- The Visual tab previews the source. Tick follows rows in the editor. Output reports checks and native execution. The API preserves the binary’s output in `rawStdout` and terminates nonempty `stdout` with a newline.
- Each job uses a temporary UUID directory under `Flake/Lean/.lake/studio-scratch/`. If Docker overlays `.lake` with a volume, Studio mirrors the job there and removes both directories at completion.

Run `python3 -B Studio/tests/test_studio.py` with Docker running and Node.js available for the syntax highlighting test. It launches its own loopback server on an ephemeral port, checks the live pipeline and file boundaries, and stops the server.
