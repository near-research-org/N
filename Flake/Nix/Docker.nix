{ lib, fetchurl, jq, runCommand, dockerTools, writeText, writeShellScriptBin, linux, lean, prepareLake, revision }:

let
  architecture = linux.stdenv.hostPlatform.go.GOARCH;
  loader = if architecture == "arm64" then "lib/ld-linux-aarch64.so.1"
           else "lib64/ld-linux-x86-64.so.2";
  # Mathlib's cache client downloads and extracts release artifacts.
  tools = with linux; [ bashInteractive coreutils gitMinimal gnused gnugrep which bubblewrap curl gnutar gzip ];

  # Lean ships Clang and a linker sysroot, but only the compiler headers.
  # Expose a standalone C driver without leanc's Lean runtime libraries.
  nativeClang = runCommand "n-native-clang" {} ''
    mkdir -p "$out/bin"
    cat > "$out/bin/clang" <<'EOF'
    #!/bin/sh
    exec ${lean}/bin/clang --sysroot=${lean} -fuse-ld=lld \
      -isystem ${lean}/include/clang -isystem ${linux.glibc.dev}/include \
      -L${lean}/lib/glibc "$@" -lc_nonshared -Wl,--as-needed -l:ld.so
    EOF
    chmod +x "$out/bin/clang"
  '';

  # Bubblewrap needs namespaces and mounts inside the disposable verifier.
  # Start from Moby's default seccomp profile and retain its other restrictions.
  defaultSeccomp = fetchurl {
    url = "https://raw.githubusercontent.com/moby/profiles/4b8214fc4971e06172938a1f1554ccff6647ee80/seccomp/default.json";
    hash = "sha256-ZBa0d3B4WkGsWQc83HfZ/phRffJ5ncg+8gfmIt4wU/Y=";
  };
  verifierSeccomp = runCommand "n-verify-seccomp.json" {} ''
    ${lib.getExe jq} '.syscalls += [{
      "names": ["clone", "unshare", "mount", "mount_setattr", "umount2", "pivot_root"],
      "action": "SCMP_ACT_ALLOW"
    }]' ${defaultSeccomp} > "$out"
  '';

  imageRef = "${image.imageName}:${image.imageTag}";
  loadImage = ''
    set -euo pipefail
    # Stage Lean sources at launch. The linter also reads the original
    # Lake configuration at its repository-relative path.
    if [[ -f Lean/lakefile.toml ]]; then cd ..; fi
    test -f Flake/Lean/lakefile.toml
    umask 022
    src="$(mktemp -d)"
    trap 'rm -rf "$src"' EXIT
    find . -type d \( -name '.?*' -o -path ./N/Studio -o -path ./MillenniumProblems -o -path ./Flake/Git \) -prune -o \
      -type f \( -name '*.lean' -o -path ./Flake/Lean/lakefile.toml \) -print0 |
    while IFS= read -r -d "" file; do
      mkdir -p "$src/$(dirname "$file")"
      install -m 644 "$file" "$src/$file"
    done
    chmod 755 "$src"
    # Cloud runners can keep the built archive outside the builder's Nix store.
    if ! docker image inspect "${imageRef}" >/dev/null 2>&1; then
      docker image load --input "''${N_LEAN_ARCHIVE:-${image}}"
    fi
  '';
  entrypoint = writeText "start-n.sh" ''
    set -euo pipefail
    HOME="$(mktemp -d)"
    export HOME
    cd "$HOME"
    if [[ -d /sources ]]; then cp -R /sources/. .; fi
    ${prepareLake}
    exec "$@"
  '';

  image = dockerTools.buildLayeredImage {
    name = "n-lean";
    inherit architecture;
    # VFS copies the entire parent filesystem for each layer. Keep the
    # Nix store in one layer and the loader symlinks in the other.
    maxLayers = 2;
    # The upstream Lean binaries expect the standard Linux loader.
    extraCommands = ''
      mkdir -p bin lib lib64 tmp home root run/user var
      chmod 1777 tmp
      ln -s ${linux.glibc}/lib/${baseNameOf loader} ${loader}
      ln -s ${linux.bashInteractive}/bin/bash bin/sh
    '';
    config = {
      Labels."org.opencontainers.image.revision" = revision;
      User = "1000:1000";
      Env = [
        "PATH=${lib.makeBinPath ([ nativeClang lean ] ++ tools)}:/bin"
        "LD_LIBRARY_PATH=${lib.makeLibraryPath [ linux.glibc linux.stdenv.cc.cc.lib linux.zlib ]}"
        "LANG=C.UTF-8"
      ];
      Entrypoint = [ "${linux.bashInteractive}/bin/bash" "${entrypoint}" ];
      Cmd = [ "lake" "build" ];
    };
  };
in
{
  inherit image;
  run = writeShellScriptBin "n-docker" ''
    ${loadImage}
    terminal=()
    if [[ -t 0 && -t 1 ]]; then terminal=(-it); fi
    docker run --rm --platform linux/${architecture} --network none "''${terminal[@]}" \
      --mount "type=bind,src=$src,dst=/sources,readonly" \
      ${imageRef} "$@"
  '';

  # Docker's masked /proc prevents Bubblewrap from mounting its private procfs.
  # Only this offline verifier gets the exception. It has no workspace mounts.
  verify = writeShellScriptBin "n-verify" ''
    ${loadImage}
    docker run --rm --platform linux/${architecture} --network none \
      --mount "type=bind,src=$src,dst=/sources,readonly" \
      --read-only --tmpfs /tmp:rw,exec,nosuid,nodev --cap-drop ALL \
      --security-opt no-new-privileges --security-opt systempaths=unconfined \
      --security-opt seccomp=${verifierSeccomp} \
      ${imageRef} bash -ec '
        lake check --paranoid
        lake lint
        lake test
      '
  '';
}
