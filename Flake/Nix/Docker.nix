{ lib, dockerTools, writeText, writeShellScriptBin, linux, lean, prepareLake, revision }:

let
  sources = lib.fileset.toSource {
    root = ../../.;
    fileset = lib.fileset.fileFilter (file: file.hasExt "lean") ../../.;
  };
  tools = with linux; [ bashInteractive coreutils gitMinimal gnused bubblewrap ];
  entrypoint = writeText "start-n.sh" ''
    set -euo pipefail
    HOME="$(mktemp -d)"
    export HOME
    cd "$HOME"
    cp -R ${sources}/. .
    ${prepareLake}
    exec "$@"
  '';

  image = dockerTools.buildLayeredImage {
    name = "n-lean";
    architecture = "arm64";
    # The upstream Lean binaries expect the standard ARM Linux loader.
    extraCommands = ''
      mkdir -p bin lib tmp home root run/user
      chmod 1777 tmp
      ln -s ${linux.glibc}/lib/ld-linux-aarch64.so.1 lib/ld-linux-aarch64.so.1
      ln -s ${linux.bashInteractive}/bin/bash bin/sh
    '';
    config = {
      Labels."org.opencontainers.image.revision" = revision;
      User = "1000:1000";
      Env = [
        "PATH=${lib.makeBinPath ([ lean ] ++ tools)}:/bin"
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
    set -euo pipefail
    docker image load --input ${image}
    terminal=()
    if [[ -t 0 && -t 1 ]]; then terminal=(-it); fi
    exec docker run --rm --platform linux/arm64 --network none "''${terminal[@]}" \
      ${image.imageName}:${image.imageTag} "$@"
  '';
}
