{ patchelf, stdenv, swift }:

let
  upstreamRevision = "ac503f7f61067caca0588cf4dc0e44510311ed47";
  source = ./hypertui-codex.swift;
  # near-research-org/hypertui, app/client/Sources/hypertui-codex/main.swift.
  sourceDigest = "6e238c1db8e86c26d9defefd3abc2e8e865b12cf764ff68a8c8803fa3e94cfa1";
in
assert builtins.hashFile "sha256" source == sourceDigest;
stdenv.mkDerivation {
  pname = "n-hypertui-codex-bridge";
  version = builtins.substring 0 12 upstreamRevision;
  nativeBuildInputs = [ patchelf swift ];
  disallowedReferences = [ swift ];
  dontUnpack = true;
  dontConfigure = true;

  buildPhase = ''
    runHook preBuild
    cp ${source} main.swift
    swiftc -swift-version 5 -O main.swift -o hypertui-codex
    runHook postBuild
  '';

  installPhase = ''
    runHook preInstall
    install -Dm755 hypertui-codex "$out/bin/hypertui-codex"
    # The compiler's library paths run through symlinks in the full Swift SDK.
    # Resolve them to the individual runtime libraries used by the executable.
    ${stdenv.cc.libc.bin}/bin/ldd "$out/bin/hypertui-codex" > dependencies
    if grep -q 'not found' dependencies; then
      cat dependencies >&2
      exit 1
    fi
    rpath="$(
      awk '$2 == "=>" && $3 ~ /^\// { print $3 }' dependencies |
        while IFS= read -r library; do
          dirname "$(readlink -f "$library")"
        done |
        sort -u | paste -sd: -
    )"
    test -n "$rpath"
    patchelf --force-rpath --set-rpath "$rpath" "$out/bin/hypertui-codex"
    runHook postInstall
  '';

  passthru = { inherit upstreamRevision sourceDigest; };
  meta.platforms = [ "x86_64-linux" ];
}
