{ stdenv, lib }:
let
  worker = builtins.fromJSON (builtins.readFile ./worker.json);
in
assert builtins.hashFile "sha256" ./source/compiler.n == worker.pins.compilerSha256;
stdenv.mkDerivation {
  pname = "n-worker-tools";
  version = builtins.substring 0 12 worker.pins.compilerSha256;
  src = ./source;
  dontConfigure = true;
  doCheck = true;

  buildPhase = ''
    runHook preBuild
    $CC -std=c11 -O2 -I. compiler.c -o n-seed
    ./n-seed compiler.n stage2.c
    cmp compiler.c stage2.c
    $CC -std=c11 -O2 -I. stage2.c -o n-compiler
    ./n-compiler compiler.n stage3.c
    cmp stage2.c stage3.c
    $CC -std=c11 -O2 -I. -Dmain=n_compiler_main -c stage2.c -o compiler.o
    $CC -std=c11 -O2 -I. -DN_INSPECT_ONLY n_cli.c compiler.o -o N
    $CC -std=c11 -O2 -I. hypertui.c model.c -o hypertui
    runHook postBuild
  '';

  checkPhase = ''
    runHook preCheck
    printf ':q\n' | ./hypertui > page.txt
    grep -q '^URI: hypertui://' page.txt
    printf '%s\n' 'open compiler.n' 'inspect' 'quit' | ./N > inspection.jsonl
    test "$(grep -c '"kind":"program"' inspection.jsonl)" -eq 2
    runHook postCheck
  '';

  installPhase = ''
    runHook preInstall
    install -Dm755 n-compiler "$out/bin/n-compiler"
    install -Dm755 N "$out/bin/N"
    install -Dm755 hypertui "$out/bin/hypertui"
    install -Dm644 n_program.h "$out/include/n_program.h"
    install -Dm644 n_blob.h "$out/include/n_blob.h"
    install -Dm644 n_letters.inc "$out/include/n_letters.inc"
    runHook postInstall
  '';

  meta.platforms = lib.platforms.linux;
}
