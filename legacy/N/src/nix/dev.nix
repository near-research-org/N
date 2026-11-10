# Local dev: the pinned Lean plus the tools N runs. N's AWS job runs in this
# same shell (../cloud/nix/worker.nix).
{ pkgs }:
let
  # Official Lean 4.34.1 binary release, pinned by SHA256.
  lean = pkgs.callPackage ({ lib, stdenv, fetchurl, zstd, autoPatchelfHook }:
    let
      releases = {
        x86_64-linux = { platform = "linux"; sha256 = "47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4"; };
        aarch64-linux = { platform = "linux_aarch64"; sha256 = "fdb974c2cdb4627e090d5d4007b913e09d13c4868720fb5594e22808b3de9e37"; };
        aarch64-darwin = { platform = "darwin_aarch64"; sha256 = "65f22a4f047738ec742667b3247e836a86ebf06eabc12655c3dee00637e37866"; };
        x86_64-darwin = { platform = "darwin"; sha256 = "c2fee70250444e46c1106a27bddfef948d1e563eef431eaac05bb946b2f73d3a"; };
      };
      release = releases.${stdenv.hostPlatform.system};
    in stdenv.mkDerivation {
      pname = "lean";
      version = "4.34.1";
      src = fetchurl {
        url = "https://github.com/leanprover/lean4/releases/download/v4.34.1/lean-4.34.1-${release.platform}.tar.zst";
        inherit (release) sha256;
      };
      nativeBuildInputs = [ zstd ] ++ lib.optionals stdenv.hostPlatform.isLinux [ autoPatchelfHook ];
      buildInputs = lib.optionals stdenv.hostPlatform.isLinux [ stdenv.cc.cc.lib ];
      dontConfigure = true;
      dontBuild = true;
      dontStrip = true;
      installPhase = ''
        runHook preInstall
        mkdir -p "$out"
        cp -a . "$out/"
        runHook postInstall
      '';
      meta = {
        description = "Official Lean 4.34.1 binary release, content-pinned";
        homepage = "https://github.com/leanprover/lean4/releases/tag/v4.34.1";
        license = lib.licenses.asl20;
        platforms = builtins.attrNames releases;
      };
    }) { };
in {
  inherit lean;
  shell = pkgs.mkShell {
    packages = (with pkgs; [ awscli2 opentofu git jq python312 uv curl zstd gnutar gzip ])
      ++ [ lean pkgs.gnumake pkgs.stdenv.cc ];
    shellHook = ''
      export N_LEAN="${lean}/bin/lean"
      export N_LAKE="${lean}/bin/lake"
      export N1_ZONEINFO="${pkgs.tzdata}/share/zoneinfo"
    '';
  };
}
