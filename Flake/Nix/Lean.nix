{ stdenvNoCC, fetchurl, zstd, auditSource }:

let
  version = "4.37.1";
in
{
  # Unpack on the host without executing or patching the Linux binaries.
  lean = stdenvNoCC.mkDerivation {
    pname = "lean-linux-aarch64";
    inherit version;
    src = fetchurl {
      url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-linux_aarch64.tar.zst";
      hash = "sha256-WKki35Hz/7CEY58MrMLPNwcWxSCkHSbCpNp+IvwxB48=";
    };
    nativeBuildInputs = [ zstd ];
    dontFixup = true;
    installPhase = ''
      mkdir -p "$out"
      cp -R . "$out/"
    '';
  };

  prepareLake = ''
    sed 's#^srcDir = "[.][.]/[.][.]"$#srcDir = "."#' ${../Lean/lakefile.toml} > lakefile.toml
    mkdir -p .lake/packages
    cp -R ${auditSource} .lake/packages/axiomAudit
    chmod -R u+w .lake/packages/axiomAudit
    lake --keep-toolchain update
  '';
}
