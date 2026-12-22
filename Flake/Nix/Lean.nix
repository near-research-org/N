{ stdenvNoCC, fetchurl, zstd, auditSource }:

let
  version = "4.32.2";
in
{
  # Unpack on the host without executing or patching the Linux binaries.
  lean = stdenvNoCC.mkDerivation {
    pname = "lean-linux-aarch64";
    inherit version;
    src = fetchurl {
      url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-linux_aarch64.tar.zst";
      hash = "sha256-ea7n7JD3IXV9Q/dddf4uZZ3tB/C05fFWnpKsmhg+P4E=";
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
