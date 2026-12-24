{ stdenvNoCC, fetchurl, zstd, auditSource }:

let
  version = "4.32.2";
  cpu = stdenvNoCC.hostPlatform.parsed.cpu.name;
  arm = cpu == "aarch64";
  suffix = if arm then "_aarch64" else "";
in
{
  # Unpack on the host without executing or patching the Linux binaries.
  lean = stdenvNoCC.mkDerivation {
    pname = "lean-linux-${cpu}";
    inherit version;
    src = fetchurl {
      url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-linux${suffix}.tar.zst";
      hash = if arm then "sha256-ea7n7JD3IXV9Q/dddf4uZZ3tB/C05fFWnpKsmhg+P4E="
        else "sha256-XyBp5vXbc3gPN0zLSc6OpkmqIKDOvwEWgWdEyZnOcqo=";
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
