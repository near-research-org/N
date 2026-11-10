# The Linux x86_64 shell `n hammer build-leanhammer` runs in: N's Lean with
# pinned LLVM 19 and libc++, selected ahead of Lean's bundled compiler.
{ pkgs, lean }:
(pkgs.mkShell.override { stdenv = pkgs.llvmPackages_19.libcxxStdenv; }) {
  packages = (with pkgs; [ awscli2 opentofu git jq python312 uv curl zstd gnutar gzip ])
    ++ [ lean pkgs.llvmPackages_19.libcxxClang pkgs.llvmPackages_19.libcxx pkgs.unzip ];
  N1_LIBCXX_LIB = "${pkgs.lib.getLib pkgs.llvmPackages_19.libcxx}/lib";
  shellHook = ''
    export N_LEAN="${lean}/bin/lean"
    export N_LAKE="${lean}/bin/lake"
    export N1_ZONEINFO="${pkgs.tzdata}/share/zoneinfo"
    export PATH="${pkgs.llvmPackages_19.libcxxClang}/bin:$PATH"
  '';
}
