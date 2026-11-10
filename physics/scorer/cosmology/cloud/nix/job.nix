# The Linux shell the cosmology job (../job.sh) runs in on the AWS machine:
# pinned Python plus the libraries Linux scientific wheels need.
{ pkgs }:
pkgs.mkShell {
  packages = with pkgs; [ awscli2 opentofu git jq python312 uv curl zstd gnutar gzip ];
  LD_LIBRARY_PATH = pkgs.lib.makeLibraryPath [ pkgs.glibc pkgs.stdenv.cc.cc.lib pkgs.gfortran.cc.lib pkgs.zlib ];
  UV_PYTHON = "${pkgs.python312}/bin/python3.12";
  UV_PYTHON_DOWNLOADS = "never";
}
