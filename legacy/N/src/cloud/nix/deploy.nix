# The tools to deploy worker.nix and storage.nix: OpenTofu, the AWS CLI and helpers.
{ pkgs }:
pkgs.mkShell {
  packages = with pkgs; [ awscli2 opentofu git jq python312 uv curl zstd gnutar gzip ];
}
