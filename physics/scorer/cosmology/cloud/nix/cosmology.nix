# Cosmology checker runs: N's worker machine, tagged for the checker, running the
# checker's job in job.nix's shell. spot = true asks for a one-time
# Spot machine (separate quota from N's On-Demand builds).
{ spot ? false, workerModule }:
{ lib, ... }:
let
  base = import workerModule {};
  original = base.resource.aws_instance.worker.user_data;
  old = ''nix develop "path:$PWD/src/nix" --command bash src/cloud/job.sh'';
  replacement = ''nix develop "path:$PWD/physics/scorer/cosmology/cloud/nix#job" --command bash physics/scorer/cosmology/cloud/job.sh'';
  parts = lib.splitString old original;
  owner = { Project = "N"; Run = "\${var.run_id}"; SourceSHA256 = "\${var.source_sha256}"; Checker = "cosmology"; };
  tagKinds = [ "aws_iam_instance_profile" "aws_iam_role" "aws_instance" "aws_internet_gateway" "aws_route_table" "aws_security_group" "aws_subnet" "aws_vpc" ];
  tagged = builtins.mapAttrs (kind: items:
    if builtins.elem kind tagKinds then builtins.mapAttrs (_: item: item // { tags = (item.tags or {}) // owner; }) items
    else items) base.resource;
  worker = tagged.aws_instance.worker // {
    user_data = builtins.replaceStrings [ old ] [ replacement ] original;
  };
  spotWorker = (builtins.removeAttrs worker [ "instance_initiated_shutdown_behavior" ]) // {
    instance_market_options = {
      market_type = "spot";
      spot_options = {
        instance_interruption_behavior = "terminate";
        spot_instance_type = "one-time";
        max_price = "0.1785";
      };
    };
  };
in
assert builtins.length parts == 2;
base // {
  resource = tagged // {
    aws_instance = tagged.aws_instance // { worker = if spot then spotWorker else worker; };
  };
}
