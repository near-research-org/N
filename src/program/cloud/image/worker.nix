{
  lib,
  pkgs,
  worker,
  tools,
  ...
}:
{
  imports = [ ./codex-harness.nix ];

  nixpkgs.hostPlatform = worker.system;
  system.stateVersion = "26.05";
  system.nixos.versionSuffix = ".${builtins.substring 0 7 worker.pins.nixpkgsRev}";

  ec2.efi = true;
  virtualisation.amazon-init.enable = false;
  amazonImage.format = "raw";
  image.baseName = "n-worker";
  virtualisation.diskSize = worker.rootMiB;

  services.openssh.enable = lib.mkForce false;
  services.amazon-ssm-agent.enable = true;
  networking.firewall.enable = true;

  nix.settings.experimental-features = [
    "nix-command"
    "flakes"
  ];
  nix.channel.enable = false;
  environment.etc."n-worker/toolchain.json".source = ./worker.json;
  environment.systemPackages = [
    tools
    pkgs.awscli2
    pkgs.git
  ];
}
