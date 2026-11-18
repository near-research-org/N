{ pkgs, codex, tools, bridge, ... }:

let
  account = "n-codex";
  state = "/var/lib/n-codex";
  home = "${state}/home";
  prepareState = ''
    if [[ "$(id -un)" != "${account}" ]]; then
      echo "Run this command as the n-codex service account." >&2
      exit 1
    fi
    if ! mountpoint -q ${state} || [[ ! -w ${home} ]]; then
      echo "The Codex state volume is not ready. Check n-codex-state.service." >&2
      exit 1
    fi
    umask 077
    export HOME=${home}
    export CODEX_HOME="$HOME/.codex"
    unset CODEX_ACCESS_TOKEN CODEX_API_KEY OPENAI_API_KEY
  '';
  harness = pkgs.writeShellApplication {
    name = "n-codex";
    runtimeInputs = [ pkgs.bubblewrap pkgs.coreutils pkgs.ripgrep pkgs.util-linux ];
    text = ''
      ${prepareState}
      exec ${codex}/bin/codex \
        -c 'cli_auth_credentials_store="file"' \
        -c 'forced_login_method="chatgpt"' "$@"
    '';
  };
  provider = pkgs.writeShellScript "n-hypertui-mcp" ''
    exec ${pkgs.python3}/bin/python3 ${./n-hypertui-mcp.py} \
      --world-executable ${tools}/bin/hypertui --state ${home}/release.n
  '';
  hypertui = pkgs.writeShellApplication {
    name = "n-hypertui-codex";
    runtimeInputs = [ pkgs.coreutils pkgs.util-linux ];
    text = ''
      if [[ $# -ne 1 ]]; then
        echo "Usage: n-hypertui-codex PROMPT" >&2
        exit 2
      fi
      ${prepareState}
      export CODEX=${harness}/bin/n-codex
      export HYPERTUI_MCP=${provider}
      unset HYPERTUI_PAGE_FILE HYPERTUI_CODEX_CONFIG_JSON HYPERTUI_INSTRUCTIONS
      HYPERTUI_RUNTIME_DIR="$(mktemp -d)"
      export HYPERTUI_RUNTIME_DIR
      trap 'rm -rf -- "$HYPERTUI_RUNTIME_DIR"' EXIT
      export HYPERTUI_WORK_DIR="$HYPERTUI_RUNTIME_DIR/work"
      mkdir "$HYPERTUI_WORK_DIR"
      cd "$HYPERTUI_WORK_DIR"
      if [[ ! -s "$CODEX_HOME/models_cache.json" ]]; then
        timeout 60s "$CODEX" debug models >/dev/null
      fi
      ${bridge}/bin/hypertui-codex "$1"
    '';
  };
in
{
  users.groups.${account}.gid = 1680;
  users.users.${account} = {
    isSystemUser = true;
    group = account;
    uid = 1680;
    inherit home;
  };

  environment.systemPackages = [ harness hypertui ];
  environment.etc."codex/requirements.toml".text = ''
    allowed_sandbox_modes = ["read-only", "workspace-write"]

    [permissions.filesystem]
    deny_read = ["${home}/.codex"]
  '';

  systemd.services.n-codex-state = {
    description = "Mount the persistent Codex state volume";
    wantedBy = [ "multi-user.target" ];
    wants = [ "fetch-ec2-metadata.service" ];
    after = [ "fetch-ec2-metadata.service" ];
    path = [ pkgs.e2fsprogs pkgs.util-linux ];
    unitConfig.StartLimitIntervalSec = 0;
    serviceConfig = {
      Type = "oneshot";
      RemainAfterExit = true;
      Restart = "on-failure";
      RestartSec = "10s";
    };
    script = ''
      volume="$(cat /etc/ec2-metadata/user-data)"
      if [[ ! "$volume" =~ ^vol-([a-f0-9]{8}|[a-f0-9]{17})$ ]]; then
        echo "Missing or invalid Codex state volume ID in EC2 user data." >&2
        exit 1
      fi
      disk="/dev/disk/by-id/nvme-Amazon_Elastic_Block_Store_vol''${volume#vol-}"
      test -b "$disk"
      mkdir -p ${state}
      if ! mountpoint -q ${state}; then
        signature="$(wipefs --noheadings --output TYPE "$disk")"
        case "$signature" in
          "") mkfs.ext4 -q "$disk" ;;
          ext4) ;;
          *) echo "Unexpected filesystem signature on the Codex state volume." >&2; exit 1 ;;
        esac
        mount -t ext4 -o nodev,nosuid "$disk" ${state}
      fi
      install -d -m 0700 -o ${account} -g ${account} ${home}
    '';
  };
}
