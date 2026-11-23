"""Lower a checked N worker specification to an AWS root module."""

from __future__ import annotations


def _literal(value: str) -> str:
    """Keep manifest strings out of Terraform's expression language."""
    return value.replace("${", "$${").replace("%{", "%%{")


def _id_variable(prefix: str, name: str, description: str) -> dict:
    pattern = f"^{prefix}-([a-f0-9]{{8}}|[a-f0-9]{{17}})$"
    return {
        "type": "string",
        "description": description,
        "nullable": False,
        "validation": {
            "condition": f'${{can(regex("{pattern}", var.{name}))}}',
            "error_message": f"Provide an explicit AWS {prefix} ID.",
        },
    }


def emit_aws_worker(worker: dict, pins: dict, project_name: str) -> dict:
    """Build one EC2 worker using a caller's network and a published image."""
    architecture = {"x86_64-linux": "x86_64", "aarch64-linux": "arm64"}[worker["system"]]
    instance_type = _literal(worker["instanceType"])
    return {
        "terraform": {
            "required_version": ">= 1.8.0, < 2.0.0",
            "required_providers": {
                "aws": {
                    "source": "hashicorp/aws",
                    "version": "= " + pins["awsProviderVersion"],
                },
            },
        },
        "provider": {"aws": {"region": _literal(worker["region"])}},
        "variable": {
            "ami_id": _id_variable(
                "ami", "ami_id",
                "AMI ID registered from the pinned N worker image in this AWS region.",
            ),
            "subnet_id": _id_variable(
                "subnet", "subnet_id",
                "Existing worker subnet with automatic IPv6 address assignment disabled.",
            ),
            "security_group_id": _id_variable(
                "sg", "security_group_id",
                "Existing security group for the worker in the supplied subnet's VPC.",
            ),
            "iam_instance_profile": {
                "type": "string",
                "default": None,
                "description": "Optional existing IAM instance profile name for the worker.",
            },
            "associate_public_ip_address": {
                "type": "bool",
                "default": False,
                "nullable": False,
                "description": (
                    "Assign an IPv4 address for outbound access through an internet gateway. "
                    "Use a security group with no inbound rules for an SSM-managed worker."
                ),
            },
        },
        "data": {
            "aws_subnet": {"worker": {"id": "${var.subnet_id}"}},
            "aws_ami": {
                "worker": {"filter": {"name": "image-id", "values": ["${var.ami_id}"]}},
            },
            "aws_ec2_instance_type": {"worker": {"instance_type": instance_type}},
        },
        "resource": {
            "aws_instance": {
                "worker": {
                    "ami": "${data.aws_ami.worker.id}",
                    "instance_type": instance_type,
                    "subnet_id": "${data.aws_subnet.worker.id}",
                    "vpc_security_group_ids": ["${var.security_group_id}"],
                    "iam_instance_profile": "${var.iam_instance_profile}",
                    "associate_public_ip_address": "${var.associate_public_ip_address}",
                    "user_data": "${aws_ebs_volume.codex_state.id}",
                    "user_data_replace_on_change": True,
                    "metadata_options": {
                        "http_endpoint": "enabled",
                        "http_protocol_ipv6": "disabled",
                        "http_put_response_hop_limit": 1,
                        "http_tokens": "required",
                        "instance_metadata_tags": "disabled",
                    },
                    "root_block_device": {
                        "volume_type": "gp3",
                        "volume_size": worker["rootGiB"],
                        "encrypted": True,
                        "delete_on_termination": True,
                    },
                    "lifecycle": {
                        "precondition": [
                            {
                                "condition": "${!data.aws_subnet.worker.assign_ipv6_address_on_creation}",
                                "error_message": "The worker subnet must disable automatic IPv6 address assignment.",
                            },
                            {
                                "condition": f'${{data.aws_ami.worker.architecture == "{architecture}"}}',
                                "error_message": f"The worker AMI must use the {architecture} architecture.",
                            },
                            {
                                "condition": (
                                    f'${{contains(data.aws_ec2_instance_type.worker.supported_architectures, "{architecture}")}}'
                                ),
                                "error_message": f"The EC2 instance type must support the {architecture} architecture.",
                            },
                            {
                                "condition": '${data.aws_ec2_instance_type.worker.hypervisor == "nitro"}',
                                "error_message": "The worker uses Nitro NVMe to identify its Codex state volume.",
                            },
                        ],
                    },
                    "tags": {"Name": _literal(f"{project_name}-worker"), "ManagedBy": "N"},
                },
            },
            "aws_ebs_volume": {
                "codex_state": {
                    "availability_zone": "${data.aws_subnet.worker.availability_zone}",
                    "size": 4,
                    "type": "gp3",
                    "encrypted": True,
                    "tags": {
                        "Name": _literal(f"{project_name}-codex-state"),
                        "ManagedBy": "N",
                    },
                },
            },
            "aws_volume_attachment": {
                "codex_state": {
                    "device_name": "/dev/sdf",
                    "volume_id": "${aws_ebs_volume.codex_state.id}",
                    "instance_id": "${aws_instance.worker.id}",
                    "stop_instance_before_detaching": True,
                },
            },
        },
        "output": {
            "instance_id": {"value": "${aws_instance.worker.id}"},
            "private_ip": {"value": "${aws_instance.worker.private_ip}"},
            "codex_state_volume_id": {"value": "${aws_ebs_volume.codex_state.id}"},
        },
    }
