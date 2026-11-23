"""Check the AWS projection of a worker declared by an N project."""

import unittest

from inventions.program.aws_worker import emit_aws_worker


class AWSWorkerTests(unittest.TestCase):
    def setUp(self):
        self.spec = {"system": "x86_64-linux", "region": "us-east-1",
                     "instanceType": "m7i.large", "rootGiB": 48}
        self.pins = {"awsProviderVersion": "6.62.0"}
        self.config = emit_aws_worker(self.spec, self.pins, "workspace")

    def test_projection_uses_a_pinned_image_and_existing_network(self):
        self.assertEqual(self.config["provider"]["aws"], {"region": "us-east-1"})
        self.assertEqual(self.config["terraform"]["required_providers"]["aws"],
                         {"source": "hashicorp/aws", "version": "= 6.62.0"})
        self.assertEqual(set(self.config["resource"]),
                         {"aws_instance", "aws_ebs_volume", "aws_volume_attachment"})
        self.assertEqual(set(self.config["resource"]["aws_instance"]), {"worker"})
        worker = self.config["resource"]["aws_instance"]["worker"]
        self.assertEqual(worker["ami"], "${data.aws_ami.worker.id}")
        self.assertEqual(self.config["data"]["aws_ami"]["worker"]["filter"],
                         {"name": "image-id", "values": ["${var.ami_id}"]})
        self.assertEqual(worker["instance_type"], "m7i.large")
        self.assertEqual(worker["subnet_id"], "${data.aws_subnet.worker.id}")
        self.assertEqual(worker["vpc_security_group_ids"], ["${var.security_group_id}"])
        self.assertEqual(worker["iam_instance_profile"], "${var.iam_instance_profile}")
        self.assertIsNone(self.config["variable"]["iam_instance_profile"]["default"])
        for required in ("ami_id", "subnet_id", "security_group_id"):
            self.assertNotIn("default", self.config["variable"][required])

    def test_worker_has_private_encrypted_defaults(self):
        worker = self.config["resource"]["aws_instance"]["worker"]
        public_ip = self.config["variable"]["associate_public_ip_address"]
        self.assertEqual(public_ip["type"], "bool")
        self.assertIs(public_ip["default"], False)
        self.assertIs(public_ip["nullable"], False)
        self.assertEqual(worker["associate_public_ip_address"], "${var.associate_public_ip_address}")
        self.assertNotIn("key_name", worker)
        self.assertEqual(worker["lifecycle"]["precondition"][0]["condition"],
                         "${!data.aws_subnet.worker.assign_ipv6_address_on_creation}")
        self.assertEqual(worker["metadata_options"]["http_tokens"], "required")
        self.assertEqual(worker["metadata_options"]["http_put_response_hop_limit"], 1)
        self.assertEqual(worker["root_block_device"], {
            "volume_type": "gp3", "volume_size": 48,
            "encrypted": True, "delete_on_termination": True,
        })

    def test_codex_state_uses_a_separate_encrypted_volume(self):
        resources = self.config["resource"]
        volume = resources["aws_ebs_volume"]["codex_state"]
        self.assertIs(volume["encrypted"], True)
        self.assertEqual(volume["availability_zone"], "${data.aws_subnet.worker.availability_zone}")
        worker = resources["aws_instance"]["worker"]
        self.assertEqual(worker["user_data"], "${aws_ebs_volume.codex_state.id}")
        self.assertEqual(resources["aws_volume_attachment"]["codex_state"], {
            "device_name": "/dev/sdf",
            "volume_id": "${aws_ebs_volume.codex_state.id}",
            "instance_id": "${aws_instance.worker.id}",
            "stop_instance_before_detaching": True,
        })

    def test_manifest_tags_do_not_become_terraform_expressions(self):
        config = emit_aws_worker(self.spec, self.pins, "literal${var.ami_id}%{ endif }")
        self.assertEqual(config["resource"]["aws_instance"]["worker"]["tags"]["Name"],
                         "literal$${var.ami_id}%%{ endif }-worker")

    def test_aws_checks_image_and_instance_type_architectures(self):
        worker = self.config["resource"]["aws_instance"]["worker"]
        conditions = [guard["condition"] for guard in worker["lifecycle"]["precondition"]]
        self.assertIn('${data.aws_ami.worker.architecture == "x86_64"}', conditions)
        self.assertIn('${contains(data.aws_ec2_instance_type.worker.supported_architectures, "x86_64")}',
                      conditions)
        self.assertIn('${data.aws_ec2_instance_type.worker.hypervisor == "nitro"}', conditions)
