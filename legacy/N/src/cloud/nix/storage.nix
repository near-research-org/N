{ ... }: {
  terraform = {
    required_version = ">= 1.8.0, < 2.0.0";
    required_providers.aws = { source = "hashicorp/aws"; version = "6.62.0"; };
  };
  provider.aws.region = "\${var.region}";
  variable = {
    region.type = "string";
    bucket_name.type = "string";
  };
  resource = {
    aws_s3_bucket.artifacts = {
      bucket = "\${var.bucket_name}";
      force_destroy = false;
      lifecycle.prevent_destroy = true;
      tags = { Project = "N"; Purpose = "N1 reproducible sources and checked packages"; };
    };
    aws_s3_bucket_versioning.artifacts = {
      bucket = "\${aws_s3_bucket.artifacts.id}";
      versioning_configuration.status = "Enabled";
    };
    aws_s3_bucket_server_side_encryption_configuration.artifacts = {
      bucket = "\${aws_s3_bucket.artifacts.id}";
      rule.apply_server_side_encryption_by_default.sse_algorithm = "AES256";
    };
    aws_s3_bucket_public_access_block.artifacts = {
      bucket = "\${aws_s3_bucket.artifacts.id}";
      block_public_acls = true;
      block_public_policy = true;
      ignore_public_acls = true;
      restrict_public_buckets = true;
    };
    aws_s3_bucket_policy.tls = {
      bucket = "\${aws_s3_bucket.artifacts.id}";
      policy = builtins.toJSON {
        Version = "2012-10-17";
        Statement = [{
          Sid = "RequireTLS"; Effect = "Deny"; Principal = "*"; Action = "s3:*";
          Resource = [ "\${aws_s3_bucket.artifacts.arn}" "\${aws_s3_bucket.artifacts.arn}/*" ];
          Condition.Bool."aws:SecureTransport" = "false";
        }];
      };
    };
  };
  output.bucket_name.value = "\${aws_s3_bucket.artifacts.id}";
}
