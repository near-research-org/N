#!/usr/bin/env bash
# Invoked by the unchanged N1 bounded worker through nix/cosmology.nix.
set -euo pipefail
export OMP_NUM_THREADS="${N1_JOBS:-4}"
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
artifacts=/var/lib/n/artifacts/cosmology
packages=/var/lib/n/cosmology-packages
mkdir -p "$artifacts" "$packages"
uv sync --project physics/scorer/cosmology --locked
uv run --project physics/scorer/cosmology --locked python physics/scorer/cosmology/run.py \
  --mode evaluate --install --packages "$packages" --output "$artifacts" --compute-hourly-usd 0.1785
# This is a bounded sampling smoke test. It is not a convergence or posterior claim.
uv run --project physics/scorer/cosmology --locked python physics/scorer/cosmology/run.py \
  --mode mcmc --max-samples 100 --packages "$packages" \
  --output /var/lib/n/artifacts/cosmology-pilot --compute-hourly-usd 0.1785
