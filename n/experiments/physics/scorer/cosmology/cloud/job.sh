#!/usr/bin/env bash
# Invoked by the unchanged N1 bounded worker through the root Nix flake.
set -euo pipefail
export OMP_NUM_THREADS="${N1_JOBS:-4}"
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
artifacts=${COSMOLOGY_ARTIFACTS:-/var/lib/n/artifacts}
packages=/var/lib/n/cosmology-packages
mkdir -p "$artifacts" "$packages"
cosmology-python n/experiments/physics/scorer/cosmology/run.py \
  --mode evaluate --install --packages "$packages" --output "$artifacts/cosmology" --compute-hourly-usd "$COSMOLOGY_HOURLY_USD"
# This is a bounded sampling smoke test. It is not a convergence or posterior claim.
cosmology-python n/experiments/physics/scorer/cosmology/run.py \
  --mode mcmc --max-samples 100 --packages "$packages" \
  --output "$artifacts/cosmology-pilot" --compute-hourly-usd "$COSMOLOGY_HOURLY_USD"
