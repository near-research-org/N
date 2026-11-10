import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from accurate import analyse
for L2 in [2.6, 3.0]:
    for K, ns, nts in [(64, 800, (240, 1/48)), (64, 1600, (480, 1/96)), (80, 1600, (480, 1/96)), (96, 2000, (600, 1/120))]:
        l0, l1, sec, full = analyse(L2, K, ns=ns, nts=nts)
        print(f"L^2 {L2}: K={K:3d} ns={ns:5d}: M lowest {l0:+.10f}  gap (i) {l1:+.8e}  (ii) {sec + 1:+.6e}  full min {full:+.6e}", flush=True)
