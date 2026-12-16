# SIS hardness estimates of Figure 11 of "A Closer Look at Falcon" (ePrint 2024/1769).
#
# To reproduce, from the root of this repository:
#   git clone https://github.com/malb/lattice-estimator
#   git -C lattice-estimator checkout 67e4e7d7f658b572128c22698a0fb6226e1e8358
#   sage estimator/falcon_sis.sage lattice-estimator
#
# Expected output (checked with SageMath 10.7 and estimator commit 67e4e7d, 27 November 2026):
#   n = 512:  rop ≈ 2^121.2
#   n = 1024: rop ≈ 2^279.2
# Here length_bound is the signature norm bound β of the paper (Table 2); the "β" in the
# estimator's output is the BKZ block size. The paper assumes that (Q_H + 1)-R-ISIS and
# Q_s-R-SPISIS are as hard as this SIS problem; the Lean theorems take the two figures as
# hypotheses, rounded down to 120 and 278 bits.
import sys
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else "lattice-estimator")
from estimator import *

print(SIS.estimate.rough(SIS.Parameters(n=512, q=12289, length_bound=5833.93, norm=2, m=2*512)))
print(SIS.estimate.rough(SIS.Parameters(n=1024, q=12289, length_bound=8382.44, norm=2, m=2*1024)))
