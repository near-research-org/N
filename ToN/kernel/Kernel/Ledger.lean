import Kernel.Ledger.Accounting
import Kernel.Ledger.Chebyshev
import Kernel.Ledger.Congruence
import Kernel.Ledger.Hurwitz
import Kernel.Ledger.PadicNorm
import Kernel.Ledger.Ratios
import Kernel.Ledger.Scale
import Kernel.Ledger.Ultrametric

/-!
# The ToN double-entry ledger

A transaction bounds the posting of a nonzero field element. Products add
postings, so a portfolio returning to one has a nonnegative total budget.
The prime accounts realize this balance on rational numbers. Quaternion norms
and finite Gram determinants supply the integral and geometric examples.
-/
