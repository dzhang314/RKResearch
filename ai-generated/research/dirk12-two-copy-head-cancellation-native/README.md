# Scalar algebra certificate for the nonsymmetric two-copy reduction

The module \(\mathtt{RKCert.ReviewedNative.DIRK12TwoCopyHeadCancellation}\)
checks the division-free Hankel product and cross identities and
head top cancellation over an arbitrary commutative ring. With
the stated field denominator guards it checks the normalized
compensated slope, the two solved moments for the monic quadratic,
and the sum-of-reciprocals conversion. The independent typed
import reproduces the normalized slope and ring top cancellation.

These are native scalar lemmas only. The identification with
the actual cut, weighted adjoint and entire two-copy tableau
is in the
[nonsymmetric reduction](../dirk12-two-copy-nonsymmetric-heads/README.md).
They do not prove a new bound. Lean/Mathlib
**4.36.0** was tested; this Mathlib companion is distinct
from the four-release core residue receipt.
