# Exact three-center literal clock coefficient blocks

This is the consolidated light native arithmetic proof for the already
published nineteen integer clock-tensor rows. The historical row sources
are referenced by exact hashes and replayed from the pinned Git commit;
the tensor tables are not copied into this packet.

Write u = 1 + sqrt(2). At center c/D the literal polynomial is assembled
from the reciprocal-diagonal slices by

    P(c,D; X,Y) = sum_{r=0}^{42} C(slice(u,c,D,r)) X^r.

Its slice uses the original triangular integer table, with each entry
at indices (k,i,42-r) scaled by D^(18-k-i), and the nested affine Horner
arguments Du+c+Y and u(c+Y). In particular the scale D^18 is retained
at the half-center; no division by D is used.

The certified statements are the exact outer coefficient read for r<=42,
zero outside that cap, and the following three complete coefficient blocks:

* c=0,D=1,m=12
* c=1,D=1,m=3
* c=1,D=2,m=3

For each of these, every coefficient of X^i Y^j with i+j<m is zero
in Z[sqrt(2)], and all m+1 coefficients on i+j=m equal the named
boundary entries, given in ascending Y index. This totals 90 exact
lower mixed zeros and 21 exact boundary coefficients. The proof uses
two signed-radix congruences and a strict L1 envelope for each slice.
No dense bivariate expansion is used by the Lean numerical checks.

The previously checked widest pilot, all remaining 20 slices, and the
aggregate collector are included. The boundary generator invokes the
exact published mixed-block verifier at immutable source bytes and
converts its 1,U basis to 1,sqrt(2). It independently checks the scalar
congruences and envelope; the native soundness theorem is provided by
the audited generic quadratic affine parent. Native audits cover
five pilot declarations and eight aggregate endpoints, with only the
standard Lean axioms.

**Scope:** This establishes the coefficients of the literal tensor
polynomial. The fit to the original RK tableau, the subsequent
valuation and guarded I3 calculations, and any stage exclusion remain
separate. No physical or valuation conclusion is claimed.

## Reproduction

First verify the separately audited generic quadratic affine packet;
reuse its exact artifact order and a verified overlay containing
IntegerPolyRootReplay, IntegerPolyPacking, IntegerPackedPrefix,
IntegerQuadraticAffineWord and IntegerQuadraticAffineEnvelope.
Their 25 artifact hashes are selected from the pinned generic parent's
REBUILT-ARTIFACTS, not duplicated here.

    python replay.py --repo REPO --lean LEAN --library-root PACKAGES \
      --generic-artifact-order GENERIC_PACKET/REBUILT-ARTIFACTS \
      --ancestor GENERIC_OVERLAY --verify-only

The verify-only gate checks all source hashes, the 19 pinned public row
blobs at historical commit 2485ab5e (not HEAD), the exact old verifier
receipt, regeneration of all eight numerical block modules, and the
25 generic artifact bytes. Remove --verify-only and supply
--output FRESH_DIRECTORY for a serial replay of the 19 public rows
followed by the 13 proof/audit modules, using Lean 4.36.0 and the
reviewed 30-second/3-GiB per-source gate.

The new 160 artifact hashes and both exact audit logs are recorded;
the complete 185-object aggregate is also checked. The original
worker builds took 114.547 seconds across the 32 new/replayed modules,
with largest accepted peak RSS 1,285,804 KiB.
