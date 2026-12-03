# Original real DIRK14 width 19: complete exclusion of the M6 (1,2) rank cell

**Exact theorem.** No original real ordinary lower triangular
19-stage order-14 Runge–Kutta tableau with full \(E_{11}\),
genuine double gain \(E_7\to E_8\) (the \(M_6\) placement),
and actual invariant-core dimensions \((k,z)=(1,2)\)
exists. Neither numerical pool nor physical locality
nor a particular fifth rank is assumed. This excludes
one complete original rank cell, not all width-19
tableaux.

The [three-carrier necessity](../dirk14-m6-one-two-original-three-carrier-necessity/README.md)
works from this original input. It incorporates the
live-pool/locality reduction, the complete saturated
exclusion, and the unsaturated invariant fourth exclusion.
If the original tableau existed it would therefore have
\(f_5=3\) with an escaping fourth and exactly three
physical carriers of its actual local \(d=D_3\).
This step also excludes the two-carrier unsaturated
escaping case by its genuine reverse interface, not
by an assumed forward invariant fourth.

Use the [actual retained data](../dirk14-m6-one-two-original-three-carrier-retained-data/README.md)
on that last geometry: the actual cubic pivot is raw
18, the three carriers share \(\theta\ne1\), the
escaping head \(X=w+u_X\) is constant \(W\) on those
three, and both surviving ordinary coefficients are
nonzero. The genuine affine-or-constant multiplier
\(R\ne0\) and \(W\) now give exactly the following
cases on the original tableau.

| Actual condition | Complete contradiction |
| --- | --- |
| \(R(\theta)\ne0,\ W\ne0\) | [Off-pole charged group](../dirk14-m6-one-two-original-three-carrier-off-pole-charged-exclusion/README.md), with both equal-ratio raw taps kept. |
| \(R(\theta)\ne0,\ W=0\) | [Off-pole weak clean](../dirk14-m6-one-two-original-three-carrier-off-pole-clean-exclusion/README.md), using the anchored integral and actual \(S(\zeta)\) tap, not an assumed positive diagonal. |
| \(R(\theta)=0\) | [Common affine pole](../dirk14-m6-one-two-original-three-carrier-common-pole-exclusion/README.md), treating its first active class as pure, ordinary high-silent, or ordinary high-live. It does not assume equality of the two measured high ratios. |

Neither matrix nor stage was replaced by a coarse
class in these contradictions. In particular the
intermediate ordinary-profile calculation in the
off-pole case and the active-row split at the common
pole are tools for the actual reverse comparisons.

All possibilities for the original \(M_6,(1,2)\) rank
cell are exhausted. Other original rank cells remain
logically independent; the real DIRK14 overall interval
is not changed by this result alone.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Both modes pin the actual original reduction and
all three residual leaves, and replay the canonical
retained and residual receipts. The written case
split is mathematical; no Lean is used.
