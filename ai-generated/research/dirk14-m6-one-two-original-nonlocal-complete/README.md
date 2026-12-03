# Original real DIRK14 M6 (1,2): the actual cubic adjoint must be local and both numerical pools must be live

**Exact result.** Assume an original real ordinary lower
triangular order-14 Runge–Kutta tableau of width 19,
full \(E_{11}\), genuine double gain \(E_7\to E_8\)
(the \(M_6\) placement), and actual invariant-core
dimensions \((k,z)=(1,2)\). Its actual cubic adjoint
\(d=D_3\) must belong to \(U_r\), and the actual
numerical pools of \(q\) and \(bw\) must each be
nonzero somewhere. Here pooling sums the raw entries
sharing a numerical clock. It does not identify
their true physical rows. The residual local-\(d\)
live-pool branch remains at either fifth rank,
except for its separately stated guarded exits.
No unrestricted width exclusion is asserted.

## Original scope and exhaustive nonlocal split

The [original M6 dispatcher](../dirk14-m6-original-zero-numerical-pools-complete/README.md)
rules out all zero numerical \(q\) pools, and the
[original one-two zero ordinary-head theorem](../dirk14-m6-one-two-zero-bw-complete/README.md)
rules out all zero numerical \(bw\) pools. These
two exclusions do not require \(d\) nonlocal.

For the remaining live-pool tableaux suppose
\(d\notin U_r\). The original cap
\(F_5\subset U_f+wP_1\) gives \(f_5\le4\).
The causal detector proof in the
[actual fourth/fifth rank split](../dirk14-m6-one-two-zero-bw-escaping-fourth-complete/README.md#the-original-grade-split)
proves \(f_4\ge2,\ f_5\ge3\) independently of the
ordinary-head pool condition of that document:
it uses true \(F_j=F_{j+1}\) only by contradiction,
the resulting \(A,C\)-invariance, and two distinct
detected nonzero clocks with nonzero ordinary pools
from the genuine scalar moments. No zero-pool branch
conclusion from that document is transferred here.
Thus the possibilities are exactly:

| Original actual rank | Contradiction on the unchanged tableau |
| --- | --- |
| \(f_5=4\) | [Saturated nonlocal live-head exclusion](../dirk14-m6-one-two-live-bw-saturated-nonlocal-complete/README.md), with no fourth-head premise. |
| \(f_5=3,\ F_4\not\subset U_f\) | [Complete escaping nonlocal fifth-rank-three join](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-complete/README.md), using the genuine grade-four head, two cuts and all exterior placements. |
| \(f_5=3,\ F_4\subset U_f\) | Since \(f_4\ge2=\dim U_f\), this is exactly \(F_4=U_f\). The [invariant fourth nonlocal exclusion](../dirk14-m6-one-two-live-bw-nonlocal-invariant-fourth-exclusion/README.md) uses the live-pool local Gram form and the literal first core debuts. |

This exhausts nonlocal actual \(d\). Both possible
fifth ranks with **local actual \(d\)** and live
numerical \(q,bw\) pools are logically separate;
this note does not identify \(d\) with a projected
head, transfer a local assumption from another
\(M_6\) cell, or change the real DIRK14 interval
**19–21**.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The two equivalent modes here pin and verify the
six direct sources. Each contains its own exact
standard/direct (and where present recursive) replay
commands. This dispatch adds no arithmetic claim
or Lean source.
