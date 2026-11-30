# Original real DIRK14 M4 (2,2): active fixed-knot extra block with distinct clean/head span entrances

**Scope.** In the original real ordinary order-14 width-19
full-\(E_{11}\) \(M_4\) residual \((k,z)=(2,2)\),
take the active forward extra-core clock \(\tau\) with
\(G(\tau)=0\) and assume \(P(\tau)\ne0\).
Define its two natural local evaluation functionals
\(t_C,t_H\) by (1) below.
If their first earliest independent-evaluation prefix
entrances are **different**, the subcase is impossible.
In particular this includes \(\tau=0,\ P(0)\ne0\), because
the clean entrance is the literal first raw origin.
No condition is imposed on common or distinct locations
of the two discarded reverse axes. The coincident-entrance
case at a proper \(\tau\), and \(P(\tau)=0\), are not proved here.

## 1. Exact two functionals at the same numeric abscissa

By the [two-core residual](../dirk14-m4-rank-three-two-core-low-head-residual/README.md)
there are six distinct off-\(\tau\) heads, and a seventh
with actual \((qw)_\tau\ne0\). The localized terminal paired
against \(q\) gives \(S(\tau)(qw)_\tau=0\) because
\(G(\tau)=0\); hence \(S(\tau)=0\). The nonzero affine
remainder must vanish at \(\tau\) and we have
\[
                 G+SP=\omega K,\qquad\omega\ne0,
\]
with \(K\) the monic hull of all seven head clocks.
At every other fixed \(G\)-root, \(P\) is nonzero:
a common root would be an off-\(\tau\) zero-amplitude
head. At \(\tau\) this is the stated guard.

The actual \(D_\infty=\operatorname{Ann}U_r\) local trace
at this block is \(\operatorname{span}({\bf1},w,(U_f)_\tau)\).
Its sum is direct: the active \(w\) is nonzero and orthogonal
to local \(U_f\); the ordinary local pool is positive on
the unit and kills both \(w\) and local \(U_f\).
Define
\[
\begin{array}{c|ccc}
 &{\bf1}&w&(U_f)_\tau\\\hline
        t_C&1&0&0\\
        t_H&1&P(\tau)&0
\end{array}                                                        \tag{1}
\]
on this true trace. They are independent and their common
kernel is the pure local core. The raw ordinary read is
the positive Lobatto mass times \(t_C\).
The actual local \(q\)-read is \(W_C t_C+W_H t_H\), with
\[
             W_H=(qw)_\tau/P(\tau),\qquad
             W_C=(q_\tau({\bf1}))-W_H .
\]
Both are nonzero. Indeed the exact \(qR\) row of the actual
grade-four contrast \(R=P(c)-v-\text{mask correction}\)
has nonzero barycentric values on all seven \(G\)-roots
(its paid moments through five); at \(\tau\) its pool
is \(P(\tau)q_\tau({\bf1})-(qw)_\tau=P(\tau)W_C\).
This handles repeated raw amplitudes without asserting a
literal class space in the block.

Greedily retain earliest chronological independent raw
evaluation functionals of \(D_\infty\) as in the
[nonhead fixed-knot calibration](../dirk14-m4-two-two-no-head-complete/README.md).
In the \(\tau\) block, let \(i_C,i_H\) be the first index
where each respective functional lies in the local prefix
span. If \(i_C\ne i_H\), replace those two coordinates by
\(t_C,t_H\): each has nonzero coefficient on its own latest
evaluation (by minimality), and its other coefficients
are earlier. The two replacements are jointly an
invertible lower triangular change, so do not alter
any earlier prefix span. Reconstruction is causal and
clock-local. At \(\tau=0\), the known first raw origin
annihilates all \(F_6\) and evaluates the unit to one,
so the first evaluation is already \(t_C\); \(t_H\) is
independent and enters strictly later.
No assertion is made when \(i_C=i_H\) at a proper knot.

The effective coordinate \(t_C\) is ordinary-positive
and signed-live, a scalar clean. The separate \(t_H\)
is signed-only, with \(w\)-read \(P(\tau)\ne0\). All other
retained \(\tau\) coordinates are silent for both \(q,b\).
None is the literal terminal, since a root of \(G\)
cannot equal 1. For any other possible head with
numeric inverse zero the literal terminal is still a
separate axis. The signed scalar ratios are precisely
\[
          W_{\mathrm{clean},r}
             =-\frac{\eta\omega}{P(r)G'(r)}
                         \quad(r\in G^{-1}(0)).
\]
To verify this even at \(\tau\), the aggregate Cauchy
transform again equals \(-\eta S/(GK)=\eta/(PK)
-\eta\omega/(PG)\): its numerator degree at most three
comes from the true nine moments, and values on the seven
heads are as in the
[active root-at-remainder proof](../dirk14-m4-two-two-active-remainder-root-exclusion/README.md).
Where head and clean share a clock, first subtract the
head contribution \(\eta/[P(r)K'(r)]\). At \(\tau\) this
is exactly \(W_H\) from (1), not an assumed raw physical
weight. This yields its separate clean read \(W_C\).

## 2. The paid seven-head bank survives the calibration

The lower triangular bank \(\bar A=RAE\) and its reflected
transpose preserve every tested actual linear one- and
two-step through the genuine \(E_8,E_9\), as explained in
the [nonhead calibration proof](../dirk14-m4-two-two-no-head-complete/README.md).
In particular no arbitrary nonlinear state product or
\(E_{10}=D_\infty\) claim is needed.

For the genuine grade-six clean inputs of model \(P f\)
(\(\deg f\le2\)), use \(f(c)(P(c)-w)\), true grade six
from \(w\mathcal P_2\subset F_6\).
At \(\tau\), its \(t_C\)-value is \(P(\tau)f(\tau)\) and
its \(t_H\)-value is zero. Clear the remaining silent
coordinates by a true local \(U_f\) vector, which is
possible because their common kernel is exactly that
core. Off \(\tau\) clear the genuine separate mask.
This produces the actual \(xP,x^2P\) clean input bank
used in the seven-head proof; corrections commute with
same-clock scalar multiplication. At \(\tau=0\) the
anchored models automatically keep the literal origin zero.

For any selected-head shadow, \(\Omega=K/(x-\xi)\) has
degree six. Use the
[seven-head shadow](../dirk14-m4-two-two-offgrid-no-head-exclusion/README.md),
\(F=\Omega-PB\) anchored at \(0,a\) with the paid leading
coefficient of \(B\). At \(\tau\), the actual grade-six
\(F(c)+wB(c)\) has clean \(t_C\)-value \(F(\tau)\) and
head \(t_H\)-value \(\Omega(\tau)\). Clear only the
silent coordinates by \(U_f\), preserving both true
reads. Thus the selected shadow retains **one** signed
head support, also if that head is at the same numerical
clock as a scalar clean. Its anchored model, comparison
with (1), and all guarded proper ratios are unchanged.
In particular if \(\xi=a=\tau\) numerically, the
earlier clean has input zero while the separate head
has input \(\Omega(\xi)\ne0\). The proof never divides
by \(\xi-a\); the other proper clean gaps are nonzero
by the paid terminal comparison.

The genuine \(F_8,F_9\) clean sample line arguments
use \(t_C\) on \(\tau\) and the literal classes elsewhere,
and are unchanged. The \(xP,x^2P\) bank pays the
second-clean diagonal zero. At the latest head, the
calibrated commutator's degree-four head polynomial
has six other earlier head zeros. Its value at the
selected signed-only coordinate is zero because
\(t_H\) kills the pure core. Thus the selected
calibrated diagonal is zero. Any intervening **silent**
local part of \(A\Phi\) lifts to pure \(U_f\) (erase
both \(t_C,t_H\) coordinates). The earlier clean
\(a\) and all earlier heads already have zero first
advance wherever that correction is needed. This lift
therefore has a true \(F_7\) advance whose head polynomial
vanishes on seven earlier head coordinates, with no
clean scalar contribution. This is the same paid
two-step argument as the reference, with seven heads
including the compensated \(\tau\) head. All uses of a
diagonal at either calibrated coordinate refer to the
actual lower triangular **linear bank**, and not to an
unearned raw matrix diagonal.

## 3. The fixed exits and the scope of the result

The paid true \(M_4,M_5,M_6,M_7^0\) degrees \(0,1,2,3\)
and affine two-axis advance correction are unchanged.
Thus the fixed late cuts, first-clean gap binary quintic,
and final zero-diagonal ordered-pair determinant in the
seven-head reference require no new arithmetic:
they see exactly six ordinary clean coordinates and
seven signed-only heads with the same read formulas.
Whenever a numerical terminal repeat is present it is
a distinct signed-only head, and the last two global
reads are at the first head with **nonzero** inverse
clock; all earlier zero-clock inputs in those tests
are zero. The nonzero first-clean branch again uses
only \(q,cq\) at grade eight and derives an anchored
degree-at-most-four ratio using the actual affine
reflected cap. The proof never spends the unearned
grade-nine \(cq\) pair of a one-reverse-axis cell.

This excludes the specified distinct-entrance
subcase, including the active numeric origin with
nonzero \(P(0)\). It leaves proper fixed \(\tau\)
with simultaneous entrances and any active fixed
\(\tau\) with \(P(\tau)=0\) outside this result.

## Reproduce

~~~sh
python3 -B verify_inputs.py
bash replay.sh
lean -j1 GridTrace.lean
sha256sum -c SHA256SUMS
~~~

The replay checks unchanged fixed arithmetic from the
seven-head source. The module checks the local signed
decomposition and exact trace arithmetic. The actual
coordinate causality and rooted grade payments are
mathematical.
