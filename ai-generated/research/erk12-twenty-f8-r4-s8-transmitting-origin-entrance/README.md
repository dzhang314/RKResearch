# A strict 20-stage order-ten example with actual scalar-origin reception and transmission

This is a nonvacuity example for the
[no-fold F8/R4/S8 high-order analysis](../erk12-twenty-f8-r4-s8-transmitting-origin-veto).
Its scalar reverse origin genuinely receives cubic leakage and
transmits a nonzero coefficient. Its primal clock-one row is
separate from the actual eight-row forward endpoint.
It has **exact ordinary order ten**, not eleven or twelve.

Use the same original four-row RK3 old bank and the literal
rank-three dense-five eight-row forward head as in the
[positive R4/S9 entrance](../erk12-twenty-f8-r4-s9-two-mode-entrance),
with forward parameter \(\theta=3\). The old last clock is the
fourth positive scalar node \(\rho=y_4\); its original rough
clocks are \(a=y_1,b=y_2\). These old banks are physically
distinct from the scalar donors, before taking the four
signed-copy fusions.

## Exact real mesh and actual cubic first-pair solution

Take scalar reverse origin and the seven roots of
\(Q=J_7+\alpha J_6\), where the \(J_j\) are monic orthogonal for
\(Y\,dY\). The actual eight cardinal masses integrate through
degree thirteen by polynomial division (degree eleven is all
that the rooted argument needs). If \(\mu=\int YJ_6^2>0\)
then
\[
       \lambda_i y_iJ_6(y_i)Q'(y_i)=\mu .
\]
Indeed the left vector divided by \(Q'\) annihilates all
degree-at-most-five observations by exact quadrature, and the
leading-degree test \(J_6\) fixes the common factor.
Thus the original off-origin carrier ratio equals the
ratio of \(J_6(y_i)/(1-y_i)\); no such expression is
assigned to the physical origin.

Use the first actual scalar labels \(\ell=y_3,t=y_5\).
For \(b(Y)=Y(Y-\rho)\) and
\(g(Y)=Y(Y-\rho)(Y-\rho/2)\), write
\(r=R_t/R_\ell\) using the actual barycentric carrier.
The true second-row condition after using its scalar
tap to pay the equation on \(b\) is
\[
 (\ell-\rho/2)[I_t b-rI_\ell b]
                  -(I_t g-rI_\ell g)=0 .
\]
There is a unique real root in the rational bracket
`(-0.06269616040854433317104817051202,
  -0.06269616040854433317104817051200)`.
The replay uses exact independent node bisection at both
ends, opposite outward signs for the original gate, and
the true implicit derivative in \((-0.029,-0.027)\).
It guards the seven disjoint simple interior nodes
throughout the bracket using their original polynomial
and its derivative, verifies all actual weights exceed
\(1/100\), and checks the nonzero \(R\) ratios.
Thus the lower tableau has exact algebraic inputs, not
accepted optimizer tolerances.

## Actual origin activity, literal four folds, and verified order

Use scalar chronology \((y_3,y_5,0,y_1,y_2,y_4,y_6,y_7)\).
On each nonzero site prescribe
\(\delta(v)(y_i)=-I_\ell v\,R_i/R_\ell\) for each true cubic
\(v\in V_3\). At the first this is automatic; its exact first-pair
root pays the genuinely two input conditions with one tap
at the second. For later nonorigin sites use the two earlier
evaluations at \(\ell,t\), which are independent on \(V_3\).
At the actual third raw receiver, the origin, prescribe the
nonzero proportional defect \(\delta(v)(0)=-I_\ell v\) using
those same genuine evaluations and no nominal origin mass
substitute. It is a real receiving row:
\(\delta(g)(0)\ne0\). The next actual scalar row additionally
uses \(\Gamma_{i,0}=1/10\). This does not change the original
cubic defect on any input \(v\) (every \(v(0)=0\)), but
does transmit the nonzero true prior scalar value error
\(\delta(g)(0)\) at the next primitive.

Keep only the prescribed four negative old/scalar fusions
from equality of actual normalized outgoing columns.
There is no other literal merge. In particular the retained
scalar origin's primal clock-one row has a genuine nonzero
coefficient on the first later reverse scalar receiver
(approximately \(0.5907777\) in the weighted transpose);
that coefficient is identically zero at the original
forward endpoint row. The exact replay checks strictness
after folding and separates every other equal-clock pair
by at least one genuine original row coefficient.
The count is **24 to 20**, not a nominal row count.

At ordinary orders through ten the genuine forward size-six
sources have reverse paths of length at most three.
Shorter words are truthful. The interior cubic carrier is
annihilated by actual \(B_7\), while its separate origin
component is invisible on those sources because their
actual forward value at primal one is zero.
Thus the original one-large-child expansion gives exact
equality through ten, with only degree-eleven Fubini.
The original size-eleven tree with a size-six bush and
four other leaves has residual \(b^{\mathsf T}
[c^4\odot(Ac^5)]-1/66\) between
\(4.9567661\cdot10^{-7}\) and \(4.9567663\cdot10^{-7}\).
The example is **not order eleven** and changes no
unrestricted bound.

## Replay

    sha256sum -c MANIFEST.sha256
    python3 -B active.py

Only standard-library exact fractions and outward dyadic arithmetic
are used. In scratch set `RK_RESEARCH_DIR` to the repository's
`ai-generated/research` for the pinned rational forward input.
