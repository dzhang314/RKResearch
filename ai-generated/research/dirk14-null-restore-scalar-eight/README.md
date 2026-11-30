# A certified nonpolar eighth reverse row in the real null-restore fold

This advances the [exact scalar and seven-row attachment](../dirk14-null-restore-scalar-seven/README.md)
of the [earlier-correction eight-old fold](../dirk14-eight-old-null-restore/README.md).
It keeps old scale \(1/3\), the two old reflected sites
\(1,2/3\), the final reverse slot at \(1/3\), and the same
algebraic normalized seven-row prefix. It varies the late scale
\(\eta\) from the scalar-only example's fixed \(61/100\).
It pays one **actual eighth physical row**, all 72 low
comparisons, and exact scalar quadrature through degree
thirteen. It does not assert a completed real DIRK14 tableau.

## Replace the extra scalar moment by an equivalent sixth moment

Keep the notation \(W=XB_3\), \(E\) the five-contact hull,
and \(L\) the monic quartic filler. The five cofactor matches
from the seven-row calculation give the indicated moment
identity for \(j\le4\). The extra scalar equation
\(\int W E L=0\) is equivalent to imposing the **same**
moment identity for \(j=5\): subtract the lower terms
of the monic \(E\); their point contributions are
\(-X_i^5\) because \(E(X_i)=0\). This gives a single six-row
linear solve throughout the scale motion. The replay
eliminates the four lower coefficients of \(L\) by the
constant signed moment minor, then solves the two remaining
unknowns \(\alpha,\beta\) by a guarded two-by-two determinant.
Thus the exact solution coefficients are continuous in
\(\eta\) wherever those fixed pivots remain live.

## A continuous, simple filler branch with opposite exact signs

At each endpoint choose the smallest real filler root.
The recorded calculation uses 62 rational bisections of the
scale interval \((.6275,.628)\) by strict outward evaluations
of the actual cleared determinant described in the seven-row
packet. Its final parameter enclosure is
\[
                    .627702745066007074470\ \pm 4.76\cdot10^{-22}.
\]
In this final interval, independently check four fixed disjoint
filler brackets with **uniform** strict endpoint signs and
nonzero \(L'\) enclosures, not separate numerical root choices.
The first bracket encloses
\(.0647408697671\pm5.29\cdot10^{-14}\).
The quartic has one root in each bracket for every scale
in the interval. Each selected root is continuous: compactness
of the corresponding fixed bracket and uniqueness identify the
limit for any converging parameter sequence. The endpoint sign
tests use this same first bracket's branch.

For that first filler \(t_{\rm phys}\) use its actual scalar
cofactor integral
\[
 m=\int_0^1 W(X)E(X)\,
           \frac{L(X)-L(t_{\rm phys})}{X-t_{\rm phys}}\,dX .
\]
The divided difference is evaluated as a polynomial, so there
is no evaluation division by a close clock. Since the actual
root has \(L(t_{\rm phys})=0\), \(m\) is exactly its cardinal
cofactor. The true normalized height is
\(h=t_{\rm phys}U(t_{\rm phys})/m\).
All thirteen scalar cofactor masses, their cardinal denominators,
and the affine proper numerator are uniformly live in the
whole box. The three fillers not selected at eighth have nonzero
size-six restore values as well. They may be considered for
the later restore column, subject to the not-yet-paid high reads.

The true cleared eighth equation \(V_0E_1-V_1E_0=0\)
is integrated with normalized clock \(t=t_{\rm phys}/\eta\)
and this actual \(h\). It is continuous on the guarded branch,
and the two actual endpoint evaluations have strict opposite
sign. The intermediate value theorem therefore supplies a
real common solution of the scalar attachment and the true
causal condition. No equality is inferred from an interval
containing zero.

## Literal row solve and remaining scope

On the *whole* parameter and root box, the actual first
self surplus \(E_0=h-p_0(t)\) is nonzero. At the real zero
of the cleared equation take the actual self \(d=V_0/E_0\).
Then \(dE_0=V_0\) and \(dE_1=V_1\).
Subtract this self from the six scalar targets and the
single \(g\)-target; the same independent seven old
input columns used at the previous row pay those seven
earlier taps uniquely. This is a causal eighth row.
The two remaining true marked outputs follow from the
two surplus equalities. An independent interval pass
encloses all nine eighth read differences using these actual
taps, in addition to the exact implication above.
At the same branch the normalized scalar order-fifteen
witness is strictly positive near \(1.880426\times10^{-7}\).

Four reverse positions remain, including last \(X=1/3\)
(the null first forward restore). The true next low
rows, the full grade-seven high transpose targets, and
their restored literal assembly are **not** paid here.

    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS

The optional first argument selects the research directory holding
the width-18 source. This replay also loads the independent
scalar/seven-row source; its fixed-scale failure is not used
to infer anything at the moving eighth branch.
