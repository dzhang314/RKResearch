# A real width-nineteen ERK12 minimal-sixth tableau must have an invariant forward core

**Result.** For any real strict width-nineteen tableau of ordinary
rooted order twelve with actual pure ranks \(f_5=5,f_6=6\), the
maximal clock-invariant subspace \(U\subset F_5\) is nonzero.
This excludes the entire zero-core (\(r=5\)) branch, including
arbitrary zero output weights and repeated numerical clocks,
without any assumption on the backward adjoint, its cyclicity,
or output-weight signs. The positive-core branches remain;
the unrestricted real interval stays **19–21**.

Use true grade (rooted size minus one), \(C\) the diagonal
of actual clocks, \(P_j\) the scalar polynomial rooms and
\(JQ(X)=\int_0^X Q\). The independent
[minimal-sixth ingress](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md#1-broad-ingress-noninvariance-and-the-true-forward-marker)
gives true flags \(F_5=U+wP_{r-1},F_6=U+wP_r\) with
\(r=5-\dim U\), from its genuine invariant-intermediate
debit. In particular \(F_6\) is not invariant.
If \(U=0\), there are at least seven distinct numerical
head labels (those with some \(w_i\ne0\)); with at most
six, interpolation in \(wP_5=F_6\) would make it
invariant. Every single-clock genuine grade-six pure is
then zero: in \(wP_5\), its scalar head coefficient would
have to vanish on at least six other actual head labels.
No lower width or nonzero-weight condition was used for
this local pure deduction.

## 1. A genuinely fitted quadratic except possibly at one clock

The actual quadratic defect \(d=Ac-c^2/2\) is nonzero:
if \(c_2=0\), physical row 2 duplicates the actual origin
literally, and deleting it and redirecting its future uses
and weight would violate the earlier real width-eighteen
exclusion. Otherwise \(d_2=-c_2^2/2\ne0\).
The true \(d,Cd,C^2d,C^3d\in F_5=wP_4\)
give \(d=wR(c)\), \(\deg R\le1\), by three
consecutive degree comparisons on the seven head labels:
the compared degrees are at most five. Set \(\theta\) to
the possible root of the nonconstant affine \(R\).
Except at that clock, \(d\) is nonzero on the entire head.

There is a nonzero \(G\in P_2\) with \(d_i=G(c_i)\)
at every nonzero \(d_i\).
If \(f_4=3\), then \(F_4=dP_2\)
by the three independent genuine marks of \(d\).
The representation of \(d^2\in F_4\) then gives \(G\).
If \(f_4=4\), the true \(CF_4\subset F_5\) degree
comparison gives \(F_4=wP_3\), by dimension.
Thus \(d^2=wS_3(c)\) and \(d^3=wT_5(c)\) with
\(\deg S_3\le3,\deg T_5\le5\).
On all head labels one has \(R T_5=S_3^2\), an
identity of degree at most six on seven distinct
labels. If \(R\) is nonconstant, it divides \(S_3\);
if constant, the same degree identity puts \(S_3\)
in \(P_2\). In either case \(G=S_3/R\) fits the
nonzero \(d\) reads as stated. These are the only
possible values \(f_4=3,4\), by the three marks
of \(d\) and genuine strict growth into rank five.

In the rank-four case the possible exception is actually
absent. Indeed \(w\) is a **true grade-four pure**, so
\(w\odot(d-G(c))\) is a **true grade-six pure**.
It is supported only at the single possible exceptional
clock \(\theta\) (where its values are \(-G(\theta)w_i\)).
Our actual single-clock grade-six deduction at the start
forces the whole vector zero. Thus \(d=G(c)\) at every
head site, even if all weights at the exceptional
clock vanish or there are several numerical peers.
This replaces the individual-liveness/square step
in the prior
[eighteen-stage no-core proof](../erk12-eighteen-no-core/README.md#the-sole-possible-exceptional-clock).
It does not use any backward annihilator.

## 2. Actual causal entrances and the ordered-field scalar test

Put \(g=G(c)-d\), with true grade two and model \(G\).
There is a first actual nonzero-clock row with
\(w=0\) and \(G(c_i)\ne0\). Otherwise \(g\) would
be supported at clocks \(0,\theta\) alone (take
\(\theta=0\) if no exception), since every other
head read matches. Pair \(g\) with the actual
bush model \(X(X-\theta)^2G\), of degree at most
five. Its numerical output would be zero, whereas
its genuine ordinary read is
\(\int_0^1 X(X-\theta)^2G(X)^2\,dX>0\).
This uses only the ordinary order through a total
grade at most seven and permits zero point-masses.
Write \(x\ne0\) for the clock of that first dormant
mismatch. All true grade-six pure reads vanish there.

If no exceptional nonzero mismatch precedes it,
the three true inputs \(C^k g\), \(k=1,2,3\),
vanish on all strict predecessors. Their genuine
advances are grade at most six and are exact at
this receiver, giving \(J[X^kG](x)=0\) for all
three marks. Combining them gives
\(\int_0^x XG(X)^2\,dX=0\), contradictory
to rescaling \(X=xt\), even for \(x<0\).

The sole other case is \(f_4=3\) with a preceding
exceptional nonzero mismatch \(\theta\ne0\).
At its earliest relevant physical occurrence,
\(Cg\) vanishes on all strict predecessors and its
advance is honest through grade four because
\(F_4=dP_2\) and \(d=0\) there. Thus
\(J[XG](\theta)=0\).
At the actual dormant mismatch \(x\) use instead
\(C^k(C-\theta I)g\), \(k=1,2\), genuinely
through grade five. They clear **every** earlier
\(\theta\) peer as well as all previously measured
coincident zero clocks, and their genuine grade-six
advances give \(J[X^k(X-\theta)G](x)=0\).
Rescale \(X=xt\) and put \(a=\theta/x\ne0\).
On coefficients of \(G(xt)\), these three rows have
entries indexed by \(j=0,1,2\):
\[
 \frac{a^{j+2}}{j+2},\qquad
 \frac{1}{j+3}-\frac a{j+2},\qquad
 \frac{1}{j+4}-\frac a{j+3}.
\]
Their determinant is
\(a^2 Q(a)/43200\), with
\(Q=150a^4-420a^3+435a^2-200a+36\).
For \(Z=10a-7\),
\(1800Q=27(Z^2-5)^2+2(9Z-13)^2+976>0\).
This is the exact
[positive two-end determinant](../erk12-eighteen-no-core/README.md#the-remaining-real-clock-pole-two-actual-causal-ends).
Its nonzero guard includes \(a=1\), allowing the
earlier exceptional and later dormant stage to have
the same numerical clock. No numerical ordering
is used for their physical order.
The coefficients are independently checked again
below. Thus \(G=0\) also here, a contradiction.

This proves \(U\ne0\) for every stated tableau.
No assumption on the number of active adjoint
labels, first residual, or a numerical annihilator
normal form enters. The positive integrals and
quartic decomposition are the real steps; the
width-floor and invariant-intermediate dependencies
are used in their already proved real scope.

Run \(\texttt{python3 replay.py}\) (SymPy) and compile
[ZeroCoreTwoEnds.lean](ZeroCoreTwoEnds.lean) for the
exact polynomial coefficients and actual grade budgets.
The full graded tableau transfer is written.
