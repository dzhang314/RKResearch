# Removing all but the cubic fit in the last sole-internal-ghost ERK12 chart

**Result.** In the real width-eighteen, ordinary order-twelve case
with a sole internal zero weight, the earlier exits leave
\(g=2,d=d_2e_2,f_6=7,f_4=4,f_3=2\).
This packet excludes its complete low-head chart \(N\le10\).
For \(N\ge11\), write the genuine ghost column \(v=Ae_2=wR(c)\),
and \(v^2=wS_4(c)\) in the six-dimensional pure base.
If \(R\) is affine then \(R^2\mid S_4\) is impossible.
If \(R\) is constant, the only remaining fit is the cubic
case \(w=P(c)\) on the head, with exactly twelve distinct
head singletons and five distinct living dormant rows.
Together with the
[rational-pole exit](../erk12-eighteen-sole-ghost-rational-poles/README.md)
the sole internal case therefore requires that same cubic
geometry and either constant \(R\), or a genuine noneffective
simple pole \(R\) with \(S_4=RP\).
This does not settle that cubic geometry or tableaux with
more than one zero weight.

## 1. Exact local third moment in the small chart

Use the
[small-head census](../erk12-eighteen-sole-ghost-small-head-census/README.md):
there are four regular opposite-weight pairs at four distinct
head clocks, with uniform nonzero head read in each, and one
exceptional actual triple at clock \(\rho\). At the triple
the first and second local head moments are zero, and its
three physical amplitudes are distinct and nonzero.
The counting and positive tests in that census used only actual
rank and the genuine primitive conditions; no tableau merge is
needed here.

Interpolate a degree-at-most-three polynomial \(P_3\) through the
four uniform regular head reads. The actual \(wP_3(c)\) is genuine
grade five, since \(F_5=\mathbb R e_2+wP_3(c)\) (the subscript
on the polynomial here only indicates its degree).
Also \(w^2\) is a genuine grade-eight pure, since \(w\in F_4\).
Hence the true
\[
                            r=w^2-wP_3(c)
\]
belongs to \(E_8\) and is zero off the exceptional clock, including
the literal ghost and the two endpoints. The exact backward row
\(h=Bw\) belongs to \(L_3=\operatorname{Ann}(E_8)\), as proved in
the [sole-ghost flags](../erk12-eighteen-sole-ghost-seven-live-defect/README.md).
Therefore its actual paid test on \(r\) is zero. By the physical
localization, this says \(M_3(\rho)=P_3(\rho)M_2(\rho)=0\).
It is **not** a grade-twelve ordinary product with an arbitrary
grade-four pure. It is the true low backward residual \(h\)
annihilating a genuine grade-eight input.
Three distinct nonzero amplitudes with zero first, second, and
third moments would have zero physical weights by the invertible
three-by-three Vandermonde. This closes the exceptional triple
and all low-head alternatives.

## 2. A low polynomial fit is universally impossible

Retain the genuine backward head relations above.
If \(w=P(c)\) on every living head for a nonzero
\(\deg P\le2\), then the sharp scalar proof in
[the live-defect packet](../erk12-eighteen-sole-ghost-seven-live-defect/README.md)
applies with the fitted head in place of the original \(d\).
For clarity, its two calibrating reverse tests need only the
living reverse \(B_L^{-1}A_{LL}^{\mathsf T}B_L\); there the
actual quadratic residual is \(w/2\).
All ordinary reversed scalar primitives of inputs through
degree four are exact at dormant outputs, from the original
scalar residuals through \(L_5\). Also the advances of
\(Y^k w\) for \(0\le k\le2\) have zero dormant error because
\(hY^k A\in L_{k+3}\). This is precisely the payment for
the two first reverse moments and one next masked moment,
without requiring \(BF_2=L_2\).
The first head scalar moments give the ordinary
\(P\)-weighted rule on dormant rows through degree nine.
The anchored endpoint models and their one extra sixth-grade
direction are exactly those used there. Thus the original
two-clock calibration, omitted-factor test and exact larger
degree-12 minors carry over. No assumption that the whole
living reverse tableau has order twelve is made.

## 3. The affine branch \(R^2\mid S_4\) is impossible

By the large column-square exit one has \(v^2=wS_4(c)\),
\(\deg S_4\le4\), and \(\operatorname{Ann}(E_6)=BwP_3\).
Assume \(R=X-\rho\) and \(S_4=R^2P\).
The head fits \(w=P\) off \(\rho\), with \(m=\deg P\le2\).
Thus \(P\ne0\), and by §2 there must be a genuine living
mismatching head read at \(\rho\).
The actual localized pure \(r=w^2-wP(c)\) is through
grade eight. Testing it both with \(b\) and with the
actual backward \(h=Bw\in\operatorname{Ann}(E_8)\)
gives
\[
             M_2(\rho)=P(\rho) M_1(\rho),\qquad
             M_3(\rho)=P(\rho) M_2(\rho)
\]
for the true local pooled weights of the powers of \(w\).
At most three living rows have this clock, because
the local \(E_6\) bank is spanned by \(1,w\) and the one
extra sixth-grade direction, and has full local rank.

On mismatching nonzero-head peers write
\(\nu_i=b_i w_i(w_i-P(\rho))\ne0\). These two equations
say \(\sum \nu_i=\sum w_i\nu_i=0\).
If there were two different mismatch amplitudes,
each amplitude group would need at least two physical
peers to cancel its own coefficient pool, impossible.
The mismatch support is therefore either one uniform
opposing pair of equal nonzero amplitudes (at most two
with a common amplitude by full local rank), or the whole
three-peer cohort with three distinct nonzero amplitudes.
In the first case any additional matched or dormant peer
may be left in place. In the latter case there is no
additional living peer at this clock.

For the head first moment write \(P_1/H'\) as usual,
using the \(N\)-head hull \(H\), with \(\deg P_1\le N-11\).
If \(P(\rho)\ne0\), then the formal scalar rule at the
head labels with weights \(P_1/(P H')\) is a virtual
residue rule on roots of \(P\) through degree \(m+9\).
The head hull avoids those roots, and the degree bound
for the exact residue argument of the rational-pole
packet is \(N+m-2-\deg P_1\ge m+9\).
At a uniform opposing mismatch pair, the formal weight
already includes any matched peers and differs from
the true ordinary pool by zero. For three distinct
mismatching nonzero amplitudes, their ordinary surplus
over the formal weight is nonzero. Precisely
\[
 M_0-M_1/P(\rho)=-\sum_i \nu_i/w_i\,/P(\rho)\ne0:
\]
the two vanishing moments make the \(\nu_i\) a nonzero
multiple of the three reciprocal derivatives of their
amplitude hull, and the reciprocal-weight sum equals
minus the inverse constant term of that hull.

At a pair, at least \(N+1\) physical living slots are
head, so there are at most five dormant rows including
the endpoints; at a triple, at least \(N+2\) living slots
are head, so at most four dormant rows (and the one possible
ordinary surplus at \(\rho\)). For \(m\le1\) the test
\(X(1-X)P(X)^2\) times squares of all additional nonendpoint
dormant or surplus labels has degree at most \(2m+8\le m+9\).
It vanishes on the entire true/virtual scalar rule and
is positive in integral. Thus \(m=2\). The same positive
test rules out at most two additional nonendpoint labels
(degree at most ten). As a result:
* at a uniform mismatch pair there are exactly five
  distinct dormant rows; the scalar hull within the
  endpoint factors is \(P\) times their three-interior hull;
* at a mismatching triple with \(P(\rho)\ne0\), there
  are exactly four distinct dormant rows; the scalar
  hull within the endpoint factors is \(P\) times their
  two-interior hull times \(X-\rho\).

Apply the full degree-seven support polynomial:
all actual nodes and all possible derivative residues
are killed by its factors (the full factor \(P\) is included).
Degree-eleven scalar tests imply its interior part is
proportional to \(D\), which is simple and has no endpoint
root. Thus it also excludes any collision with a \(P\)-root.
In both cases \(P\mid D\). In the triple case
\(\rho\) is already a fixed omitted \(D\)-root.

We record an extra endpoint argument valid at the uniform
mismatching pair, for either value of \(P(\rho)\).
Such a pair has identical clock, head and scalar \(E_6\)
reads in the six-dimensional base; by full local rank the
single extra \(F_6\) direction must distinguish it.
The literal endpoint vectors both read zero across this
pair, so each of their separated grade-six profiles has
zero coefficient of that extra direction. Their remaining
pure parts are in the base and vanish at terminal,
so both normalized endpoint models are \((X-1)D,XD\).
The genuine zero \((I-C)e_{18}+Ce_1\) on the head and the
comparison on \(N\ge11\) labels makes their head correction
combine to \(D=wq\) with \(\deg q\le3\).
On \(N-1\) regular labels \(D=P q\), hence polynomially.
At the actual nonzero mismatch at \(\rho\), comparing with
actual \(D=wq\) forces \(q(\rho)=0\).
If \(P(\rho)\ne0\), this is the desired fixed omitted
\(D\)-root; if \(P(\rho)=0\), it would give a repeated root
in the fixed squarefree \(D\), impossible.

When \(P(\rho)\ne0\), both remaining types thus have
\(P\mid D\) and \(\rho\) an omitted fixed \(D\)-root. At
every dormant nonendpoint the clock is a fixed root of
\(D\) by the scalar hull already proved. The genuine input
\(C(C-\rho I)(P(c)-w)\), clearing the ghost with \(e_2\),
is through grade four and vanishes at all head stages.
Its advance at the first nonzero dormant read is exact
because \(F_5\) vanishes there. The fixed omitted-factor
primitive for the degree-three divisor \((X-\rho)P\)
contradicts strictness.

There remains only the triple with \(P(\rho)=0\).
Remove \(\rho\) from the head hull, \(H=(X-\rho)H_0\).
The actual regular head scalar pools are represented by
the residues of \(P_1 f/(P(X)(X-\rho)H_0)\) at the roots of
\(H_0\). Thus they are equivalent to residues at the roots
of \(P(X)(X-\rho)\) through degree \(m+9\).
The actual exceptional triple's ordinary pool is itself
at that root; it causes no further support.
Since \(P(\rho)=0\), \(P\ne0,\deg P\le2\), the test
\(X(1-X)P^2\) times the squared nonendpoint dormant hull has
degree at most \(2+2m+4\le10\le m+9\).
At \(\rho\) the multiplicity of \(P^2\) is at least that of
\(P(X)(X-\rho)\), so it kills even the derivative residues.
It is again positive in integral and zero on the scalar
rule, contradiction. This completes the affine
\(R^2\mid S_4\) case.

## 4. Constant \(R\) reduces to the same cubic geometry

Rescale \(v\) so \(R=1\), hence the genuine \(v=w\) of grade
three. The base square gives \(w^2=wP(c)\) and \(w=P(c)\)
on every head, \(\deg P=m\le4\). By §2, \(m\ge3\).
The true marked cubic moments of the column-square packet
continue to ordinary cubes in this case, yielding the
polynomial \(P_3=P^2P_1\) for the first and third numerators
(the comparison degrees are below \(N\)).
Thus \(2m+\deg P_1\le N-6\). The head scalar rule
\(P_1/(P H')\) is virtual on \(Z(P)\) through at least
\(N+m-2-\deg P_1\ge3m+4\), so in particular through degree
eleven. No actual tableau order beyond twelve is inferred.

If \(m=4\), \(N\ge14\) and at most one living dormant
nonendpoint remains. As in the double-pole argument,
a positive degree-ten square excludes no such interior
row. The degree-seven support hull and eleven scalar
moments force \(P(X)(X-u)\propto D(X)\) for the sole
such row \(u\). The two true grade-five contrasts
\(X(P(c)-w),(1-X)(P(c)-w)\) pay their product against
every genuine \(F_6\) pure, first making its \(u\)-read
and then its terminal read zero. The fixed omitted
quartic first primitive then contradicts strictness.
This argument does not assume all of \(F_6\) terminal-zero
before its two localized actual pairings.

If \(m=3\), \(N\ge12\). Positive scalar square tests force
at least four distinct dormant labels, since otherwise
the \(P^2\) and endpoint factors and at most one further
squared interior factor have degree at most ten.
With exactly four, the hull tests force \(P\) times
their interior quadratic hull to be \(D\), and the true
grade-four \(C(P(c)-w)\) gives the fixed omitted
contradiction at its first nonzero dormant read.
Thus there are five distinct dormant rows and \(N=12\)
singleton head labels, using all seventeen living slots.
Here \(P_1\) is constant. This is the cubic survivor
stated above, not yet excluded.
