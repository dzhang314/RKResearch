# Three zero weights: nonaligned cyclic first-residual tail

**Result.** No strict real eighteen-stage ordinary order-twelve
tableau has exactly three zero output weights, \(f_5=5,f_6=6\),
all three literal ghost axes in \(F_5\), and a genuine nonzero
first backward residual \(\ell=bA-b(I-C)\) for which both
\(\ell\) is not a clock eigenrow and the actual \(L_2\) is
not clock invariant. There is also no nonaligned candidate
with all three literal axes in \(F_5\) and \(c_{18}=1\),
irrespective of the first residual type. In the genuinely
nonaligned late analysis below the terminal clock need not
initially be one. The result uses no ordinary reverse order.

Use grade equal to rooted size minus one, \(Y=I-C\),
\(G=\ker\operatorname{diag}(b)\), and the actual banks
\(F_j,E_j,L_j\). By the
[three-zero purely raw forward core](../erk12-eighteen-three-zero-f6six-pure-core/README.md),
the actual forward flag is \(F_5=G+wP_1,\ F_6=G+wP_2\),
where \(P_j\) denotes scalar polynomials through degree \(j\).
The true \(w\) can be cleared on all three raw coordinates
in \(F_5\). Noninvariance of \(F_6\) ensures at least four
effective living \(w\)-labels. The actual \(E_6=P_6(c)\oplus F_6\)
has rank thirteen. The ordinary width floor makes physical
terminal live. Since \(\ell\ne0\), strict backward growth
gives exact ranks \(j\) through \(L_5=W=\operatorname{Ann}(E_6)\).
If \(c_{18}=1\), all true backward rows vanish at the terminal
by strictness and the terminal reflected clock zero, so
\(e_{18}\in E_6\). The literal-terminal proof in sections 1–2
of the preceding packet applies unchanged (those sections
need the marker at clock one, not \(bA=bY\)). Henceforth
write \(t=Y_{18}\ne0\).

In the stated cyclic branch \(L_2=\ell P_1\). Since \(L_2\)
is noninvariant, \(L_3=\ell P_2\).
\(L_3\) is not invariant: its outgoing two-detector
Hermite gain would exceed the exact one increase into
\(L_4\). \(L_4\) and \(L_5\) are noninvariant by the
[lagged backward result](../erk12-eighteen-invariant-backward-lagged-exit/README.md).
Consequently \(L_j=\ell P_{j-1}\) through \(j=5\),
with at least six distinct active \(\ell\)-labels.
No nonzero row of \(W\) is supported at one clock.

## 1. Four actual pivot advances are nonzero

Let \(N\) be the strict transpose in reversed physical
order, and write \(y=1-c\). The following true unnormalized
identities hold on all rows, with \(P_0=1\):
\[
 \begin{aligned}
 N(b y^j)&=b\,y^{j+1}/(j+1)+\ell P_j(y) &&(0\le j\le4),\\
 N(\ell y^j)&=\ell L_{j+1}(y)&& (0\le j\le3).
 \end{aligned}
\]
The named individual polynomials have degree at most
their subscripts. In this section assume the last six
original physical rows are living, \(\ell\)-active
and have distinct numerical clocks. The first
reverse row (literal terminal) has \(y=t\ne0\)
and \(\ell=-bt\). We show the leading coefficient of
each \(L_1,\ldots,L_4\) is nonzero. In the pivot null
tests below a product over the first \(k-1\) exterior
clock factors, times \(\ell\), vanishes at those
donors. Strictness and an identically zero advance
then kill the sole extra tap from reversed row \(k\)
into row \(k+1\), since its \(\ell\)-value and all
its clock differences are nonzero. Thus throughout
those first \(k+1\) rows the tested inputs only see
their first \(k-1\) donors. Earlier rows need no
extra support premise.

**First pivot.** If \(N\ell=0\), the first tap to
the second is zero. On the first two rows
\(\ell=-b y\) and \(P_1(y)=y/2\), with both clocks
nonzero and distinct. Thus \(P_1=Y/2\). Set
\(G_0=\ell+b y\). The identities give
\(N G_0=yG_0/2\) and
\(N(yG_0)=y^2G_0/3+\ell T_2(y)\),
where \(\deg T_2\le2\). The first two clocks kill
this correction. If any \(y=0\) row has \(G_0\ne0\),
take its first such row. Strictness in the first
identity makes all earlier \(G_0\) zero, and
\(\ell=G_0\ne0\) there forces \(T_2(0)=0\) by
the second identity. Thus \(T_2=0\) and strictness
kills \(yG_0\); if no such zero clock exists, the
first identity already kills \(G_0\). In either
case \(\ell Y1=-bY^2 1\ne0\), contradiction.

**Second pivot.** A zero advance of \(\ell(y-t)\)
makes the first three rows see just donor \(t\)
on the tests. Thus
\[
 \ell(L_1+t)=-t b y,\qquad
 b y(y/2-t)+\ell(P_1-t)=0 .
\]
Eliminating \(by/\ell\) at the three actual rows
gives a degree-two polynomial with three roots,
\((L_1+t)(Y/2-t)-t(P_1-t)\).
Its quadratic coefficient is nonzero by the first
pivot. This is impossible, with no division by \(y\).

**Third pivot.** If the quadratic-root input
has zero advance, the first four rows see
only two actual donors. Interpolate \(\ell/b\)
there by \(Q_0=a_0+a_1Y\), and \(\ell y/b\)
by \(Q_1=a'_0+a'_1Y\), on the two donor sites.
The same two-donor sums for the genuine tests give
\[
 \ell V_i=b y A_i(y),\quad
 A_i=(JQ_i)/Y,\quad
 V_i=L_{i+1}-\sum_j [Y^j]Q_i\,P_j,\qquad i=0,1 .
\]
The polynomial \(A_0V_1-A_1V_0\) vanishes at all
four clocks after division only by \(\ell\), hence
is zero. Its cubic coefficient forces \(a_1=0\)
by the nonzero quadratic coefficient of \(L_2\).
Thus \(Q_0=-t\), since it reads \(\ell/b=-t\)
at the literal terminal. Then \(V_0=L_1+t=Y\):
the first two distinct donor reads already give
that affine calibration, including a possible
zero clock. Consequently at every tested nonzero
clock \(\ell=-t b\). At least three first clocks
are distinct and nonzero. With \(G_1=\ell+t b\),
\[
   N(yG_1)-y^2G_1/2
                    =\ell(L_2+tP_1-Y^2/2).
\]
Its degree-two correction is zero at all these
clocks by strictness of the true inputs, so
identically zero. Hence \(yG_1=0\) globally,
contradicting the paid \(\ell Y1=0\) and
\(bY1=1/2\).

**Fourth pivot.** If the cubic-root input
has zero advance, the first five rows see
only their first three donors. Interpolate
\(\ell y^i/b\) there by \(Q_i\in P_2\)
for \(i=0,1,2\). The same identities
\(\ell V_i=b yA_i(y)\) hold at all five
measured rows with the displayed formulas.
The determinant \(A_0V_1-A_1V_0\) has
degree at most four, hence vanishes
identically. Its degree-four coefficient
is
\[
       \tfrac13[Y^2]Q_0\,[Y^2]L_2 .
\]
The apparent \(P_2\)-leading terms cancel
exactly, because the subtraction term in
\(V_i\) is \(-[Y^2]Q_i\,P_2\).
Thus \(Q_0\) has degree at most one and
\(V_0\) has degree at most one.
Now \(A_0V_2-A_2V_0\) also has degree
at most four and is zero at five clocks.
Its degree-four coefficient is
\(\tfrac12[Y]Q_0\,[Y^3]L_3\),
since the \(P_j\) terms have degree at most two.
Thus \(Q_0=-t\) is constant. The same
calibration and propagation as for the
third pivot give \(\ell Y1=-t/2\ne0\).
This is again impossible.

For \(k=1,2,3,4\), the \(k\)-th pivot is the advance
of the input with exactly \(k-1\) clock factors. Its
scalar polynomial has degree at most \(k\) and vanishes
at the first \(k\) distinct output clocks by strictness,
as every earlier donor has zero input. If its highest
coefficient were zero it would be the zero polynomial,
already excluded. Thus its leading coefficient, which
is that of \(L_k\), is nonzero.

## 2. Distinct six-site Newton path is impossible

On these six active distinct physical rows
in original order, use the true incoming
vector \(v_0\) with reads \(1/(\ell_i\nu'(y_i))\)
and zero elsewhere, where \(\nu\) is their
monic hull. It is in \(E_6\) by \(\ell P_4\).
For \(j=1,\ldots,5\) take the Newton columns
\(v_j\) with the first \(j\) physical clock
factors in the numerator. Genuine
\(\ell P_{4-j}\) on \(E_{6+j}\) and strictness
give \(A v_j=\alpha_j v_{j+1}\)
along each successive nonzero lift.
For \(j=1,\ldots,4\), read
\(\ell Y^{4-j}\) on this advance:
\(\alpha_j\) is the leading coefficient
of \(L_{5-j}\), since both barycentric
factors have leading coefficient one.
It is nonzero by section 1.

If \(Av_0=0\), its actual five positive
ordinary \(bY^j\)-moments are zero
by the paid scalar adjoints.
With one zero clock, Vandermonde on the
five nonzero clocks contradicts \(b_{18}\ne0\).
Otherwise they force \(y_i b_i/\ell_i=-1\)
on all six, reading at literal terminal.
The first two reverse rows then both have
\(\ell=-b y\); the second \(Nb=0\) makes its
tap from the first zero, so \(N\ell=0\) there.
This contradicts the nonzero affine \(L_1\)
with its root at the first clock.
Thus the initial shift coefficient is
nonzero too, and \(bA^5 v_0\ne0\).

Apply the genuine
[paid budget-five suffix gate](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md#the-penultimate-tap-already-vanishes-at-budget-five).
It makes \(bA^4v_0=bA^3v_0=0\).
These are the first and second leading
divided differences of \(b_i/\ell_i\)
on the last two and three physical rows,
since all shifts are nonzero.
Thus \(\ell=-t b\) on the first three reverse
rows. Comparing \(N\ell=-t N b\) and
\(N(y\ell)=-t N(by)\) there forces
\(L_1=Y-t\) and \(L_2=Y^2/2-tP_1\).
The global identity
\(N[y(\ell+t b)]=y^2(\ell+t b)/2\)
then gives the same strict contradiction
\(\ell Y1=-t/2\). This proves the
distinct tail exit.

## 3. The original physical late marker and fixed forward cut

The actual \(\lambda=Bw\) and \(\lambda C\)
are in \(W=\ell P_4\). Polynomial
comparison over at least six labels gives
\(\lambda=\ell R,\deg R\le3\).
No two living physical rows can duplicate
an actual feature \((c,w)\) or give more
than two peers at one clock: this would
give a localized row of \(W\), since the
full true numerical \(E_6\) read on that
living fibre is only \(1,w\).
At any \(\ell\)-silent living row among
physical 13–18, its literal axis is in
\(E_6\). If its clock is not one, both
weighted \(bA^4,bA^5\) are nonzero there
by the actual \(bY^j\) adjoint moment
identity on \(E_6\). The paid penultimate
gate excludes it. Similarly active peers
on a repeated nonendpoint clock have
different \(\ell_i/b_i\) by distinct \(w\)
and \(w=(\ell/b)R(c)\).
Their \(\ell\)-balanced same-clock vector
in \(E_6\) has both forbidden taps.

If the latest raw ghost were \(g\ge13\),
its genuine \(Ae_g\in F_6\) would have
at most five living successor reads.
Its ordinary moments through degree five
kill every pooled read; all nonendpoint
successor clocks are distinct by the
preceding test. Only localized living
reads at clock one could survive, but
\(wP_2\) with at least four effective
living labels has no such nonzero
localized member. The whole column
would be zero and the raw ghost
deletable. Thus all physical 13–18
are living. If they are all active and
distinct, section 2 excludes them.
The alternatives above now give a
nonzero actual \(E_6\) marker \(T\)
at clock one in physical positions
at least 13: an \(\ell\)-silent literal
axis, or an \(\ell\)-balanced repeat.
It cannot be pure by the same
nonlocal \(wP_2\) support guard.
Normalize its true scalar model to
\(XD\) by the anchored \(Y P_4\)
moments.

Indeed \(AT=0\): it is supported on
at most five later rows, whose
nonendpoint clocks are distinct,
and at most one later row has clock one
because that clock has at most two
living peers and at least one is
at the beginning of \(T\). The true
scalar \(bY^jAT=j!\,bA^{j+1}T=0\)
for \(0\le j\le4\) kill all these
reads. These are paid on the actual
grade-six input and its grade-seven
advance, without \(bA=bY\) as a
global row identity.

The actual relation is now
\(XD(c)=T+g+wQ(c)\), \(g\in G,\deg Q\le2\).
The first physical 12 rows contain
nine living rows including origin,
and no duplicate \(1,w\) features,
so supply eight effective local
nonorigin reveals. The same
[delayed clock-one fixed forward cut](../erk12-eighteen-three-zero-f6six-pure-core/README.md#3-minimum-backward-rank-at-k3-an-actual-delayed-clock-one-marker)
applies to this actual marker (its
construction required no global
first adjoint equality at the
forward cut). Nonzero \(Q\) uses
the head-length-two fixed numerator
and all common-root guards. If \(Q=0\),
all early living clocks lie in \(0,Z(D)\),
so there is no foreign mark. At least
eight early reveals force all five
openings by the free-axis integral rule.
The required subsequent marks at
1 and \(7/12\) from the fixed
head-length-two zero-numerator
chronology cannot occur. This is the
final contradiction.

NonalignedPivots.lean verifies the
cleared leading-coefficient cancellation
and protected grades. The actual
rooted and physical-rank deductions
above are written proofs.
