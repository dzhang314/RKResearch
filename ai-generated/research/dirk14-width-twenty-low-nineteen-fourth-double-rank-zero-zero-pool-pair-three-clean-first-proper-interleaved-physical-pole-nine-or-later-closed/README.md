# A first pole at physical row nine or later is impossible in the moving interleaving

**Exact scope.** Take a real original ordinary width-twenty DIRK14
tableau with \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), hidden cubic, an active zero-\(\xi\)-pool
double and three ordinary weighted exterior cleans including the
literal origin \(O\). Use physical \(i<a<t<j\), with
\(\rho=c_i=c_j\ne0\), and the moving hypotheses \(\Lambda\ne0,\ P(0)\ne0\)
for the true complementary monic quartic \(P\).
The first pole \(i\) cannot occur at physical row nine or later.
This proof is entirely before the first pole except for one
nonzero original mask value at it. It does not yet decide
physical \(i=7,8\), or other rank/allocation/interleaving charts.

## 1. Fresh pre-pole geometry and the nonzero sixth diagonal

Use the [actual three-clean flags](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-gated-chronologies/README.md).
Here \(E_m\) is the original rooted stage span through grade \(m\)
(grade is tree size minus one) and \(F_m\) its true pure
scalar-model error space. The original pure axis is \(e_s\in F_3\),
and
\[
 F_4=\mathbb R e_s+\mathbb R v,\quad
 F_5=\mathbb R e_s+v\mathcal P_1(c),\quad
 F_6=\mathbb R e_s+w\mathcal P_3(c),\quad
 F_7=\mathbb R e_s+w\mathcal P_4(c),\quad v=(C-\rho\operatorname{Id})w .
\]
The axis \(s\) is at the first nonzero original clock by the
[initial cubic and \(C(2)\) argument](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-inclusive-prefix-floor/README.md#1-the-true-prefix-including-the-clean-is-stiffly-accurate-of-order-seven).
On each off-pole \(R\)-singleton \(v=P(c)\), and \(v,w\) vanish at
the literal clean origin \(O\). At the pole \(v_i=0,\ P(\rho)\ne0\).
There is at most one actual extra retained zero, because the
off-pole \(R\) labels are singleton clocks.

If \(i\ge9\), there are at least three proper off-pole predecessors.
Denote the first three by their clocks \(r,e,\theta\) in physical
order. All are live where \(w\) and \(v\) are measured. In fact at
an earliest dead proper raw, \(Ae_s\in F_4\) gives zero \(s\)-tap,
and four actual probes \(A(w c^{\odot k})\), \(0\le k\le3\), vanish
at that raw by \(F_7\). At most two earlier proper labels and one
true extra origin could supply earlier nonzero \(w\) entries. The
clock labels on these \(R\) raws are distinct, and at an actual
extra zero \(w=P(0)/(-\rho)\ne0\). The probes therefore kill every
earlier proper tap. Original \(C(2)\) and the cubic equality on
\(R\) would then give its nonzero clock divided by two and by
three as the same diagonal, impossible.

Write \(Jg(X)=\int_0^Xg,\ K=CA-AC-A^2\), and define the original fields
\[
 p_0=X(X-r)(X-e),\quad p_1=(X-\theta)p_0,\quad
 f=p_0(c)-p_0(c_s)e_s,\quad D=Af,\quad G=p_1(c)-p_1(c_s)e_s .
\]
The scalar action of \(K\) is zero by
\(XJg-J(Xg)-J^2g=0\). Thus \(Kf\in F_5\). Its actual zero
reads at \(r,e\) kill the affine \(v\)-multiplier, and its zero
\(s\)-read kills the axis coefficient. At \(\theta\) its first
nonzero retained input gives the equation
\(-A_{\theta\theta}^2p_0(\theta)=0\), so that diagonal is zero.
Consequently \(D,G\) are zero through \(\theta\), and off \(s\)
\[
           D=I(c)-\lambda v,\qquad I=Jp_0 .
\]
The samples \(I(r),I(e),I(\theta)\) equal
\(\lambda P(r),\lambda P(e),\lambda P(\theta)\), and
\(\lambda\ne0\) since \(12I(r)=r^3(2e-r)\) and the partner
cannot both vanish. An extra retained zero before \(\theta\)
would have both \(D=0\) and \(I(0)=0\) there, contrary to
\(\lambda P(0)\ne0\); hence the first five actual rows are
exactly \(O,s,r,e,\theta\).

Here is the exact affine primitive needed at row six. Put
\(S=r+e,\ U=re\). To obtain
\[
                         (6U-S^2)\theta=US ,
\tag{1}
\]
take \(q\in X\mathcal P_3\) and \(\eta\in\mathbb R\) with
\(q(r)=\eta v_r,\ q(e)=\eta v_e\). This space has dimension
at least three, and projection to \(q\) is injective.
The grade-four input \(q(c)-\eta v\) cleared at \(s\) is
zero before \(\theta\); its advance is zero through the
explicit \(\theta\). Hence its \(Jq\) samples on \(r,e,\theta\)
have image dimension at most two by \(F_5\). A nonzero kernel
primitive is proportional to \(X^2(X-r)(X-e)(X-\theta)\).
Its derivatives at \(r,e\) give
\(r^2(r-\theta)P(e)+e^2(e-\theta)P(r)=0\).
Substituting the two \(I\) samples yields
\((r-\theta)e(2r-e)+(e-\theta)r(2e-r)=0\), which is (1).
In particular \(S\ne0,\ 6U-S^2\ne0\) by \(U,\theta\ne0\).

The live \(I(r),I(e)\) samples give
\[
 W=(2e-r)(2r-e)=9U-2S^2\ne0 .
\]
The affine interpolant of \(J(Xp_0)/I\) at \(r,e\) has
intercept and slope
\[
 \alpha=\frac{US}{5W},\qquad \beta=\frac{6(4U-S^2)}{5W}.
\]
Indeed the two exact values are
\(r(5e-3r)/(5(2e-r))\) and \(e(5r-3e)/(5(2r-e))\).
The polynomial \(J(Xp_0)-(\alpha+\beta X)I\) is divisible by
\(X^2(X-r)(X-e)\); the linear quotient has leading coefficient
\(\gamma=1/5-\beta/4=(6U-S^2)/(10W)\ne0\) and constant
\(-\alpha/2\) by the \(X^2\) coefficient. Equation (1) gives
\(\alpha/2=\gamma\theta\), proving
\[
                  Jp_1=(\alpha-\theta+\beta X)I+\gamma Xp_1 .
\]
The true grade-five error of \(AG\) has affine \(v\)-multiplier
determined at \(r,e\) by the two zero reads of \(AG\).
Using \(I=\lambda v\) there, it follows that
\[
          AG=(\alpha-\theta+\beta C)D+\gamma CG,\qquad
          A(D+G)=(C-\theta\operatorname{Id})D .
\tag{2}
\]
The first equality is initially off \(s\) and also holds at \(s\)
since all those actual values are zero. The second is \(Kf=0\)
with \(G=(C-\theta\operatorname{Id})f\). Both are original
tableau identities.

Row six is an actual off-pole raw. If it is the extra zero,
then \(D_6=-\lambda P(0)\ne0\), \(G_6=0\), and the second
equation of (2) gives \(\delta_6=A_{66}=-\theta\ne0\).
If its clock \(d\) is proper, then \(G_6=p_1(d)\ne0\).
If \(\delta_6=0\), the first-five zeros of both inputs and
the second equation in (2) give \((d-\theta)D_6=0\), hence
\(D_6=0\). The first equation would give
\(0=\gamma d p_1(d)\ne0\), impossible. Thus the actual sixth
diagonal is nonzero in both cases, without using any assertion
about the pole diagonal.

## 2. The true crop forces two explicit incomparable rows

The first eight actual rows precede \(i\). Besides \(O,s\)
they contain six off-pole \(R\)-singletons of distinct clocks;
a genuine extra origin among them may coincide numerically
with \(O\), and the \(s\) clock need not be distinct.
Let the true grade-four mask be
\[
                      M=P(c)-v-(P(c_s)-v_s)e_s .
\]
On the whole pre-pole prefix it is supported just at \(O\)
with value \(P(0)\ne0\). On the first seven, scalar
\(\mathcal P_4(c)\) fills the five actual \(R\)-singleton
values, \(M\) fills \(O\), and \(e_s\) fills \(s\). Thus the
literal \(E_4\) crop is full seven, and is injective on original
\(E_4\) because \(\dim E_4\le5+2=7\). The same argument with
\(\mathcal P_5(c)\) and six singleton values gives full rank
eight for \(E_5\) on the first eight. The extra-origin value
is filled by scalar interpolation on \(R\); it is the mask,
not an invented distinct clock, that fills \(O\).

The original fields \(D,G\in E_4\) have independent models
\(I,p_1\): the latter has nonzero \(X\) coefficient
\(-\theta U\), whereas the nonzero \(I\) has none.
An original zero combination with model \(g\) would have
\(b\)-pairing with \(g(c)\) equal to \(\int_0^1 g^2=0\).
The product of the rooted columns adds the grades and
multiplies their models, so this test has stage grade at
most eight and uses only rooted order at most nine.
Real positivity thus gives independence of the actual
vectors. By the first-seven injectivity and first-five zeros,
they are independent on rows six and seven.

Their original \(K\)-images are pure \(F_6\) and vanish
through row five, forcing their \(w\)-multipliers to vanish
at the three live actual clocks \(r,e,\theta\). Thus their
crops on rows six and seven lie in the line spanned by the
crop of
\[
                    \Gamma_\ell=w_\ell(c_\ell-r)(c_\ell-e)(c_\ell-\theta).
\]
But the actual two-row \(K\) block with those input zeros
has diagonal \(-\delta_6^2,-\delta_7^2\) and is lower
triangular. Its first diagonal is nonzero, so
\(\delta_7=0\). Also \(\Gamma_6\ne0\), because at least
one of \(D,G\) has nonzero sixth entry and therefore has
nonzero sixth \(K\)-entry. We have \(\Gamma_7\ne0\) as well.
At a zero clock this uses \(P(0)\ne0\); at a nonzero clock
\(h=c_7\), a zero \(w_7\) would make \(F_7\) vanish at the
actual explicit row seven. Its genuine advances of every
rooted stage column of grade \(n-1,\ n\le7\), would then
read \(h^n/\gamma(\tau)\) from its six strict original donors.
The literal matrix and output divided by \(h\) give all
order-seven conditions by stage-grade homogeneity, forbidden
by the [ordinary real DIRK7 floor](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-inclusive-prefix-floor/README.md#2-a-width-seven-inclusive-prefix-is-impossible).
The row-seven clock is distinct from \(r,e,\theta\) by the
off-pole singleton labels in either case.

The full first-eight \(E_5\) crop makes original \(E_5\) inputs
zero through row five arbitrary on rows six through eight.
Their \(K\)-images belong to original \(F_7\), vanish through
row five, and have \(w\)-multipliers divisible by
\((X-r)(X-e)(X-\theta)\). Thus the actual three-row block
image is contained in the span of the crops of
\(\Gamma,C\Gamma\). That span projects injectively to rows
six and seven, with determinant
\((c_7-c_6)\Gamma_6\Gamma_7\ne0\). The projected block
image has rank at most one by \(\delta_7=0\), so the block
has rank one (its sixth diagonal is nonzero). Consequently
\(\delta_8=0\) and \(K_{87}=0\), the latter giving
\(A_{87}=0\) since \(c_8-c_7\ne0\). These are original
row statements, not a deletion assumption.

## 3. The one-dimensional pre-pole kernel has the wrong scalar model

The actual \(CM\in E_5\) is zero on the first eight and
nonzero at the actual first pole \(i\), with value
\(\rho P(\rho)\ne0\). It has scalar model \(XP(X)\).
Since the first-eight crop has rank eight and the original
\(E_5=\mathcal P_5(c)+F_5\) has dimension at most nine,
the kernel of the original restriction of \(E_5\) to the
first eight is **exactly** the line \(\mathbb R\,CM\).

Take a nonzero combination \(H\) of \(D,G\) zero also at
row six. Its original scalar model \(q\) is nonzero by
the independence of \(I,p_1\), and \(q(0)=0\).
The true \(AH\in E_5\) vanishes through row eight:
it vanishes through six by causality; rows seven and eight
are explicit and there is no tap from seven into eight.
Thus \(AH=b_*\,CM\) as full original vectors, for a scalar
\(b_*\). The zero vector \(AH-b_*CM\) has the assigned
model \(Jq-b_* XP\) of degree at most five. Pair it using
the actual original \(b\) with this model evaluated at \(c\).
The product grade is at most ten, hence rooted order at
most eleven suffices to give the integral of the square
of this polynomial. Its zero output therefore forces the
polynomial identity \(Jq=b_*XP\).

The derivative of \(Jq\) at zero is \(q(0)=0\), whereas
\((XP)'(0)=P(0)\ne0\). Thus \(b_*=0\), making
\(Jq=0\) and \(q=0\), impossible. This proves the stated
physical pole cutoff for either placement of any optional
extra origin. No replay, adjoint at a clean, or assumption
on a later diagonal is used.
