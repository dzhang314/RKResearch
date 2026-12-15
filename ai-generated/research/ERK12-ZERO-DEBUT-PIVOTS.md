# The normalized affine ERK12 zero-debut suffix is impossible

Keep the actual normalized suffix hypotheses below in the invariant-third,
zero-reflected-debut, affine-forward-head branch. The two omitted clocks
may coincide with each other or with retained clocks. This excludes the
stated suffix at all donor splits and prefix poles; the earlier one-distinct-raw
result is the special case of one common nonunit omitted clock off the
retained suffix clocks. Unrestricted \(v=0\) and width nineteen remain open.

## Actual hypotheses from the reduced chart

The tableau is real strict aligned width nineteen of ordinary order
twelve, \(f_4=4,\ (f_5,f_6)=(5,7)\), and \(\dim L_4=4\).
The true \(W=\operatorname{Ann}(E_6)=L_5\) has rank five on
12–19, and its maximal clock-invariant part \(K=L_3\) has rank two.
The normalized reverse ingress supplies the nonzero first retained
\(g\)-read at row 14 (primal clock 1): \(r\mapsto(rS_R)_{14}\)
is nonzero on \(W/K\), where \(S_R\) is the exact reconstruction
from the retained rows \(R=(1,\ldots,16,19)\) defined below.

Write \(\delta=1-a_*\), \(\zeta=(c-a_*)/\delta\). The retained
rows 13–16,19 have shifted clocks \(0,1,\alpha,\beta,1\), respectively,
with \(\alpha+\beta=1,\ \alpha\beta=1/5\).
There is a living unit \(T=e_{19}\in E_6\), \(b_{19}=1/42\),
with model of exact degree six. The actual \(Q=P+\lambda T\in E_5\)
has model \(p\), where \(P\) is literally zero outside the
physical rows 12,13, with \(P_{12}\ne0,\ L_6P=0,\ bP\ne0,\ \lambda\ne0\).
The subinterval-versus-global Lobatto guard gives \(p(c_{15})\ne0\).

Put \(G=AP/\delta\), beginning on row 13 with \(G_{13}\ne0\).
On the literal shifted tail \(M=(A/\delta)|_{13:19}\), the true
word reads on \(G\) through grade five are those of the constant
model on \([0,1]\) after dividing by \(bP\); \(MG=\zeta G\),
and the shifted degree-two discrepancy
\(D=M\zeta G-\zeta^2G/2\) is nonzero. The maximal invariant
subspace \(U\) of \(F_5\) has dimension three.

Alignment gives \(bAP=b(I-C)P\). Since \(bG=bP\) and
\(AP=\delta G\), it follows that \((c_{12}-a_*)b_{12}P_{12}=0\).
Thus the **weighted** support of \(P\) lies at \(a_*\), whether
or not row 12 carries weight. Write \(p=XR\) by the origin
anchor and let \(D_5=132X^5-330X^4+300X^3-120X^2+20X-1\).
The paid \((1-X)D_5\) test on \(Q\) forces \(D_5(a_*)=0\):
its scalar integral vanishes by \(X(1-X)\)-orthogonality and
its numerical value is \(\delta bP D_5(a_*)\).
The paid \((1-X)(X-a_*)P_4\) tests then make \((X-a_*)R\)
proportional to \(D_5\). Thus \(p\) is a nonzero multiple of
\(X D_5(X)/(X-a_*)\).

The [invariant-intermediate debit](erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
at \(n=6\) forbids invariant intermediates at gain two, so
\(F_5+CF_5\) has dimension at least six. The
[rank-four full-spread exclusion](erk12-nineteen-aligned-five-seven-full-spread-fourth-rank/README.md)
rules out seven. The \(n=5\) debit forbids invariant \(F_4\), hence
\(F_5=F_4+CF_4\); also \(U\subset F_4\) since otherwise
\(F_4+U=F_5\) is invariant. Thus for genuine \(w\in F_4\),
\[
 F_4=U+kw,\quad F_5=U+wP_1(c),\quad V=F_5+CF_5=U+wP_2(c).
\]
Write \(Q-p(c)=u_0+L(C)w\) with \(u_0\in U,\ L\in P_1\).

## Cubic silence and the prefix ranks without pinned taps

The [aligned-spill suffix argument](erk12-nineteen-five-pure-localized-spill/README.md#5-a-physical-prefix-sees-every-pure-in-the-aligned-genuine-spill-case)
gives rank two for \(K\) on 17–19. Its rows kill \(T=e_{19}\), so
the two pivots are at 17,18. Thus restriction to \(R\) is an isomorphism
on \(K^\perp\), with inverse \(S_R\). Clock invariance gives
\(CS_R=S_R C_R\), and \(S_Re_{19,R}=e_{19}\).

The actual \(G\in E_6,D\in E_8\) lie in \(K^\perp\), so their shifted
moments are the moments of \(G_R,D_R\) under \(bS_R\). The retained
Lobatto masses at 15,16 give \((bS_R)_iG_i=5bP/12\) there, so
both coefficients are nonzero. Since \(D_R\) is zero through 13,
the four zero moments at \(0,\alpha,\beta,1\) leave \(D_R\) supported
on 14,19. Now \(D_{14}\ne0\), since \(D=S_R D_R\ne0\), \(bD=0\),
and \((bS_R)_{19}=b_{19}\ne0\).

For genuine \(u\in F_3\), terminal pairing gives \(u_{19}=0\).
Writing \(Bu=(b_i u_i)_i\), the original grade-eleven payment is
\[
  0=b(u\odot D)=(Bu)S_R D_R=D_{14}\bigl((Bu)S_R\bigr)_{14}.
\]
This uses the actual product, not a product of compressed columns.
The two paid clock marks stay in the same projected hyperplane
because \(CS_R=S_R C_R\). The
[paid clock-growth lemma](RK-CLOCK-POOL-QUOTIENT-ERK12.md#paid-defect-growth-in-the-clock-pool-quotient)
then gives \(BF_3\subseteq K\); also \(BU\subseteq K\) by invariance.

The literal support of \(Q\) is in retained rows 12,13,19. Thus
\[
 \bigl(B(Q-p(c))S_R\bigr)_{15}=-p(c_{15})(bS_R)_{15}\ne0.
\]
If \(Bw\) were in \(K\), invariance and \(BU\subseteq K\) would give
\(B(Q-p(c))\in K\) from its affine representation. Therefore
\(Bw\notin K\), \(L\ne0\), and \(F_3\subset U\) since \(F_4=U+kw\)
and \(BF_3\subseteq K\).

The restriction rank of \(W\) gives full \(E_6\) rank eleven on
the prefix 1–11; its suffix-supported kernel is
\(\langle P,T,G\rangle\) by the independent first reads.
The genuine \(\ell_6=bY^5A-bY^6/6\), \(Y=I-C\), annihilates
\(E_5\). From \(AG=(C-a_*)G\) and the four normalized reflected
Lobatto pools of \(G_R\) under \(bS_R\), the moments through degree
five are the usual ones and the sixth is \(1/12+5(\alpha^6+\beta^6)/12=43/300\).
Hence \(\ell_6G=-bP\,\delta^6/1800\ne0\).
Since \(\ell_6\) kills \(P,T\) and \(T\)'s model has degree six,
the \(E_5\) prefix kernel is exactly \(kQ\); its rank is ten.
With \(Q=0\) on this prefix, \(Q-p(c)=u_0+L(C)w\) eliminates
the highest \(w\)-mark if \(L\) is nonconstant. If \(L\) is
constant nonzero then \(w,Cw\) reduce to \(U\) and scalar
polynomials through degree six. In either case rank ten forces
\(U\) to have prefix rank three.

## Three possible detector types and their order

Put \(S=P_6(c)+V\), where \(V=U+wP_2(c)\). Its codimension in
\(E_6\) is at most one, hence its prefix restriction has rank
at least ten, independently of the choice of sixth spill.
For a prefix fibre of clock \(s\), use the flag of local spaces
\[
 U_s\ \subseteq\ U_s+k\mathbf1_s\
       \subseteq\ U_s+k\mathbf1_s+kw_s=S|_s\
       \subseteq\ k^{n_s}.
\]
There is at most one extra direction in the second step at each
clock. There is at most one extra direction in the third step
**over all clocks**: on the prefix \(Q=0\), so \(L(s)w_s\)
lies in \(U_s+k\mathbf1_s\), and only the possible root \(\gamma\)
of \(L\) can contribute. There is at most one extra direction in
the last step over all clocks, because
\(\sum_s\dim(S|_s)\ge \operatorname{rank}(S|_{1:11})\ge10\).

Dualize the flag. A passive row kills \(S|_s\) and hence the true
\(E_5\) on its support. A head row kills \(U_s,\mathbf1_s\) and
reads \(w_s\) nonzero. A scalar row kills \(U_s\) and reads
\(\mathbf1_s\) as one. On each fibre choose these annihilator
rows starting with the passive, then the head, then the scalar,
omitting missing types. Subtract already chosen rows to give
distinct last nonzero physical indices: clear the earlier chosen
pivots in decreasing index order, preserving the row type by
the dual flag. This gives a basis of the annihilator of \(U_s\).
Deleting the pivots leaves independent free \(U\)-coordinates,
by triangular solution of these row equations.

There are eight pivots in all, because \(U\) has prefix rank
three and is invariant. At most one is passive and at most one
head; at least six are scalar, including the literal origin.
The remaining three physical indices \(I\) are onto under \(U\).
Rows 2,3 lie in \(I\). Their \(F_3\) reads are independent:
use \(d,Ad\) if \(A_{32}\ne0\), or \(d,Cd\) otherwise (duplicate
rows would violate full prefix rank). Since \(F_3\subset U\), the
\(n=4\) debit forbids \(f_3=3\), so \(f_3=2\). The only detector
through those two rows is the earlier origin. For corrected scalar inputs,
passive and head detectors read zero automatically; scalar
detectors evaluate the polynomial. The same two \(E_3\) inputs
\(X(X-x),X^2(X-x)\) at the first two nonzero scalar reads \(x,y\)
therefore force the third index of \(I\) before \(y\), exactly
as in the guarded inlet. It follows that there are no further
\(I\)-indices after \(y\).

A head detector cannot occur before the third nonzero scalar
read \(z\). If it did, correct \(H_3=X(X-x)(X-y)\) and \(XH_3\)
by \(U\) to zero before the later of \(y\) and the head pivot.
No preceding scalar labels other than \(0,x,y\) need clearing,
and all nonscalar input reads are zero. Both genuine advances then
read zero at \(x,y\) and the head. At the head their scalar models
read zero, so their affine fifth trace multipliers both vanish at
\(\gamma\), where the head has nonzero \(w\)-read. This forces
their \(x,y\) traces to have rank at most one, contrary to the
nonzero three-read bridge minor.

## The next nonpassive pivot after the third scalar read

Use the true three-read bridge on \(x,y,z\); there is no earlier
head, and a passive detector kills each genuine grade-four input.
The cubic fitting argument on the same \(I\) gives corrected
\(Z_3\in E_3\) of model \(H_3\), and the bridge gives corrected
\(Z_4\in E_4\) of model \(f\) with
\[
  Jf=X^2(X-x)(X-y)(X-z),\qquad
  x^2 w_y(x-z)+y^2 w_x(y-z)=0,\qquad
  z=-xy(x+y)/(x^2-4xy+y^2).
\]
Both inputs are physically zero before \(j_z\); the affine fifth
trace of the defect of \(Z_4\) is zero (it vanishes at \(x,y\)).
The fourth trace of \(AZ_3-JH_3(c)\) is \(-\kappa w\), with
\(JH_3(s)=\kappa w_s\) at \(x,y,z\) and \(\kappa\ne0\) by the
same primitive minor. In particular \((Z_3)_{j_z}\ne0\).

Let \(r\) be the next nonpassive pivot after \(j_z\).
There can be only one intervening physical row, the passive
pivot. By the [passive-pivot calculation](RK-FOUR-CLEAN-READS.md#a-single-passive-intervening-pivot),
in either case the two reads \(\ell_r(AZ_i)\) share the same
source factor multiplying \((Z_i)_{j_z}\), and \(A^2Z_3\)
vanishes through \(j_r\). The \(U\)-corrected scalar input
\(H_3(X-z)\) is zero before \(j_r\), since all preceding scalar
pivots are at \(0,x,y,z\), and any passive input read is zero.
Adding the two true fifth-defect traces shows that
\((X-z)JH_3\) has multiplier \(\kappa(X-z)\) through \(r\),
determined at \(x,y\).

If \(r\) is scalar, it is the fourth distinct nonzero scalar
clock \(q\): \(\ell_q(AZ_3)=0\) and
\(\ell_q(AZ_4)=Jf(q)\ne0\), contradicting their common source.
If \(r\) is head at \(\gamma\ne z\), the scalar read of
\((X-z)JH_3\) there is zero, while its trace multiplier gives
\(\kappa(\gamma-z)\ell_r w\ne0\), also impossible.
Thus only a head at \(\gamma=z\) could remain.

## The coincident scalar and head clocks

In this last case \(\ell_r(AZ_3)=-\kappa\ell_r w\ne0\) and
\(\ell_r(AZ_4)=0\). The common nonzero source factor therefore
gives \((Z_4)_{j_z}=0\); its earlier physical entries vanish too,
so its scalar read at \(z\) is zero. Write
\(\Phi=JH_3\). With \(h\) the head coefficient of \(Z_4\), the
two relations \(f(z)+h w_z=0,\ f(x)+h w_x=0\) and
\(\Phi(x)=\kappa w_x,\ \Phi(z)=\kappa w_z\) give
\(\Phi(x)f(z)-f(x)\Phi(z)=0\). Neither \(\Phi(x)\) nor
\(\Phi(y)\) is zero, so \(x-2y\) and \(2x-y\) are nonzero.
Write \(D_0=x^2-4xy+y^2\). Substituting
\(z=-xy(x+y)/D_0\) in the last equality factors its left hand side as
\[
 \frac{x^2z^2(z-x)}{12}\,
 \frac{6xy(x-2y)(x-y)(2x-y)(x^2-3xy+y^2)}{D_0^2}.
\]
All but the last factor are nonzero. Hence \(z=x+y\) and
\(xy=z^2/5\). The bridge's first equation now gives
\(xw_y+yw_x=0\).

Here \(L\) is a nonzero multiple of \(X-z\), and \(p(z)=0\)
because the scalar detector at \(z\) reads the actual marker
relation and kills \(U\). The terminal pairing gives
\(p(X)\) proportional to \(X D_5(X)/(X-a_*)\). Both \(a_*,z\)
are distinct proper roots of \(D_5\). Let \(\Pi_3\) be the
monic complementary cubic of the other three roots.
Evaluating the marker at \(x,y\ne z\) yields
\(w_s\) proportional to \(s\Pi_3(s)\), with the same nonzero
factor at both. Therefore \(\Pi_3(x)+\Pi_3(y)=0\).

Put \(a=a_*\). For the monic \(D_5/132\), its first three
elementary coefficients are \(e_1=5/2,e_2=25/11,e_3=10/11\).
If \(S_i\) are the three for \(\Pi_3\), use
\[
 S_1=e_1-a-z,\quad S_2=e_2-(a+z)S_1-az,\quad
 S_3=e_3-(a+z)S_2-azS_1 .
\]
The impossible gate is
\[
 K(a,z)=(2z^3-3S_1z^2)/5+S_2z-2S_3=0 .
\]
Indeed, for \(P=D_5/132\) the two monic equations
\(P(z)=0,\ (P(a)-P(z))/(a-z)=0\) give a free rank-20 algebra
over \(\mathbb Z_{(43)}\). The second equation uses
polynomial divided difference, not division at a specialized
pair. Modulo 43 the roots of \(P\) are \(2,9,22,35,42\).
On the 20 ordered distinct pairs, \(K\) has the following
residues (rows \(z\) in that order, \(a\) increasing except \(z\)):
\[
\begin{pmatrix}
14&40&42&6\\
23&11&18&4\\
41&20&23&29\\
8&1&19&42\\
39&25&29&20
\end{pmatrix}.
\]
The [shared exact check](erk12-fixed-suffix-clock-pool/quartic_rank_three.py)
gives product 36 modulo 43, so the multiplication determinant
on the monic algebra is nonzero in characteristic zero. Hence
\(K\) cannot vanish on the actual pair. This exhausts all
passive, scalar and head pivot orders under the stated actual
normalized suffix hypotheses, including omitted-clock aliases.
