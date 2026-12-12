# The nonzero constant multiplier is impossible in the fixed-cubic multiclock core

**Theorem.** No real strict nineteen-stage ordinary order-twelve tableau in the aligned, full-spread, two-escape multiclock core has the following simultaneous properties:
\[
 bA=b(I-C),\qquad (f_5,f_6)=(5,7),\qquad F_6=F_5+CF_5,\qquad
 \dim(W+WC)=7,\quad W=L_5=\operatorname{Ann}E_6,
\]
and, in the [fixed cubic chart](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic/README.md), \(\lambda=\mu=0\) and \(Bv=hP_1(c)\) with \(P_1\) a nonzero **constant**. This is an original-coordinate exclusion with an exact finite-place certificate, not a Lean-native theorem or an unrestricted stage bound. Real ERK12 remains **19–20**.

Write \(\beta=b(I-C)\), and use numerical grade equal to rooted size minus one. Here \(P_j^{\rm space}\) denotes real polynomials of degree at most \(j\). A stage is active if its individual \(h_i\) is nonzero, honest if its pure reads \(d_i,v_i,w_i\) all vanish, and quiet raw if \(h_i=b_i=0\). A quiet score is a retained stage with \(h_i=0,\ \beta_i\ne0\). Reverse order below is **physical**, not numerical clock order.

## 1. All three cubic roots are interior: the silent-axis obstruction

The [core theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md) and the fixed cubic theorem give \(F_6=\mathbb R d+vP_3^{\rm space}(C)+wP_1^{\rm space}(C)\), \(Cd=c_2d\), \(Bd=h\odot d=0\), and a degree-three \(G_3\) with three distinct roots in \(Z(XD_5)\). Put \(T_3=S_3/P_1\), a polynomial of degree at most three. At every active stage the actual diagonal identities give
\[
    d_i=0,\qquad v_i=G_3(c_i)\ne0,\qquad
    b_i/h_i=P_1/G_3(c_i),\qquad w_i=G_3(c_i)T_3(c_i).
\]
In particular every active site is living. Two active sites of the same numerical clock would have the same local features \(1,d,v,w\), contradicting full local \(E_6\) rank in the multiclock case. The ten zero scalar moments of \(h\) through degree nine therefore give at least eleven distinct active clocks, by Vandermonde.

The [two-escape geometry](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md) gives \(E_7=E_6+CE_6=\operatorname{Ann}(hP_2^{\rm space})\). Here \(E_6=P_6^{\rm space}(c)+F_6\), so every vector in \(E_7\) is of the form
\[
                 f(c)+k d+vR_4(c)+wU_2(c),\qquad \deg f\le7 .
\]
Indeed taking one clock mark raises the scalar, \(v\), and \(w\) degree caps by one and keeps \(d\) on its same line. If \(i\) is quiet and honest, its literal coordinate vector \(e_i\) belongs to \(E_7\) and is zero on every active stage. In the above representation of \(e_i\), the polynomial \(f+G_3 R_4+G_3 T_3 U_2\) thus vanishes at at least eleven distinct clocks. Its degree is at most \(\max(7,3+4,3+3+2)=8\), so it is the zero polynomial. In particular \(G_3(c_i)=0\) would give \(f(c_i)=0\), whence the actual read \(e_i(i)=0\) at the honest site, a contradiction.

The literal origin is quiet because \(v_1=0\) and \(Bv=hP_1(c)\) with \(P_1\ne0\); strictness gives \(d_1=v_1=w_1=0\). Thus \(G_3(0)\ne0\). The previous fixed cubic theorem already excludes a root at 1. The only remaining roots of \(G_3\) are three distinct interior roots of \(D_5\). A quiet living stage is honest from the actual diagonal products, so by the same argument its clock is not a root of \(G_3\). Its clock is fixed by the terminal marker. Full local rank allows at most one such stage per clock, and the [fixed-weight subtraction](../erk12-nineteen-aligned-five-seven-two-escape-core-polynomial-row-exits/README.md) gives one at each fixed nonroot label, with the fixed nonzero weight. The endpoints are the literal first and last stage: quiet honest peers there would repeat the local features of the already present literal endpoint. There are exactly two interior quiet scores; after the first one at \(p\), call the other \(q\) in reflected units.

## 2. The literal tail and its finite inlet

In reflected units write \(G_3(1-X)/P_1=P(X)/L\) with \(P=X^3-I X^2+J X-R\) monic and \(L\ne0\). Since \(D_5(1-X)=-D_5(X)\), \(P\) has three distinct roots among the five interior roots of \(D_5\), and \(\beta/h=LX/P(X)\) at every actual active. Applying the [paid matched inlet](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md#1-the-fixed-living-quiet-labels-and-a-genuine-matched-reverse-inlet) is legitimate: the lower states through the paid comparison are supported on the actual retained coordinates \((\beta,h)\ne(0,0)\), the active clocks are distinct, and the first quiet score cannot be either endpoint. Its first four retained reads are \(t,u,p,\text{quiet }p\), three distinct active labels with \(t,p,p-2u\ne0\). Their exact ratios are
\[
 -1/t,\qquad (2t-p)/[t(p-2u)],\qquad
 [3p^2-4p(u+t)+6ut]/[tp(p-2u)].
\]
The retained commutator \(\mathcal D=A(I-C)-(I-C)A-A^2\) has zero column at the quiet match. We use the retained comparison only for the paid operations on supported inputs, not as another order-twelve tableau.

The actual ratio at \(t\) gives \(L=-P(t)/t^2\). The other two give
\[
 E_0=-P(t)u(p-2u)-tP(u)(2t-p)=0,\qquad
 E_1=-P(t)p^2(p-2u)-tP(p)[3p^2-4p(u+t)+6ut]=0.
\]
Set \(F_0=E_0/(t-u),\ F_1=E_1/(p-t)\), exact polynomial divisions by nonzero differences. With \(A_0(t)=-Ip^2t+2Jpt-Rp-2Rt+p^3t-p^2t^2\), symbolic expansion gives
\[
 \operatorname{Res}_u(F_0,F_1)=-tA_0(t)B_2(t),\qquad
 F_1=pA_0(t)+2(A_0(t)+tP(p))(u-p).
\]
The explicit quadratic \(B_2\) is given and expanded in the replay. If \(A_0=0\), this identity forces \(u=p\), since \(tP(p)\ne0\). The coefficient \(2(A_0+tP(p))\) cannot vanish either, since \(F_1=0\) would give \(A_0=0\). Thus \(B_2(t)=0\) and \(u=p-pA_0/[2(A_0+tP(p))]\). This yields finite inlet data without any assumption that arbitrary original clocks reduce at a prime.

Use the true same calibrated row \(V\) and its advance:
\[
\begin{split}
 V&=((1-p)I-C)[\beta((1-p/2)I-C)+h(1-p/(2t))],\\
 VA&=((1-p)I-C)[\beta (I-C)((1-p)I-C)/4+hQ(I-C)],\\
 4t(p-2u)Q(X)&=tpu+[(t-p)(p-2u)-pu]X .
\end{split}
\]
Both are zero on the first four retained sites, and \(VA=0\) on the fifth by strictness. It cannot be quiet: its clock would be different from \(p,0\) with nonzero \(\beta\), giving a nonzero advance in the displayed formula. It is therefore a new regular active \(a\). Its \(VA\)-zero gives \(\mathcal R_4(a)=0\), where
\[
             \mathcal R_4=LX^2(X-p)+4P Q .
\]
The earlier ratios at \(t,u\) give zeros of \(\mathcal R_4\) there also. The complete inlet fixture proves that \(\mathcal R_4\) has exact degree four and the remaining monic quadratic \(M=\mathcal R_4/[K(X-t)(X-u)]\), \(K\) the leading coefficient, has distinct roots avoiding \(0,t,u,p,q\) and the three \(P\)-roots. At any such regular zero of \(VA\) one has
\[
                V/h=p^2(X-t)(X-u)/[2Xt(p-2u)]\ne0 .
\]
The pure \(V\mathcal D\) is in \(W\); its quiet \(p\)-read is zero because the retained commutator column is zero there and all operands before its final advance are supported. Thus its only possible \(\sigma\)-coefficient vanishes, and its four distinct active zero reads \(t,u,p,a\) kill the \(hP_3^{\rm space}\) part globally. Here \(\sigma=(h(I-C)^2)A\ne0\) at the actual quiet match by Vandermonde on its three paid nonzero barycentric inputs.

At the next retained site, \(V\mathcal D=0\) gives \(((1-a)I-C)VA=0\) by strictness. A quiet score would therefore have clock \(a\), contrary to \(M(q)\ne0\) (the literal origin cannot occur this early since further active sites remain). Thus it is a different active \(b\), the other root of \(M\), and \(VA_b=0,\ V_b\ne0\).

The six-input recovery and literal deletion in the [honest comparison templates](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-inlet/README.md#4-recover-all-six-taps-to-the-next-retained-position) now apply to this genuine prefix \(t,u,p,\text{quiet }p,a,b\). The proof uses the paid commutator column, distinctness and the nonzero \(V_a,V_b\), not an exceptional affine ratio. In detail put \(r=\beta (I-C)^2,\ \widehat r=r(I-C)+rA\). The six original inputs
\[
                      \beta,\ h,\ h(I-C),\ \beta (I-C),\ \beta (I-C)^2,\ \widehat r
\]
are independent on these six sites by the exact comparison determinant \(\eta=-p^2/[10t(p-2u)]\ne0\). (The replay reconstructs the six-input matrix exactly as well.) Their advances vanish wherever \(\beta=h=0\): for the first five this is the lower flag; for the sixth it is \(\widehat rA=(rA)(I-C)-r\mathcal D\) with \(r\mathcal D=hP_3^{\rm space}\), by the same genuine quiet column argument. An earliest skipped raw before the seventh retained site would therefore have zero outgoing coefficient to every later primal retained site, since the corresponding input columns are a subset of the independent first six. It has no later primal quiet raw recipient by earliest choice. The only unretained living stage is the literal terminal, with \(b_{19}=1/42\); ordinary alignment kills its last possible tap. Deleting a zero-weight unused stage preserves each elementary weight by induction on rooted trees, contrary to the known real nineteen-stage floor. Thus the first seven retained sites are **literal18–12**.

## 3. Second transport and the raw-eleven exit

Set \(x=1-c_{12}\), \(k=(VA)_{12}\). If 12 is regular active, it has a new clock, not a root of \(\mathcal R_4\); if quiet, its only possible clock is \(q\). Hence \(k\ne0\) and \(x\ne a,b\) in both cases. The original pure grade-six terminal-zero space is exactly \(W+W(I-C)=hP_4^{\rm space}+\sigma P_1^{\rm space}\), by the [terminal-zero dimension argument](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-second-transport-raw-eleven/README.md#1-the-terminal-zero-adjoint-room). The first six reads have rank six there (five distinct active labels and the quiet \(p\) with \(\sigma\ne0\)). Both \(\Omega=(V(I-C)+VA)\mathcal D\) and \(\Pi=(VA)\mathcal D\) vanish on these reads, whereas \(\Omega_{12}=(x-a)(x-b)k\ne0\), \(\Pi_{12}=0\). These are the same two-donor commutator calculations: \(A_{14,13}=0\) because \(VA_b=0\) and only \(V_a\ne0\) then, and \(V\mathcal D=0\) gives the total and first clock moment of the two donor contributions \(a,b\). The one-dimensional kernel forces the **global** identity \(\Pi=0\).

If literal11 is raw, its tap to 12 is nonzero, since otherwise the six independent supported inputs kill its later retained taps and alignment kills the terminal tap, allowing deletion. The read of \(\Pi\) at 11 is \((1-c_{11}-x)k A_{12,11}\), so \(1-c_{11}=x\). The reconstruction identity
\[
 VA^2=\beta\phi(I-C)+hT(I-C)+\eta\sigma,\quad \deg T\le3,\quad
 \phi(X)=X^2(6X^2-15pX+10p^2)/120
\]
holds exactly as in the same [second transport](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-second-transport-raw-eleven/README.md#3-original-fifth-accessory-and-a-scalar-matching-condition): the scalar part of \(VA\) is \(X^2(X-p)^2/4\), its primitive is \(X\phi(X)\), and the accessory coefficient is fixed by \(VA=\widehat r/5+\eta h(I-C)^2+\) lower inputs. Its raw11 read is \(\eta\sigma_{11}=kA_{12,11}\ne0\).

The exact matched-clock gate on raw11 is the same formula \(M(x)(x-p)=(\Psi/k)[\Delta(x)-M(x)V_{12}/k]\), where \(\Delta=a+b-2X\), and \(\Psi=-(x-p)\beta_{12}\phi(x)+h_{12}I_\phi(x)\). Here \(I_\phi\) interpolates \((X-p)LX\phi/P\) at the five old active clocks \(t,u,p,a,b\). This formula follows by comparing the two physical reads of \(\Omega\) with its representation \(hH_4+\gamma((1-p)I-C)\sigma\), and eliminating \(\gamma\); the prior transport proves the identity without assumptions on the rational ratio.

If 12 is quiet \(q\), the two ratios in the gate are \(-4\phi(q)/[q(q-p)]\) and \(4M(q)(q-p/2)/[q(q-p)]\). The replay excludes this value in all fixtures. If 12 is active, put
\[
 \Lambda_2(z)=\phi(z)/[z(z-p)]\quad(P(z)=0),\qquad
 J_1(X)=\frac{LX(X-p/2)+(1-p/(2t))P(X)}{(X-t)(X-u)} .
\]
The three values uniquely define the quadratic \(\Lambda_2\); the numerator for \(J_1\) vanishes at \(t,u\) by the actual \(V\)-zeros there. To derive the active ratio \(\Psi/k=-4\Lambda_2(x)\), divide \(P I_\phi-L(X-p)X\phi\) by \(T_5=(X-p)\mathcal R_4/K\): it vanishes at all five old active clocks, has degree at most seven, and at a root \(z\) of \(P\) the quotient equals \(-K\phi(z)/[z(z-p)]\), using \(\mathcal R_4(z)=Lz^2(z-p)\). Also \(M(x)V_{12}/k=4J_1(x)/K\) by the displayed \(V,VA\). Thus active12 satisfies
\[
               (X-p)M(X)+4\Lambda_2(X)(\Delta(X)-4J_1(X)/K)=0 .
\]
The exact gate retains degree three and simple roots, and avoids the distinct old donor factors and denominator. At each root the first six inputs recover the actual row 12; at raw11 add the input \(h(I-C)^2\) with advance \(\sigma_{11}\), normalized to one. These seven inputs are independent because their combination \(VA\) is zero through six and nonzero at 12, with nonzero coefficient \(\eta\) on the added input. The [original grade-six tests](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-raw-eleven-complete/README.md#2-three-original-grade-six-compatibility-equations) compute \(N(h(I-C)^3)\), \(N(\sigma)\), and \(N(\beta (I-C)^4)-\beta (I-C)^5/6\), where \(N\) is the actual reverse advance in the indicated diagonal normalization. All three must lie in the terminal-zero room \(hP_4^{\rm space}+\sigma P_1^{\rm space}\). That room has rank seven on the first seven reads by \(\Omega_{12}\ne0\). In every active candidate the exact true eighth read contradicts the seven-read prediction for all three rows. This closes raw11.

## 4. Retained eleven

Suppose \(y=1-c_{11}\ne x\). Then \(\Pi_{11}=0\) kills the tap to 12, so both rows use just the same first six donors, and \(VA^2=0\) on both. For each of the three grade-six tests write its computed output as \(\beta B_f+hC_f\) on these sites and the old six, by expressing its first six input values in the fixed lower basis. The calibrated lower advances give \(\deg B_f\le5,\ \deg C_f\le3\). As in the [retained comparison](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-complete/README.md#3-two-different-clocks-three-calibrated-quadratics), the quiet \(p\)-read fixes the value \(\ell_f\) of the affine \(\sigma\)-multiplier there. Subtracting \(\ell_f\sigma\) replaces the \(\beta\)-coefficient by \(F_f=B_f+\ell_f\phi/\eta\). For the interpolation \(I_f\) of \(LX F_f/P\) at all five old active clocks, \((P I_f-LX F_f)/T_5=-K Q_f\), with \(Q_f\) the quadratic through \(F_f(z)/[z(z-p)^2]\) at the three roots \(z\) of \(P\). This follows by dividing out all five old roots and evaluating at the three fixed denominator roots. The analogue for \((X-p)\sigma\) gives the same \(\Lambda_2/\eta\) correction; the \(h\)-polynomials are of degree at most four after marking and cancel in the old interpolation. Because \(T_5(X)P(X)\ne0\) at a new regular clock, the necessary equations there are
\[
                        Q_f(X)+(\nu_f/\eta)\Lambda_2(X)=0,
\]
where \(\nu_f\) is the unknown affine slope of the \(\sigma\)-multiplier.
* Two distinct actives would give two common roots of all three adjusted quadratics, forcing \(\Lambda_2,Q_f\) to span dimension at most two. Every exact fixture has rank three.
* If one of these two sites is quiet, it must be \(q\). There \(\phi(q)\ne0\) because \(q\ne0,p\ne0\) and the real quadratic in its definition has negative discriminant. It fixes the slope via \(L_f(q)=-\eta B_f(q)/\phi(q)\) for the affine multiplier \(L_f\). The adjusted quadratics have constant gcd and a retained quadratic leader in every fixture. Two distinct quiet sites are impossible because only \(q\) remains.
* If \(x=y\), one site must be regular and the other quiet at \(q\), since actives and quiet scores each have distinct labels. In either physical order, recover row12 from its six inputs and put an arbitrary normalized tap \(\tau\) from the next reverse row to it. Its other six taps follow from the same six equations, after subtracting \(\tau\) times the input read at 12. They and \(\sigma_{11}\) are affine in \(\tau\). The rank-seven terminal-zero room calibrated on the first seven rows predicts the three actual test values at 11, also affine in \(\tau\). A nonzero affine consistency determinant, computed from the tests at \(\tau=0,1\) and proved exact in both orientations, rules out every actual \(\tau\). No nonzero or integrality assumption on this tap is needed.

## 5. Exact fixture coverage and cold replay

The prime \(787\) gives the simple split \(D_5\)-roots \(21,253,394,535,767\). The unit leader and distinct roots imply that any characteristic-zero fixed tuple is covered at a place of its splitting field. Choose any three of the five interior labels for \(P\) and one of the two remaining labels for \(p\): twenty fixtures. Since \(B_2\) retains degree two with simple roots, its characteristic-zero inlet \(t\) is integral after monic normalization. The other inlet quantities are rational functions with checked unit denominators at every residue choice. Likewise \(\mathcal R_4\) retains degree four and the monic deflated quadratic has both simple roots; this checks all forty \(t\) choices and both \(a,b\) orders. The raw matching cubic retains a unit leader and has distinct roots, so every actual candidate clock is integral at an extension of the same place. The replay uses \(\mathbb F_{787^2}\) for the complete inlet and both middle roots, and \(\mathbb F_{787^{12}}\) for all complete cubic roots (the possible further degrees one, two, or three over the quadratic field divide six). For raw11 it checks all forty fixed quiet reads and 240 actual triangular blocks. It checks 80 different-active ranks, 80 active/quiet gcds, and 160 same-clock consistency systems for retained11.

Every inverse in the fixture computations is of a unit; every linear solve is performed over the exact residue field with nonsingular coefficient matrix. The real normalized taps in these checks are forced by the same exact formulas or left as an arbitrary variable in the matched affine equations. The nonzero minors and affine consistency determinants thus lift directly. For an unmatched active/quiet prospective root, a surviving quadratic leader gives integrality of any common root before the constant residue gcd is used. No arbitrary tableau tap, weight, or unrelated clock is silently reduced. This proves exactly the scoped constant-multiplier exclusion. Cold replay took 2.574 s.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
