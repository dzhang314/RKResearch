# Inlet reduction for the unshared affine multiplier in the fixed-cubic ERK12 core

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core, retain \(bA=b(I-C)\), \((f_5,f_6)=(5,7)\), \(F_6=F_5+CF_5\), \(\dim(W+WC)=7\), \(\lambda=\mu=0\), and \(Bv=hP_1(c)\ne0\) with genuinely affine \(P_1\) **not dividing** \(G_3\). Then:
1. The three roots of \(G_3\) are interior fixed Lobatto labels. The possible two active ordinary-zero peers at the root of \(P_1\) can be replaced, at fixed width and without changing any order-through-twelve elementary weight, by one active peer and one quiet raw peer. The defining chart flags survive.
2. In the resulting physical tableau, the first seven retained positions in reverse order are literal stages 18 through 12. The first six have clocks \(t,u,p,\text{quiet }p,a,b\), where \(p\) is the first interior quiet score and \(a,b\) are the two distinct roots of one fixed quadratic depending only on the denominator cubic and \(p\). All of \(u,\beta/h\) on actives, and these first six rows can be reconstructed from the fixed tuple and one moving inlet clock \(t\).
3. If physical11 is quiet raw in this tableau, physical12 is active, must match its clock, and that clock is one of at most three roots of an explicit **fixed** cubic, independent of the moving inlet clock.

This is an original-coordinate reduction following a specified similarity, not the complete affine-unshared exclusion or an unrestricted bound. Real ERK12 remains **19–20**. No native Lean certificate is asserted.

Use numerical grade equal to rooted size minus one. Quiet means \(h_i=0\), raw means \(b_i=0\), honest means \(d_i=v_i=w_i=0\), and a retained stage has \((\beta_i,h_i)\ne(0,0)\), where \(\beta=b(I-C)\). Numerical reflected clock means \(1-c_i\), always distinguished from physical order.

## 1. The silent-axis argument and the active/raw census

Write \(\rho\) for the affine zero of \(P_1\). The [fixed cubic theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic/README.md) gives a cubic \(G_3\) with three distinct roots in \(Z(XD_5)\). On any active site outside \(\rho\), the [actual diagonal products](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md) give \(d=0,\ v=G_3(c),\ w=G_3(c)S_3(c)/P_1(c)\), and \(b/h=P_1(c)/G_3(c)\) with \(G_3(c)\ne0\). Full local \(E_6\) rank makes these regular active clocks singleton. The genuine ten zero moments of \(h\) give at least eleven distinct nonzero active pools by Vandermonde, hence at least ten regular active clocks, whether or not the \(\rho\)-pool is present.

The [two-escape flag](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md) gives \(E_7=E_6+CE_6=\operatorname{Ann}(hP_2^{\rm space})\). Its numerical representations are \(f(c)+k d+v R_4(c)+w U_2(c)\), \(\deg f\le7\). Multiplying the identity on the regular actives for a representation of any quiet axis \(e_i\) by \(P_1\) yields
\[
                     P_1 f+P_1 G_3 R_4+G_3 S_3 U_2=0
\]
as a polynomial: its three degree caps are \(8,8,8\) and it is zero at at least ten distinct regular active clocks. If \(i\) is honest with \(G_3(c_i)=0\), then \(P_1(c_i)\ne0\) by the unshared hypothesis; evaluating the polynomial gives \(f(c_i)=0\), contradicting the unit read of \(e_i\). The literal origin is honest and silent: \(Bv=hP_1(c)\) shows it is silent if \(P_1(0)\ne0\), and if \(P_1(0)=0\) then \(G_3(0)\ne0\) and \(h\odot v=hG_3(c)\) shows the same. Hence \(G_3(0)\ne0\). The previous fixed theorem rules out \(G_3(1)=0\), so the three roots are interior. A quiet living stage is honest from the diagonal products, therefore not at any cubic root. The [fixed-weight result](../erk12-nineteen-aligned-five-seven-two-escape-core-polynomial-row-exits/README.md) provides exactly the four quiet living sites at the fixed nonroot labels, each unique by local rank, including the literal endpoints.

A \(\rho\)-active site has \(d=0,\ v=G_3(\rho)\ne0,\ b=0\). It is possible only if \(S_3(\rho)=0\); its local features are \(1,w\) since its \(v\)-read is fixed. Thus there are \(r_a\le2\) such sites, and if there are two their \(w\)-values differ. Let \(r_q\) be the number of nonorigin quiet raws. The \(\sigma\)-row in \(W=hP_3^{\rm space}+\mathbb R\sigma\) does not vanish on the quiet raw plane: otherwise the literal second axis and one quiet raw axis among the literal 4/5 repeat both belong to \(E_6\) and, by the origin-zero anchored Gram argument, are pure. Their localized spans contradict the maximal invariant pure line \(\mathbb R d\). On the entire nonorigin ordinary-zero plane \(W\) has restriction rank \(1+\mathbf 1_{r_a>0}\), because all active raw reads of \(hP_3^{\rm space}\) are at the one numerical clock \(\rho\). The same Gram argument says that its \(E_6\)-intersection is genuinely pure. Accordingly
\[
 \dim(F_6\cap\ker B)=r_q+r_a-1-\mathbf 1_{r_a>0}.
\]
If \(P_1\mid S_3\), write \(T_2=S_3/P_1\), of degree at most two. The ordinary image is exactly \(hP_1P_3^{\rm space}\) of rank four by the regular active labels, so its kernel dimension is three. When \(r_a\le1\) this gives \(r_q=4\) and \(H=11\) active stages by the width budget and eleven nonzero pools. When \(r_a=2\) it gives \(r_q=3,\ H=12\) and the two peers have a nonzero pool: if their pool were zero, the required eleven other nonzero labels would require \(H\ge13\), contrary to \(H+3+4\le19\).

If \(P_1\nmid S_3\), there is no active \(\rho\)-site. The ordinary image \(h[P_1P_3^{\rm space}+S_3P_1^{\rm space}]\) has rank five, since the latter generator has nonzero value at \(\rho\) as a polynomial and the active scalar evaluation is injective up to degree four. Thus \(r_q=3\). The restriction of \(E_7\) to the active coordinates has function space \(P_7^{\rm space}+\mathbb R/P_1\): the \(v\)-marks are polynomial of degree at most seven, and \(G_3 S_3/P_1\) has a nonzero simple pole at \(\rho\), with polynomial part of degree at most five. Its next two marks supply no more than that one additional direction. The restriction has rank nine, since multiplication by \(P_1\) reduces a dependence to degree at most eight on at least eleven distinct labels. The annihilator description gives this rank as \(H-3\), so \(H=12\). Also \(h w=0\) and the true scalar moments imply \(\sum h_i/P_1(c_i)=0\); the eleven-order decay of the Cauchy row \(\sum h_i/(Z-c_i)\) shows its numerator with twelve distinct poles is linear with its single simple zero at \(\rho\). This last observation is not needed for the reverse reduction.

## 2. Eliminate the doubled affine-root status by a full-order similarity

Only the divisible branch can have two active \(\rho\)-peers. Let their literal indices be \(i<j\). They agree on \(c,d,v\), so their reads agree on all of \(E_4=P_4^{\rm space}(c)+\mathbb R d+vP_1^{\rm space}(C)\). Both weights \(b_i,b_j\) are zero and so are \(\beta_i,\beta_j\). Define
\[
 \tau=\frac{h_i}{h_i+h_j},\qquad
 T=I+\tau e_j(e_i^{\mathsf T}-e_j^{\mathsf T}),\qquad
 A'=TAT^{-1},\quad b'=b .
\]
The nonzero pool makes \(\tau\) defined, and \(h_j\ne0\) makes \(1-\tau\ne0\). This is a lower triangular similarity, so \(A'\) is strict; it preserves \(c\) because \(T\mathbf1=\mathbf1\) and \(Tc=c\), and commutes with \(C\). Since \(bT=b,\ \beta T=\beta\), alignment gives \(b'A'=\beta\), i.e. \(b'(I-C)\); both \(b'e_j=0\) and \(b'A'e_j=0\).

For two numeric profiles \(x,y\), the product difference \(T(x\odot y)-(Tx)\odot(Ty)\) is supported at \(j\), with value \(\tau(1-\tau)(x_i-x_j)(y_i-y_j)\). It is zero if either input has grade at most four. To check all genuine trees, use induction with extension (grade increases by one) and rooted sum (grades add). A transformed extension transports by \(A'T=TA\). Through grade nine no product defect is possible; at grade ten a product defect can only be at \(e_j\), and extension of a grade-nine profile is still exact. At grade eleven, extension of a grade-ten profile may contribute \(A'e_j\). A genuine product defect first occurs in grades \((5,5)\) or \((5,6),(6,5)\) and is still supported at \(j\). An inherited grade-ten error can only be multiplied by a grade-zero or grade-one profile, which keeps its support at \(j\). An inherited grade-eleven error can only multiply grade zero, which is the constant \(\mathbf1\), and two inherited errors cannot occur at total grade at most eleven. Thus every profile through grade eleven differs from its \(T\)-image by an element of \(\operatorname{span}\{e_j,A'e_j\}\), killed by \(b'\), and \(b'T=b\). All elementary weights through rooted order twelve are preserved. This is not an order claim from a paid comparison fold.

Every numerical and pure flag through grade nine is transported exactly by \(T\), no relation being lost since \(T\) is invertible. In particular the pure ranks, the two spreads, the dual flag, and stage order are preserved. The actual second adjoint is \(h'=hT^{-1}\), with \(h'_i=0,\ h'_j=h_i+h_j\ne0\). The true \(d',v',w'\) are \(Td,Tv,Tw\); \(d,v\) are unchanged because their two reads agree, and the definition of \(w\) transports since \(T\) commutes with \(C\) and the numeric \(c_3\) is unchanged. The ordinary image identities are preserved because \(B\) kills the change at the two raw coordinates and \(P_1(\rho)=S_3(\rho)=0\). The \(h'\odot v'=h'G_3(c)\) identity uses the equal \(v=G_3(\rho)\) at both affected coordinates. Thus the same chart polynomials and zero complementary coefficients apply to the transformed actual tableau. No physical index is permuted or deleted.

After this step all active clocks are singleton. In the divisible case, \(w=G_3 T_2\) holds also if the affine root is active: the difference is supported on its unique active site in the pairing against \(h\), and \(h w=0\) and the zero moments of the polynomial \(G_3T_2\) force its value to vanish. The remaining reverse argument needs only singleton active clocks and the ratio \(b/h=P_1/G_3\), which is already true even at an active affine zero (where the ratio is zero).

## 3. A fixed middle quadratic after the first match

Write the reflected monic denominator \(P(X)=X^3-I X^2+JX-R\) and the true active ratio \(\beta/h=X\ell(X)/P(X)\), with \(\ell\) affine. The denominator never vanishes at an active stage. Also \(\ell\) has no root among the three denominator roots, since the affine root is unshared; the active ratio is allowed to be zero. The [paid matched inlet](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md) applies to actual retained coordinates, with no active repeat. The first four are \(t,u,p,\text{quiet }p\), with distinct active clocks, \(t,p,p-2u\ne0\). The quiet match \(p\) is one of the two interior fixed nonroot labels, since the terminal is unscored and the origin is too late in reverse order; call the other label \(q\). The exact ratios on \(t,u,p\) are
\[
 -1/t,\qquad (2t-p)/[t(p-2u)],\qquad
 [3p^2-4p(u+t)+6ut]/[tp(p-2u)].
\]
The first and third values fix \(\ell(t)=-P(t)/t^2\) and \(\ell(p)=P(p)[3p^2-4p(u+t)+6ut]/[tp^2(p-2u)]\). The second then gives the exact polynomial identity \(F_0=0\), where
\[
 H=-4Ip^2+6Jp-6R+3p^3,\qquad F_0=Htu+R[p^2-2p(t+u)] .
\]
Indeed \(t(p-2u)u\ell(u)-P(u)(2t-p)=-(p-u)(t-u)F_0/(p^2t)\). No division by \(u\) is used. The complete fixed fixture checks \(H-4R\ne0\). If \(Ht-2Rp=0\), then \(F_0=0\) forces \(t=p/2\), contradicting \(H-4R\ne0\). Thus \(u=Rp(2t-p)/(Ht-2Rp)\), as asserted.

Use the same genuine calibrated \(V,VA\) as in the [constant comparison](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-constant-complete/README.md#2-the-literal-tail-and-its-finite-inlet); their formulas depend only on the three matched ratios and \(t,u,p\). In particular \(VA=(I-C-pI)[\beta (I-C)(I-C-pI)/4+hQ(I-C)]\), with \(4t(p-2u)Q(X)=tpu+[(t-p)(p-2u)-pu]X\). Both vanish through the first four retained sites. Put \(\mathcal R=X^2(X-p)\ell(X)+4P Q\), and define the fixed polynomial
\[
 \begin{split}
 K_2(X)={}&(3Ip^2-4Jp+6R-2p^3)X^2\\
           &+(-4Ip^3+5Jp^2-8Rp+3p^4)X+Rp^2 .
 \end{split}
\]
Exact expansion gives \(t(p-2u)\mathcal R=(t-X)F_2(X)/(p^2t)\) with
\[
                    F_2(X)-X(p-X)^2F_0=pt(X-u)K_2(X) .
\]
The identities hold over the rational polynomial fraction field and the denominators are earned at the real inlet. Hence, on an actual method,
\[
          \mathcal R(X)=-\frac{(X-t)(X-u)K_2(X)}{pt(p-2u)} .
\]
The fixture gives exact degree two, simple roots, and nonzero \(K_2\) at \(0,p,q\) and all three denominator roots.

At the next retained site the true \(VA\)-read is zero by strictness; it cannot be quiet, since its \(\beta\ne0\), clock different from \(p,0\), would give a nonzero \(VA\)-read. Thus this fifth site is active at a new \(a\), a root of \(K_2\). The actual \(V_a/h_a=p^2(a-t)(a-u)/[2at(p-2u)]\) is nonzero. The matched quiet column of the retained commutator is zero, so \(V\mathcal D\) has zero accessory coefficient; its four distinct active zeros give \(V\mathcal D=0\) globally by the same supported-operand proof as in the constant chart. At the sixth retained site \((1-c-a)VA=0\). A quiet score would necessarily match \(a\), but \(K_2(q)\ne0\); the literal origin cannot be this early. Thus it is another active \(b\), the other root, with \(VA_b=0,\ V_b\ne0\). The six-input recovery and original literal deletion of the constant proof transfer on exactly this first six pattern; they require only the matched column, nonzero comparison determinant \(\eta=-p^2/[10t(p-2u)]\), the support of the old inputs and their advances, and the absence of another unretained living stage besides terminal. All are proved here. In particular an earliest skipped raw before the seventh would be unused by every later retained site, has no later intervening raw, and its terminal tap is then zero by alignment. Its deletion would preserve every elementary weight, contradicting the real nineteen-stage floor. Thus the first seven retained positions are original physical18–12 **of the normalized tableau**. This applies directly to the initial tableau if no similarity was needed.

## 4. The raw-eleven gate is independent of the moving inlet

Let \(M\) be the monic \(K_2\), \(K\) the leading coefficient of \(\mathcal R\), and \(\Delta=-[X]M-2X\). The clock at physical12 is a new active or the quiet \(q\), hence its \(VA\)-read is nonzero and its clock is distinct from \(a,b\). The terminal-zero grade-six room and two commutators of the [raw-eleven transport](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic-honest-shared-second-transport-raw-eleven/README.md) apply for the same reasons as in the constant chart. In particular \((VA)\mathcal D=0\), and if physical11 is raw its tap to 12 is nonzero by literal deletion and forces their clock match.

With \(\phi(X)=X^2(6X^2-15pX+10p^2)/120\), the exact raw matched-clock equation is \(M(x)(x-p)=(\Psi/k)(\Delta(x)-M(x)V_{12}/k)\), \(k=(VA)_{12}\). At a quiet 12 it has the same two ratios \(-4\phi(q)/[q(q-p)]\) and \(4M(q)(q-p/2)/[q(q-p)]\) as in the constant proof. These now depend only on \(p,q,P\) and the fixed \(M\). The complete fixed replay excludes every quiet case.

For a regular active 12, define \(\Lambda_2\) to interpolate \(\phi(z)/[z(z-p)]\) on the three roots \(z\) of \(P\), and let \(J_\star\) be the affine interpolant of \(P(z)/[z(z-p)]\) on the two roots of \(M\). In the active residual calculation replace the old constant numerator by \(\ell(X)\): \(P I_\phi-X\ell(X)(X-p)\phi\) has degree at most seven and is divisible by the same five-label product \((X-p)\mathcal R/K\). At denominator roots, \(\mathcal R(z)=z^2(z-p)\ell(z)\), with \(\ell(z)\ne0\) by unsharedness. Its quadratic quotient is \(-K\Lambda_2\) and hence the same \(\Psi/k=-4\Lambda_2(x)\) holds. The affine polynomial
\[
        J_1(X)=\frac{X\ell(X)(X-p/2)+(1-p/(2t))P(X)}
                         {(X-t)(X-u)}
\]
exists by the old true \(V\)-zeros. Its true values on \(a,b\), from their \(V/h\)-formula, are \(p^2 P(z)/[2t(p-2u)z(z-p)]\). Since \(K=-[X^2]K_2/[pt(p-2u)]\), this gives the exact fixed identity \(J_1/K=-p^3 J_\star/(2[X^2]K_2)\). Thus the necessary raw gate is the fixed cubic
\[
             (X-p)M(X)+4\Lambda_2(X)
                  \left(\Delta(X)+\frac{2p^3}{[X^2]K_2}J_\star(X)\right)=0 .
\]
All twenty possible fixed tuples have a unit cubic leader, simple roots, and coprimality with \(M(X)(X-p)P(X)\) at the indicated place. This is a list of **candidate clocks**, not tableaux. It does not reduce or exclude the remaining moving \(t\), or any retained11 case.

## Replay and characteristic-zero coverage

The symbolic identities are tested exactly. The finite fixtures concern *only* the five fixed \(D_5\)-roots, fully simple split at 787 with unit leading coefficient, and the derived rational coefficients whose denominators are checked there. The ordered remaining \(p,q\) for each denominator triple give 20 fixtures. Fixed-input unit and simple-root tests therefore lift to characteristic zero at an extension of a place of the fixed splitting field. Neither an arbitrary first inlet nor an actual coefficient has been assigned a residue. The middle roots and the candidate raw matching clocks have exact algebraic degree at most two and three, respectively, over the fixed splitting field; a unit leader permits their later reduction if needed.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
