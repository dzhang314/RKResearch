# M4-double live non-C(2): complete visible-fourth two-clean rank-three exclusion

**Scoped theorem.** In the original real ordinary lower-triangular width-twenty order-fourteen tuple
\[
                    (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with zero reverse invariant core, live numerical \(q\)-pools, non-\(C(2)\), forward invariant rank three and two nonterminal weighted cleans, the fourth space cannot have a moving component outside the invariant core \(U\).

The [non-C(2) rank dispatch](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-live-rank-dispatch/README.md) and [three-clean completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-live-three-clean-complete/README.md) therefore leave only \(F_4=U\), rank three, with two cleans. The new visible-fourth proof uses the exact pure square to show that the head is polynomial on the ordinary-weighted dirty rows, except for at most one very specific physical pole triple. An ordinary positive integral excludes the polynomial case. At the exceptional triple a true clean row residue cap leaves four or five earlier dirty rows, and a two-dimensional compensated family contradicts the single available scalar double primitive. This closes the visible-fourth chart without any unearned full fifth refund.

## 1. The true square and ordinary positivity

Use the common low-product flag and clean pencil of the rank dispatch. In particular \(F_3\subset K\subset U\), where \(K\) is the literal span of the axes with \(b_i=q_i=0\), \(k=\dim K\ge2\), and \(U\) is the maximal clock-invariant part of \(F_6\), of rank three. It consists of \(K\) and all clock-local \(q\)-kernels on ordinary-zero dirty coordinates. Let the two nonterminal weighted cleans be at distinct clocks \(a,b\ne1\); the literal terminal is at one, with \(b_s\ne0,\ Ae_s=0\). There are at least thirteen distinct nonzero numerical \(q\)-pools, and
\[
 \begin{gathered}
 M_3=\mathbb R d,\qquad d=qL(C),\quad 0\ne L\in\mathcal P_1,\qquad
 M_j=q\mathcal P_{j-2}(C)\ (4\le j\le6),\quad M_7^0=q\mathcal P_5,\\
 q\perp E_9+CE_9+C^2E_9 .
 \end{gathered}
\tag{1}
\]
Thus the scalar \(q\)-moments through degree eleven are paid. Here grades are tree order minus one.

The genuine forward clock bands are
\[
 F_6=U+h\mathcal P_2,\quad G_7=F_6+CF_6=U+h\mathcal P_3,\quad
                           F_4\subset U+h,\quad F_5\subset U+h\mathcal P_1 .
\tag{2}
\]
There are two possible pure grade-seven allocations, \(F_7=G_7\) or \(F_7=G_7+\mathbb R L_7(\mathbf c)\), with shifted Legendre polynomials \(L_j\) normalized at one. Choose a moving vector of \(F_4\) itself as the head \(h\), possible by the constant moving cap in (2). The actual pure quartic products give
\[
                         L(c_i)h_i=P(c_i)\quad(q_i\ne0),\qquad
                            b\odot h=qT_2(C),\quad \deg T_2\le2.
\tag{3}
\]
Here we have used the one-dimensional scalar-profile conclusion of the rank dispatch: after nonzero scaling,
\[
 P=S/[(x-a)(x-b)],\quad
               S=K_6(x,1)+(1/b_s-49)L_7(x)
\tag{4}
\]
with \(K_6\) the ordinary degree-six endpoint kernel, and \(S\) the actual clean pencil. It has degree six or seven, hence \(P\) has degree four or five. All roots of \(S\) are simple and \(S(1)\ne0\), and \(P(a),P(b)\ne0\). The ordinary product makes the actual head zero at both weighted cleans and terminal.

The physical terminal representation is
\[
                  e_s=b_s S(\mathbf c)+u_s+hR_3(C),
                                 \quad u_s\in U,\ \deg R_3\le3.
\tag{5}
\]
The true unit step \(E_8=E_7+CE_7\) gives \(E_8=\mathcal P_8(\mathbf c)+U+h\mathcal P_4\). If \(\deg S=7\), applying \(C-I\) to (5) reduces degree eight, so \(E_8=\mathcal P_7(\mathbf c)+U+h\mathcal P_4\). If \(\deg S=6\) we retain the degree-eight scalar space; the polynomial \((x-1)S(\mathbf c)\) is itself in \(U+h\mathcal P_4\) by the same terminal relation. In both cases \(U+h\mathcal P_4\subset F_8\) genuinely by \(C^2F_6\subset F_8\).

Since the actual \(h\in F_4\), its entrywise square belongs to \(F_8\). Write it using that strip:
\[
                           h^{\odot2}=u+hQ_4(C)+M(\mathbf c),\qquad
                              u\in U,\quad\deg Q_4\le4.
\]
The scalar part itself is pure, so pairing with \(b\mathcal P_5\) and using true ordinary degree-thirteen quadrature shows it is orthogonal to \(\mathcal P_5\) on \([0,1]\). Thus \(M\in\operatorname{span}(L_6,L_7)\) when \(\deg S=7\), or \(M\in\operatorname{span}(L_6,L_7,L_8)\) when \(\deg S=6\). In either case \(M(a)=M(b)=0\) since all actual \(U,h\) values vanish at weighted cleans.

We evaluate this restriction explicitly. The standard endpoint Christoffel–Darboux formula is
\[
                       K_6(x,1)=\frac{7(L_7(x)-L_6(x))}{2(x-1)}.
\]
Put \(\kappa=1/b_s-49\). At every root \(t\) of \(S\), \(L_7(t)\ne0\) by coprimality of the consecutive weighted pencil, and
\[
                         L_6(t)/L_7(t)=1+2\kappa(t-1)/7 .
\]
If \(\deg S=7\), then \(\kappa\ne0\), so the distinct clean roots \(a,b\) give different ratios. Therefore \(M=0\). If \(\deg S=6\), then \(\kappa=0,\ S=K_6\), and \(L_6/L_7=1\) at both these roots. The ordinary Legendre recurrence gives \(L_8/L_7=(15/8)(2x-1)-7/8\) there. Thus \(M/L_7\) is affine on the \(S\)-roots; its two distinct zeros force zero \(L_8\) coefficient and leave only a multiple of \(L_6-L_7\). Equivalently \(M\) is a multiple of \((x-1)S\). This latter scalar relation is already in \(U+h\mathcal P_4\) by (5), so may also be absorbed in that strip. We can in particular take \(M=0\) in both degree allocations.

At every physical dirty label not supporting a nonliteral component of \(U\), the actual square then gives \(h_i^2=h_iQ_4(c_i)\). Multiply by \(L(c_i)^2\) and use (3) to obtain
\[
                              P^2-PLQ_4=0
\tag{6}
\]
at least at twelve distinct dirty labels: there are at least thirteen live numerical \(q\)-pools, and at most one clock carries a nonliteral invariant component because \(k\ge2,\dim U=3\). The degree in (6) is at most ten, so the polynomial vanishes identically. Cancel \(P\ne0\); hence \(P=LQ_4\). If \(L\) is constant the degree of \(P\) must be four, and (3) makes the physical dirty head a polynomial of degree four. Otherwise \(L\) is affine with root \(\rho\) among the simple roots of \(P\); write \(Z=P/L\) of degree at most four. On every dirty row off \(\rho\), \(h_i=Z(c_i)\) by (3).

In fact any case in which \(b_i h_i=b_i Z(c_i)\) at every physical dirty row is impossible (including the constant case \(Z=P/L\)). To see this, put
\[
                             G(x)=(1-x)(x-a)^2(x-b)^2 .
\]
Using the actual ordinary product of (3), the scalar test \(GZ\) has degree at most nine, paid by signed moments through eleven after multiplication by \(T_2\). Hence
\[
                  0=\sum_i b_i h_i G(c_i)Z(c_i)
                   =\sum_i b_iG(c_i)Z(c_i)^2
                   =\int_0^1G(x)Z(x)^2\,dx .
\tag{7}
\]
The central equality holds also on the weighted cleans and terminal because \(G\) vanishes at their labels, and on literal masks because their ordinary weights are zero. The last scalar degree is at most thirteen. The integral is strictly positive for the nonzero real polynomial \(Z\) (all clean factors are squared and \(1-x>0\) in the open interval). No sign of a raw \(b_i\) has been assumed.

## 2. The only possible nonpolynomial weighted pole is a physical triple with missing fifth refund

Suppose \(L\) is genuinely affine with root \(\rho\) as above. The true \(q\)-moments of \(h,h^{\odot2}\) (grades four and eight) compared with those of \(Z,Z^2\) give at the actual possible pole
\[
 \sum_{i:c_i=\rho}q_i h_i=Z(\rho)\sum_{i:c_i=\rho}q_i,\qquad
 \sum_{i:c_i=\rho}q_i h_i^2=Z(\rho)^2\sum_{i:c_i=\rho}q_i .
\tag{8}
\]
Only physically dirty coordinates contribute. Off the pole the profiles are identical. A singleton pole or two-row pole with nonzero total signed pool has \(h_i=Z(\rho)\) on every member: for two raw nonzero weights \(q_1,q_2\), subtract the square of the first moment from \((q_1+q_2)\) times the second, obtaining \(q_1q_2(h_1-h_2)^2=0\). Thus these cases fall under (7), as does an absent pole.

There are \(19-k-2=17-k\) physical dirties since the terminal and two nonterminal weighted cleans are nondirty. If \(k=3\), at most fourteen physical dirties carry at least thirteen distinct live \(q\)-pools. A duplicate with zero total pool would leave at most twelve nonzero pools; a triple likewise leaves at most twelve distinct labels. Thus all poles in \(k=3\) are covered by the preceding comparison and (7).

If \(k=2\), there are fifteen physical dirties and precisely one nonliteral invariant direction, supported on two ordinary-zero dirty coordinates at one clock. A two-row zero-total pole outside that pair would use two physical coordinates while leaving at most twelve distinct live labels among the remaining thirteen physical dirties, because the actual nonliteral pair at another clock uses two. This contradicts the live-pool count. If the two-row zero-total pole is precisely the nonliteral pair, both ordinary weights are zero there, so (7) still applies. There cannot be a fibre of four or more dirties, since fifteen physical rows and one such fibre leave at most twelve distinct labels. A triple must have nonzero total signed pool, or too few remaining live labels. It necessarily carries the whole single nonliteral direction (if there were a separate pair elsewhere, again at most twelve distinct labels), with exactly two ordinary-zero dirty members and one ordinary-weighted dirty member. These two ordinary-zero rows are precisely the support of the nonliteral \(q\)-kernel. All other dirty labels are physical singletons. There are exactly thirteen distinct numerical dirty labels, all with live total pools.

Thus the only possible weighted discrepancy not yet excluded is a pole triple at \(\rho\) with \(k=2\). Write \(q_1,q_2\) for the raw nonzero weights of its two ordinary-zero members, \(q_3\ne0,\ b_3\ne0\) for the weighted member, \(\alpha=q_1+q_2,\ \omega=\alpha+q_3\ne0\). The actual \(b h=qT_2\) product at the ordinary-zero members forces \(T_2(\rho)=0\), then \(h_3=0\). The local equations (8) read
\[
                    q_1 h_1+q_2 h_2=\omega Z(\rho),\qquad
                    q_1 h_1^2+q_2 h_2^2=\omega Z(\rho)^2,\quad h_3=0 .
\tag{9}
\]
In particular \(Z(\rho)\ne0\) by simplicity of the pencil roots.

If \(U\subset F_5\), its local \(q\)-kernel vector \(u\) on the pair has genuine grade five and \(h\) genuine grade four. The true grade-nine \(q\)-annihilation gives \(q\cdot(u\odot h)=0\). Because both entries of \(u\) and the raw weights are nonzero and \(q\cdot u=0\), this forces \(h_1=h_2=z_*\). Then (9) gives \(\alpha z_*=\omega Z(\rho)\ne0,\ \alpha z_*^2=\omega Z(\rho)^2\), so \(z_*=Z(\rho),\alpha=\omega\), impossible since \(q_3\ne0\). Thus the triple requires a missing invariant direction at grade five. By (2), this excludes \(f_5=5\), which would fill \(U+h\mathcal P_1\). So \(f_5=4\), and \(f_4=3\), with \(F_3=K\) the literal rank-two space and \(F_4=K+\mathbb Rh\), \(F_5=K+h\mathcal P_1\) genuinely. The missing dimension of \(U\) is just its local pole pair kernel.

By §5 of the rank dispatch, \(F_3=K,\ f_4=3\) forces an original physical zero row. Move it to first by the proved causal stage permutation, preserving every original rooted weight/profile and the rank flags. Then all true pure grades vanish at this literal first row, so \(F_7=G_7\) has no extra \(L_7\)-line. The terminal profile is the fixed \(xD,\ D=L_7'/56\), and with two cleans one is the literal origin and the other at a proper root \(r\) of \(D\): two distinct proper clean columns are impossible by the ordered proper-root primitive guard of [the exact regular clean restriction](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-fifth-rank-three-regular-clean-five-seven/README.md). With harmless normalizations of the true head and reflected factor, the profiles now are exactly
\[
                    P=D/(x-r),\qquad L=x-\rho,\qquad Z=P/L ,
\tag{10}
\]
where \(\rho,r\) are distinct proper \(D\)-roots. In particular \(r,\rho\ne0,1,\ P(0)P(r)P(1)\ne0\). The sole actual ordinary-weighted pole peer has zero head, with (9) otherwise unchanged up to scaling.

## 3. Actual pole chronology and the two physical clean column primitives

The genuine grade-six vector \((xP)(\mathbf c)-CL(C)h\) can have its literal \(K\)-entries cleared using \(K\subset F_6\). By the undivided physical \(Lh=P\), the resulting true vector \(v\in E_6\) is supported exactly at the proper clean \(i_*\) and terminal, with values
\[
                              v=rP(r)e_{i_*}+P(1)e_s .
\tag{11}
\]
Write \(K_1=J(xP), K_2=JK_1,\ Jp(x)=\int_0^x p(t)\,dt\). The actual first primitive has error in \(F_7=U+h\mathcal P_3\), which is zero at both weighted cleans. Thus the literal physical diagonal at the proper clean is
\[
                             \delta=K_1(r)/(rP(r))\ne0 .
\tag{12}
\]
The exact role guards of the cited regular clean proof prove nonzero \(K_1(r)\) and coprimality of \(K_1\) to the entire complementary quintic \(P\), for every actual proper \(r\).

The weighted pole peer from (9) must occur after the proper clean. Otherwise the causal \(Av\) there is zero, while its first primitive formula gives \(K_1(\rho)\ne0\) since both \(U\) (ordinary weight nonzero) and \(h\) vanish there. And both actual ordinary-zero physical members must precede the proper clean: if neither precedes it there is no tap from either, while if just one precedes it the actual \(Au\)-value at the proper clean is zero for their nonliteral pair kernel \(u\in U\) (since \(Au\in F_7\)). The later member's tap is zero by causality and both entries of \(u\) nonzero, forcing the earlier tap zero as well. In either case the actual grade-five vector
\[
                                  v_0=(xZ)(\mathbf c)-Ch
\]
has no contributing pole discrepancy to its primitive at the proper clean. Its literal mask entries make zero contribution since \(AK\subset F_4\) vanishes there. Its only possible remaining input values are \(rZ(r)\) at the proper clean and \(Z(1)\) at terminal, with no contribution at origin. Thus the actual scalar primitive, exact at this clean by the grade-six pure vanishing, would give \(\delta rZ(r)=J(xZ)(r)\). Comparing with (12), using \(P=(x-\rho)Z\), gives \(J[x(x-r)Z](r)=J[xD/(x-\rho)](r)=0\), contradicting the very same ordered proper-role guard with \(\rho\) as its clean role. This proves the strict physical split: both ordinary-zero pair members before \(r\), and the ordinary-weighted pole peer after \(r\).

Project causally along \(U\) with earliest pivots, projection \(\pi\), coordinate insertion \(E\), omitted projection \(Q=I-E\pi\), numerical \(T=\pi AE,\ \beta=\pi\mathbf1,\ g=\pi h\); normalize nonzero scalar bases to one. The literal origin is retained, zero row, clock zero, base one, zero head. The earlier physical member of the ordinary-zero pole pair is eliminated along its local \(q\)-kernel; the later actual member is retained, strictly before \(r\). Let \(h_{\rm om}\) denote the original head of the omitted member. If \(\alpha=0\), the retained pole has scalar base zero and nonzero head proportional to the first moment \(\omega Z(\rho)\). If \(\alpha\ne0\), its nonzero normalized scalar base is one and its head is the exact pooled mean
\[
                             g_\rho=\omega Z(\rho)/\alpha=k_*Z(\rho),
                                   \quad k_*\ne0,1.
\tag{13}
\]
Both original physical pair heads differ in this latter case: their variance numerator from (9) is
\(q_1 q_2(h_1-h_2)^2=-\omega q_3 Z(\rho)^2\ne0\). In particular the mean in (13) differs from \(h_{\rm om}\). The weighted pole peer is untouched and later, with head zero. Every other retained dirty label is a physical singleton, base one, normal head \(g=Z\).

The actual origin and terminal in (5) now give the fixed pure grade-eight strip
\(\pi F_8\subset g\mathcal P_4+\mathbb R\beta S_0,\ S_0=L_6+L_7\): scalar degree eight reduces by \((C-I)e_s=0\), scalar pure part is orthogonal to \(\mathcal P_5\) in degree at most seven, and vanishes at the literal origin. Thus from the two true physical primitives of (11) we have
\[
  \pi Av=\beta K_1+gQ_3,\qquad
              \pi A^2v=\beta K_H+gQ_4,\qquad
                 \deg Q_3\le3,\quad\deg Q_4\le4,
\tag{14}
\]
where
\[
              K_H=K_2-a_*S_0,\qquad
                 a_*=\frac{K_2(r)-K_1(r)^2/[rP(r)]}{S_0(r)} .
\]
The denominator guard \(S_0(r)\ne0\) is verbatim the cited exact proper-role proof. Its coefficient here is earned from the actual square of the proper clean diagonal at the supported vector (11), not left free. By causality both vectors in (14) vanish on all retained rows earlier than the proper clean; these are original \(A,A^2\) column images, not presumed powers of \(T\) applied to a smaller tableau.

Every normal earlier dirty is head-live, because \(g=Z=0\) would put its label at a complementary root of \(P\), contradicting its zero earlier first primitive \(\beta K_1=K_1\ne0\). The one retained pole is live-headed by (9),(13), even if its scalar base is zero. Hence all earlier retained dirty labels are distinct and live.

## 4. The actual clean row has exactly four or five dirty predecessors

The full scalar and marked laws in the causal projection, since \(U\subset F_6\), are
\[
                  T(\beta p)-\beta Jp\in g\mathcal P_3\quad(\deg p\le6),
                                  \qquad T(g\mathcal P_2)\subset g\mathcal P_3 .
\tag{15}
\]
All omitted corrections for these laws advance in \(F_7\); no full fifth refund is assumed. Let \(N\) be the actual number of retained dirty predecessors of the proper clean. They comprise the one earlier pole and \(m=N-1\) normal singletons; write \(V\) for the monic hull of the \(m\) normal labels \(t_i\). The only other retained predecessor is literal origin.

By (15), the zero-head proper clean row annihilates the three genuine marked powers \(g\mathcal P_2\). With \(N\le3\), distinct live heads would force all its dirty taps zero by Vandermonde, incompatible with its exact scalar primitives of \(x,x^2\) at \(r\ne0\). Thus \(N\ge4,\ m\ge3\). Its actual marked nullspace is represented by a polynomial \(S\) of degree at most \(N-4=m-3\), nonzero by the same scalar comparison:
\[
                     a_i g_i=\frac{S(t_i)}{L(t_i)V'(t_i)},\qquad
                             a_\rho g_\rho=\frac{S(\rho)}{V(\rho)} .
\tag{16}
\]
Here the selected full hull is \(L V\). The normal actual scalar taps are \(a_i=S(t_i)/[P(t_i)V'(t_i)]\) since \(g_i=Z(t_i)=P(t_i)/L(t_i)\). The earlier pole contributes scalar weight zero if head-only, otherwise its actual physical numerical tap \(a_\rho\) (base one). All normal predecessor labels are disjoint from \(P=0\) by the liveness just proved.

The actual scalar row at the clean is exact through degree six by (15). For \(p=P,xP\), the pole contribution is zero in either scalar role, and the normal sums vanish by barycentric numerators \(S,xS\) of degrees at most \(m-3,m-2\), respectively. Hence its literal origin tap and its diagonal are the fixed
\[
 a_o=[JP(r)-\delta P(r)]/P(0),\qquad
            \mathcal I(p)=Jp(r)-a_op(0)-\delta p(r),
                   \qquad \delta=K_1(r)/(rP(r)).
\]
Here \(\mathcal I\) is precisely the fixed scalar clean functional on \(\mathcal P_6\) from [the squarefree residual proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-fifth-rank-three-regular-clean-seven-exclusion/README.md). It annihilates \(P\mathcal P_1\). Define
\[
                          W(x)=\mathcal I_t[(P(t)-P(x))/(t-x)] ,
\]
so its weight at each complementary root \(\zeta\) is \(W(\zeta)/P'(\zeta)\).

For scalar \(\deg p\le6\), the normal tap sum is the sum of the simple residues at the normal roots of \(S p/(PV)\). Its numerator degree is at most \(m+3\), denominator \(m+5\), so there is no residue at infinity. Using the fixed five-root representation of \(\mathcal I\), and the separately paid pole scalar contribution, we obtain:
* If the earlier pole is head-only, there is no scalar weight there, and
  \(S+WV\equiv0\pmod P\).
* If it is base-live, the same relation holds at the four roots of \(Z\). At \(\rho\), the actual added scalar tap is \(S(\rho)/(k_*Z(\rho)V(\rho))\) from (13),(16). Since \(P'(\rho)=Z(\rho)\), adding this to the negative normal residue gives \(W(\rho)V(\rho)=(1/k_*-1)S(\rho)\).

These are exact residue identities using only the real scalar degree-six row and its actual support.

Use next (14), zero through every preceding retained dirty. If the pole is head-only those zeros give \(Q_3(\rho)=Q_4(\rho)=0\); divide the multipliers by \(L\). At the normal nodes we obtain
\[
                   K_1+P\widetilde Q_2=V A_*,
                           \qquad K_H+P\widetilde Q_3=V B_* .
\]
If the pole is base-live, the corresponding normal factorizations are instead
\[
                         K_1+ZQ_3=V A_*,
                             \qquad K_H+ZQ_4=V B_* .
\]
In both cases \(\deg A_*\le7-m,\deg B_*\le8-m\), and \(A_*\ne0\) by coprimality of \(K_1\) to \(P\), evaluating at a root of the respective fixed denominator. If \(m\) exceeds the polynomial degree, the first nonzero factorization is already impossible.

In the head-only case multiply \(S+WV=0\) modulo \(P\) by each factor, obtaining \(SA_*+WK_1=SB_*+WK_H=0\) modulo \(P\). In the base-live case these follow at the four roots of \(Z\) in the same way. At \(\rho\), its actual zero outputs in (14) with \(g_\rho=k_*Z(\rho)\) imply
\[
                    V A_*=(1-1/k_*)K_1,\qquad
                      V B_*=(1-1/k_*)K_H
                                    \quad\text{at }\rho .
\]
Combine with the separately earned \(WV=(1/k_*-1)S\) there, using \(V(\rho)\ne0\), to repay the same two identities at the fifth complementary root. This explicitly treats the actual base-live pole as anomalous, not normal.

The products \(SA_*,SB_*\) have degree at most four and five, respectively, so in both cases
\[
 \begin{gathered}
     SA_*=\mathcal Z,\quad SB_*=\mathcal B+\gamma P,\qquad
         \mathcal Z=-\operatorname{rem}_P(WK_1),\quad
                      \mathcal B=-\operatorname{rem}_P(WK_H).
 \end{gathered}
\tag{17}
\]
The previous exact arithmetic proves that this same fixed \(\mathcal Z\) has degree four, is squarefree and coprime to \(P\), and the resultant \(\operatorname{Res}_x(\mathcal Z,\mathcal B+yP)\) is squarefree of degree four in \(y\) for every proper role \(r\). All constants in it have been re-earned in (10)–(16); it is not an assumption about rank-two head degrees. If \(\deg S\ge2\), two distinct roots of the fixed quartic would make the resultant have a repeated root at \(y=\gamma\), impossible. Thus \(\deg S\le1,\ \deg A_*\ge3\). The bound \(\deg A_*\le7-m\) gives \(m\le4\).

Consequently the proper clean has exactly \(N=4\) or \(5\) distinct live earlier retained dirty rows.

## 5. If five dirties precede the clean, their fifth cannot be explicit

Suppose \(N=5\), and let their distinct clocks be \(t_1,\ldots,t_5\) in actual retained order, last \(d_*=t_5\). Put \(V_5=(x-d_*)V_4\) for their full hull (this includes the one retained pole, with its actual base which may be zero), and
\[
                  n_k=\sum_{i=1}^5\frac{\beta_i t_i^{k+1}}{g_iV_5'(t_i)}.
\]
The five-node barycentric functional \(\ell_5(w)=\sum_i w_i/[g_iV_5'(t_i)]\) annihilates \(g\mathcal P_3\). If their actual fifth diagonal were zero, \(\ell_5 T\) is supported only on earlier four dirties and origin by causality. Its dirty restriction annihilates \(g\mathcal P_2\) by (15), hence is a multiple \(\vartheta\ell_4\). Apply the full scalar law of (15) to \(x^k,\ 1\le k\le6\), using the hull derivative relation on the earlier four labels. It gives
\[
                    n_k/(k+1)=\vartheta(n_k-d_* n_{k-1}).
\tag{18}
\]
The proper-clean row's \(S\) in (16) is now affine, say \(A+B x\). Testing its genuine scalar rule on \(x^{k+1},\ 0\le k\le5\), gives
\[
                     A n_k+B n_{k+1}=r^{k+2}/(k+2)-\delta r^{k+1}.
\tag{19}
\]
This includes the possible base-zero pole correctly through \(\beta_i\); no scalar tap is imputed to that row.

Equations (18),(19) are exactly the elementary affine-reweight obstruction of §5 of the [forward rank-one completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-one-complete/README.md). That algebra uses precisely the six scalar moment indices, \(r,\delta\ne0\), and no cardinality or sign premise on the moment sequence. For clarity, if \(\vartheta=0\), \(n_1,\ldots,n_6=0\) contradict (19) at indices \(1,\ldots,5\). Otherwise scale by \(r\), put \(s=1/\vartheta,\ z=d_*/r,\ q_*=\delta/r\), \(u_0=A/r^2,\ u_1=B/r\). With \(F(u)=(u_0+z u_1)u-u_0s\), the two recurrences give
\[
 (u+1-s)(1-q_*(u+1))F(u)=z(u+1)(1-q_*u)F(u+1).
\]
This holds as a polynomial identity (degree at most three, at least four of the five indices \(u=2,\ldots,6\) after excluding the single possible resonance \(u=s\)). The affine \(F\) is not identically zero, by the six nonidentical right sides of (19) after multiplication by \(u-s\). Leading coefficients force \(z=1\), since \(q_*\ne0\). If \(F\) has degree one, the root sums force \(s=0\); if it is constant, root sums give \(s=1\) and products give \(1/q_*=0\). Both are contradictions. Thus the actual fifth dirty row preceding the proper clean cannot be explicit.

## 6. Two actual compensated scalar directions are incompatible

Use the seven-dimensional parameter space \(p\in x\mathcal P_4,\ A_1\in\mathcal P_1\), with original true grade-five lifts \(p(\mathbf c)+h A_1(C)\) since \(h,Ch\in F_5\). Impose the actual omitted-pole evaluation cut
\[
                              p(\rho)+h_{\rm om} A_1(\rho)=0,
\tag{20}
\]
where \(h_{\rm om}\) is the original head value of the earlier omitted physical pair member. This is sufficient for the omitted component to lie in \(K\subset F_5\): the only nonliteral omitted direction is the pole pair kernel, recovered from the actual value at its earliest pivot, and that value vanishes by (20). We need not assume this is the only possible cut that lowers the primitive degree.

Its retained input \(Y=\beta p+g A_1(C)\) therefore has the true full degree-five primitive form
\[
                                TY-\beta Jp\in g\mathcal P_2 ,
\]
since the omitted correction advances from \(K\subset F_5\) into \(F_6\). Its actual clocked primitive and second primitive have errors in \(g\mathcal P_3\) by the genuine full laws (15). Thus
\[
                                 (CT-TC-T^2)Y\in g\mathcal P_3 .
\tag{21}
\]

In addition to (20), impose that \(Y\) vanish at the first four retained dirty rows before the clean (they exist by §4). These at most five homogeneous linear constraints leave a subspace of compensated parameters of dimension at least two. Its scalar projection onto \(p\) is injective: if \(p=0\), at least three of these four distinct dirty clocks are normal live-headed rows, so their zero inputs force the affine \(A_1=0\). The literal origin input is also zero. Actual causality makes (21) vanish at all four first live heads, so its polynomial multiplier of degree at most three is identically zero. If \(N=5\) and \(Y\) were nonzero at the fifth dirty, this would be its first nonzero retained input, and its literal zero commutator would require its diagonal zero. Section 5 excluded exactly that. Thus **every** compensated pair in this at-least-two-dimensional space matches zero at all \(N\) earlier dirty rows in either possible count.

These matches include the actual retained pole. If it is head-only, its nonzero head and zero input give \(A_1(\rho)=0\), then (20) gives \(p(\rho)=0\). If base-live, its matching equation is \(p(\rho)+g_\rho A_1(\rho)=0\). As proved in (13), \(g_\rho\ne h_{\rm om}\), so subtraction from (20) forces both \(A_1(\rho)=p(\rho)=0\). Thus in either role
\[
                                    p(\rho)=0 .
\tag{22}
\]
This uses the true omitted and retained physical roles, not an evaluation at an arbitrarily selected dirty node.

At the subsequent actual proper clean, the head is zero, scalar base one, and its diagonal \(\delta\ne0\) was earned in (12). Its first-current commutator (21) is \(-\delta^2 p(r)\); hence \(p(r)=0\). All inputs and actual primitive outputs are now zero there, and the full first and clocked scalar laws at a zero head give \(Jp(r)=J(xp)(r)=0\). In particular \(H=J^2p=xJp-J(xp)\) has triple roots at zero and \(r\), by \(p(0)=p(r)=0,\ H'=Jp,\ H''=p\). Its degree is at most seven. The injective scalar projection above and injectivity of double integration therefore give a subspace of dimension at least two of such \(H\). Write
\[
                           H=B(x)^3(a_0+a_1 x),\qquad B=x(x-r).
\]
This ambient space has dimension two. But (22) imposes \(H''(\rho)=0\), a nontrivial linear condition on it. Indeed \(B(\rho)\ne0\), since \(\rho\) is a distinct proper complementary root. If both \((B^3)''(\rho)\) and \((xB^3)''(\rho)\) were zero, the identity \((xB^3)''=x(B^3)''+2(B^3)'\) would make \(B'(\rho)=0\), while \((B^3)''=6B(B')^2+6B^2\) is then nonzero there. Therefore its constrained subspace has dimension at most one. Contradiction.

This excludes the last exceptional pole triple with the genuinely missing fifth invariant direction. Together with the polynomial weighted-head positivity test, it closes every moving-fourth two-clean rank-three non-\(C(2)\) live chart.

## Replay and scope

All new statements are exact real grade, ordinary positivity, physical pool/cut, causal and polynomial residue arguments. We pin the initial non-\(C(2)\) rank dispatch, fixed proper-role primitives and squarefree residue arithmetic, and elementary affine reweight obstruction. No new arithmetic implementation, standalone Lean whole-tableau theorem or unrestricted stage lower bound is asserted. The invariant \(F_4=U\) two-clean case remains separate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
