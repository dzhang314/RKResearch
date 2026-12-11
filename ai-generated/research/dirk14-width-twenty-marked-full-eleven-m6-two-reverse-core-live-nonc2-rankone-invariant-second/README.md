# M6-double, two reverse cores: complete non-C(2) rank-one invariant second

**Scoped theorem.** In the actual real ordinary lower triangular twenty-stage order-fourteen tuple \((13,15,17,18,19,20)\), with two reverse invariant directions, live numerical \(q\)-pools, failure of \(C(2)\), and \(z=\dim U_f=1\), the remaining \(F_2=U_f\) case is impossible. Combined with the [moving second exclusion](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-live-nonc2-moving-second-complete/README.md), this excludes every non-\(C(2)\) case of forward invariant rank at most one. Rank two remains separate; there is no unrestricted stage-count increase.

## 1. A cubic clean contrast with no missing local fibre

Use the [live profile](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-live-profile-dispatch/README.md) and [ordinary-invisible census](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-live-rankthree-origin-dispatch/README.md). At rank one the actual ordinary head product lies in \(U_r\), and a zero root of \(H_s\) is already impossible. Thus \(H_s\) has degree seven and seven distinct real roots, all nonzero, with \(H_s(1)=1\). Their eight-node grid including one carries all the nonzero ordinary pools. There are exactly \(10-z=9\) live head-pool labels, one residual direction at each head label, one clean direction at each grid label, and no others. The true local trace is \(\mathcal V_x=(U_r|_x)^\perp=\operatorname{span}(1_x,U_f|_x,h_x)\).

Failure of \(C(2)\) gives \(f_3\ge2\), so \(F_2=U_f\) forces a genuine moving \(f\in F_3\):
\[
                       f=u+hR(C),\quad u\in U_f,\quad
                           0\ne R\in\mathcal P_1 .
\]
Pairing its actual grade with the original ordinary row and genuine grade-four signed row gives
\[
                       b\odot f\in M_3\subset U_r,\qquad
                  q\odot f=v+qP(C)\in M_7^0,\quad
                         v\in U_r,\quad \deg P\le3 .
\tag{1}
\]
The actual local signed pools obey \(R H^*=P Q\). Their transforms, as in §1 of the moving-second proof (and using the zero signed moments through nine and zero head moments through seven), give
\[
                              H_s R+SP=0 .
\tag{2}
\]
All polynomial parts vanish in these transforms. In particular \(P\ne0\). Also every localized \(u'\in U_f=F_2\) has \(b\odot u'=0\), and \(q\odot u'\in M_6=U_r+q\mathcal P_2\). This last vector is localized, so its head coefficient is identically zero: it vanishes at the at least eight other supported head labels by local orthogonal support comparison. Hence \(q\odot U_f|_x\subset U_r|_x\).

At a clock where \(R(x)\ne0\), the local \(E_3\)-trace is already full \(\mathcal V_x\) because \(U_f=F_2\) and the true \(f\) exposes \(h\) there. Multiplication by \(f\) preserves the local \(U_r\): for \(r\in U_r|_x\), \(r\odot f\) annihilates \(E_4\), is localized, and therefore annihilates that full local trace. It preserves \(\mathcal V_x\) by symmetry. For \(u'\in U_f|_x\), the product \(u'f\) has zero \(U_r\)-pairing by this preservation, zero \(q\)-pairing by (1), and zero ordinary product since \(b u'=0\). The original local criterion thus places it in \(U_f\).

Consequently at these clocks the actual diagonal multiplication by \(f\) descends to the local residual quotient. The clean-contrast argument of §2 of the moving-second proof applies: its induced operator is lower triangular under causal bilateral maps, with ordinary and signed covectors as left eigenvectors of eigenvalues zero and \(P(x)\). At a shared fibre they are independent, and the two-eigenvalue case is causally diagonalized. Its zero eigenaxis has head zero by ordinary invisibility; the contrast \(P(x)\beta-Qf\) vanishes on the other eigenaxis. If the eigenvalues coincide at zero the contrast is zero there. Singletons are treated in the same way.

At a remaining clock \(R(x)=0\) we do **not** assume multiplication preserves the missing local directions. The actual component \(f|_x=u|_x\) is in \(U_f\), and its product with \(q\) is in \(U_r\) by the localized second-grade fact above. Thus (1) gives \(P(x)=0\) whenever the head pool is live there (the local \(q\) is then not in \(U_r\)). The projected contrast is zero on that entire fibre. If the head pool is not live, any retained coordinate is a clean head-dead axis. This covers every clock without an unearned full trace at a root of \(R\).

The actual numerical contrast \(\Theta=P(C)\beta-Qf\), after the causal diagonalizing shears only where needed, is therefore supported on clean base-live head-dead coordinates. It has nonzero proper support by the local ordinary pairing \(P(x)[b]_x\) (the \(b f\) pool is zero by (1)); seven proper grid labels cannot all be roots of the nonzero polynomial of degree at most three. Its first nonzero retained row has nonzero clock \(a\), is before the literal terminal, and has \(P(a)\ne0\), \(H_s(a)=0\).

## 2. Three true primitive moments

All omitted forward advances are in \(F_3\) because \(U_f=F_2\). The numerical commutator \(CT-TC-T^2\) on \(\Theta\) has error in the image of \(F_5\): its first primitive is the scalar primitive of \(P\) plus a projected true \(F_4\) vector (the omitted advance was in \(F_3\)); the clocked input and second primitive use true \(F_5\), with the same lower omitted correction. Their scalar terms cancel by \(xJP-J(xP)=J^2P\). At the first contrast row the pure image is zero because its head is zero. The commutator there equals minus the square of the diagonal times its nonzero input. Thus that actual diagonal is zero.

For \(k=0,1,2\) the input \(C^k\Theta\) has scalar and pure grade at most five. Its true primitive error lies in \(F_6\), and the omitted advance is lower. At the first contrast row its output and its pure error vanish, with nonzero scalar base. It follows that
\[
                      \int_0^a x^kP(x)\,dx=0,\qquad k=0,1,2 .
\tag{3}
\]
If \(\deg P\le2\), taking their combination by \(P\)'s coefficients makes the strictly nonzero integral of \(P^2\) vanish. Hence \(\deg P=3\). Scaling by the nonzero clock \(a\), the unique degree-three polynomial up to scale orthogonal to \(1,y,y^2\) on \([0,1]\) is the shifted Legendre cubic
\[
                          L_3(y)=20y^3-30y^2+12y-1 .
\tag{4}
\]
Existence is immediate by the displayed moments, and uniqueness up to scale follows by the positive Gram on quadratics. Thus the scaled polynomial \(P(a y)\) is a nonzero multiple of \(L_3(y)\).

## 3. Exact moving-pencil divisor gate

The genuine terminal polynomial belongs to the degree-seven weighted-orthogonal pencil under \((1-x)dx\), since it is orthogonal to \(\mathcal P_5\). Put
\[
 K_6=(L_6-L_7)/(1-x),\qquad K_7=(L_7-L_8)/(1-x).
\]
These span that pencil: each has the stated degree and required weighted orthogonality, and the space has dimension two by the positive Gram. The two have no common root, as consecutive orthogonal polynomials for the positive measure (or by the exact rational gcd), so at the root \(a\) of this degree-seven member \(K_6(a)\ne0\). The member is proportional to \(K_6(a)K_7(x)-K_7(a)K_6(x)\).

From (2) the polynomial \(P/\gcd(P,R)\) divides \(H_s\), with degree at least two because \(P\) is cubic and \(R\) affine at most. Since \(P(a)\ne0\), this same divisor divides
\[
                 R_a(x)=
                  \frac{K_6(a)K_7(x)-K_7(a)K_6(x)}{x-a}.
\]
Hence the exact scaled quotient \(R_a(a y)\) would share a divisor of degree at least two with \(L_3(y)\), for the actual real \(a\ne0\).

The attached replay excludes this for any nonzero \(a\), without specializing the unknown to a finite field. Form the remainder of \(R_a(a y)\) modulo the cubic (4), with coefficients polynomials in \(a\), and its three-dimensional multiplication matrix in the quotient. A gcd of degree at least two would make that matrix rank at most one. The exact rational polynomial gcd of its nine two-by-two minors is one. The independent direct mode instead writes the remainder \(A y^2+B y+C\). The gcd of its three coefficients is one, so a two-degree common divisor first requires \(A\ne0\). For the monic cubic with coefficients \(\ell_2=-3/2,\ell_1=3/5,\ell_0=-1/20\), its quadratic divisor equations after clearing the guarded \(A\) are
\[
 \ell_1 A^2-AC-(\ell_2 A-B)B=0,\qquad
 \ell_0 A^2-(\ell_2 A-B)C=0 .
\]
Their exact rational gcd is \(a\), which is nonzero at the actual clock. Both modes therefore exclude the necessary divisor. This contradicts (3) and completes rank one.

No higher-grade forward scalar correction, raw stage-weight sign, or whole-tableau Lean theorem was used. The new arithmetic is a small univariate rational polynomial gate.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
