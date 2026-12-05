# The last non-C(2) live13 chart has an exact explicit four-clean submatrix

**Scoped necessary conditions.** Work in the original real ordinary width-20 order-fourteen lower triangular nonterminal rank window \(b_s\ne0,c_s\ne1,(e_6,e_7,e_{11})=(13,15,19)\). Consider the final surviving non-\(C(2)\), thirteen-live-label configuration of the [four-clean reductions](../dirk14-width-twenty-nonterminal-live-thirteen-four-clean-reductions/README.md) and [five-clean exclusion](../dirk14-width-twenty-nonterminal-live-thirteen-five-clean-exclusion/README.md): three literal joint-zero ghosts \(K\), four distinct weighted clean rows, thirteen singleton dirty rows, and
\[
 \begin{split}
 F_4&=K+\mathbb R w,\quad F_5=K+w\mathcal P_1,\quad
 F_6=K+w\mathcal P_2,\\
 G&=F_6+CF_6=K+w\mathcal P_3,\qquad
 F_7=G+\mathbb R L_7(\mathbf c).
 \end{split}
\tag{1}
\]
The actual head \(w\) has \(w_i=P_4(c_i)\) on dirties, \(w_i=0\) on weighted cleans, with \(\deg P_4\le4\) and \(b\odot w=dQ_2(C)\), \(\deg Q_2\le2\). It can be cleared on the literal masks. Its nonzero quartic contrast is supported on all four clean labels. Let \(S_4\) be their hull; the earlier proof has earned a genuine scalar mesh \(S=P_4 S_4\) up to nonzero scale, orthogonal to \(\mathcal P_5\).

We show:
* All four clean labels are non-Gaussian, i.e. \(L_7(c_i)\ne0\), and the numbers \(L_6(c_i)/L_7(c_i)\) and \(1/L_7(c_i)^2\) each lie on an affine polynomial in their four clocks.
* The **actual principal clean submatrix** is strictly lower triangular, and if \(i>j\) in original forward physical order, its entry is exactly
\[
                     A_{ij}
                  =-\,b_j\frac{(L_7(c_i)-L_7(c_j))^2}
                              {2L_7(c_i)L_7(c_j)}
            \qquad(i,j\text{ weighted clean}).
\tag{2}
\]
* If the complementary polynomial has \(P_4(0)\ne0\) and no clean origin, the first zero-head exterior row is a weighted clean, after exactly three or four distinct active dirty rows; its true diagonal is zero. With exactly three predecessors that dirty triple is the fixed Gauss-3 rule scaled to that first clean clock. Five initial active dirty rows are impossible.

These are new necessary conditions, not a full exclusion. In particular the two affine fits and the unanchored mesh may impose further exact algebraic restrictions that are not resolved here.

## 1. The actual grade-eight scalar loss and the non-Gaussian clean labels

Use the true cyclic bands, original \(D_1=0\), and pure rank data of the [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md). All weighted clean values of \(G\) vanish, as \(bF_6\subset d\mathcal P_4\). If every clean label were Gaussian, \(F_7\) itself would vanish at them by (1). Then the actual grade-four clean-supported scalar contrast \(v=P_4(\mathbf c)-w-k\), where \(k\in K\) clears all three literal mask values, would give the universal forward \(3+2\) quartic contradiction on its first two proper clean pivots, exactly as in §5 of the four-clean reduction. Thus at least one clean label is non-Gaussian.

The true signed product \(b\odot L_7(\mathbf c)\) belongs to \(M_7=\operatorname{Ann}E_6\) by the grade-\((7,6)\) pairing. Since it is nonzero at a clean row, it spans with \(d\mathcal P_5(C)\) the actual \(M_7\):
\[
                      M_7=d\mathcal P_5(C)+\mathbb R(b\odot L_7(\mathbf c)).
\tag{3}
\]
In particular if a clean row has \(L_7(c_i)=0\), then its individual axis belongs to \(E_6\), and every true \(F_7\) vector vanishes there. Its scalar profile in \(E_6\) is the Gaussian cardinal for the true degree-six ordinary Gram (pair its axis against all degree-six scalar polynomials); the pure remainder vanishes at that clean row. If there were two distinct such Gaussian clean labels, the actual cross taps between their two \(E_6\) axes would be the two nonzero Gaussian-cardinal primitives, since the true pure remainders belong to \(F_7\) and vanish there. This contradicts lower triangularity by the inherited 42-role exact Gauss norm. Hence at most one clean label is Gaussian.

The actual \(Z_8=G+CG=K+w\mathcal P_4\) has rank eight in \(F_8\) and is zero on every clean. Also \(L_7(\mathbf c),C L_7(\mathbf c)\in F_8\) are independent modulo \(Z_8\): at at least three distinct non-Gaussian clean labels their two values are \(l_i=L_7(c_i)\) and \(c_i l_i\), independent. Hence \(f_8\ge10\). Since \(E_8\) has rank sixteen and its scalar \(\mathcal P_8(\mathbf c)\) rank nine (thirteen distinct dirty labels suffice), the intersection with \(F_8\) has rank at least three. The pure grade-eight scalar pairing makes any polynomial in that intersection orthogonal to \(\mathcal P_5\). This gives dimension at most three (the span of shifted \(L_6,L_7,L_8\)) by the ordinary positive Gram and injectivity of evaluations. Therefore
\[
     f_8=10,\qquad F_8=Z_8+L_7(\mathbf c)\mathcal P_1(C),\qquad
                          L_6(\mathbf c)\in F_8 .
\tag{4}
\]
At any supposed Gaussian clean, the right hand side in (4) vanishes, whereas \(L_6(c_i)\ne0\) by coprimality of consecutive Legendre polynomials. Thus all four clean labels are non-Gaussian. Let \(l_i=L_7(c_i)\) at these rows; all four \(l_i\ne0\).

Evaluating the actual \(L_6\)-representation in (4) at the clean rows gives \(L_6(c_i)/l_i\) equal to a common affine polynomial \(A_1(c_i)\). On the thirteen dirty rows it gives
\[
                    L_6=P_4 R_4+L_7 A_1
\]
as a polynomial identity, since all comparison degrees are at most eight. At each clean label \(P_4\ne0\), so \(R_4\) vanishes at all four and must be a nonzero multiple of \(S_4\). This identifies the actual unanchored scalar mesh equivalently as
\[
                         L_6-A_1L_7=\kappa P_4 S_4,\qquad \kappa\ne0 .
\tag{5}
\]
No endpoint root of this mesh is presumed.

## 2. Four literal clean diagonals and the exact symmetric defect

Continue to use the actual forward weight contrast \(v=P_4(\mathbf c)-w-k\) with \(k\in K\) clearing the mask. Its support consists precisely of the four clean rows, all entries nonzero, its scalar profile \(P_4\) and grade at most four. At its first nonzero physical pivot, the genuine commutator \(CA-AC-A^2\) is in \(F_6\) (the scalar cancellation \(xJ-Jx=J^2\)). Its literal value is \(-a_{ii}^2v_i\), hence zero by the pure silence on cleans. This makes the first clean diagonal zero. Let its clock be \(a\). At the second clean pivot of \((C-aI)v\), its genuine grade-seven commutator belongs to \(F_7\). The input is zero through the first clean, so the commutator is zero there as well. Its extra \(L_7\)-coefficient in (1) must vanish because \(l_a\ne0\) and \(G\) vanishes at cleans. Thus the second pivot also has zero actual diagonal. This uses no assumption about whether either clock itself is zero.

Do the corresponding argument on the true reflected signed contrast \(\theta=bP_4(C)-dQ_2(C)\), supported on the same four clean rows, with reversed transpose \(N\) and diagonal \(Y=I-C\) in reversed chronology. Its first nonzero pivot has commutator in \(M_6=d\mathcal P_4\), zero there; this makes the last forward clean diagonal zero. For the next distinct reflected pivot, multiply by the reflected clock minus the first reflected label. Its commutator lies in \(M_7\), and vanishes at the earlier first reflected clean by actual zero input prefix. The extra \(b L_7(\mathbf c)\)-coefficient in (3) must vanish because it is nonzero on that clean, leaving the cyclic part and refunding this next diagonal. All four original clean diagonals are therefore zero.

Let \(T_{\rm cl}\) be the actual principal \(4\times4\) submatrix on the clean rows in original forward order, and \(b_{\rm cl}\) their ordinary weight column, \(B=\operatorname{diag}(b_{\rm cl})\). This is now strictly lower triangular. Its symmetric defect is
\[
              M=B T_{\rm cl}+T_{\rm cl}^{\mathsf T}B
                                         -b_{\rm cl}b_{\rm cl}^{\mathsf T}.
\tag{6}
\]
The literal clean coordinate span intersects \(E_6\) in exactly the hyperplane
\[
                       H=\ker z^{\mathsf T},\quad z_i=b_i l_i,
\]
by (3). For any two such actual supported inputs \(x,y\in E_6\) with their scalar profiles \(f,g\) of degree at most six, the genuine degree-\((6,7)\) pairing and integration by parts give
\[
 b^{\mathsf T}(x\odot Ay+y\odot Ax)
       =\int_0^1(f Jg+g Jf)
       =\Big(\int_0^1 f\Big)\Big(\int_0^1g\Big)
       =(b^{\mathsf T}x)(b^{\mathsf T}y).
\]
All degree budgets are at most thirteen. Since \(x,y\) are supported on the true clean rows, this is precisely \(x^{\mathsf T}M y=0\) on \(H\times H\). Thus \(M=z r^{\mathsf T}+ r z^{\mathsf T}\) for a covector \(r\) (any symmetric bilinear form zero on the hyperplane in both arguments has this form, for example split the space using a vector where \(z^{\mathsf T}=1\)). Its diagonal entries are \(-b_i^2\) by the four strict diagonal zeros. Since \(z_i=b_i l_i\ne0\), they fix every \(r_i=-b_i/(2l_i)\). Consequently
\[
                       M_{ij}=-\frac{b_i b_j}{2}
                                   \left(\frac{l_i}{l_j}+\frac{l_j}{l_i}\right).
\tag{7}
\]
For \(i>j\) in actual physical order, the strict triangular \(T_{\rm cl}\) in (6) gives (2) immediately. No individual weight sign is needed.

## 3. A second affine fit from the stronger grade-\((5,7)\) pairing

The actual clean-supported inputs \(v\) and \(Cv\) belong to \(E_4,E_5\) respectively. The same symmetric defect identity holds with one such input and any actual individual clean axis (in \(E_7\)), because the total grade with one extension is still at most \(5+7+1=13\). Therefore both corresponding clean evaluation columns \( (P_4(c_i))_i\), \( (c_i P_4(c_i))_i\) lie in the kernel of \(M\) on the full four-dimensional clean space. They also lie in \(H\), so using \(M=z r^{\mathsf T}+r z^{\mathsf T}\) and \(z\ne0\) yields
\[
         \sum_{\rm clean}\frac{b_i P_4(c_i)}{l_i}c_i^j=0
                                     \qquad(j=0,1).
\tag{8}
\]

Independently all three actual supported inputs \(v,Cv,C^2v\) are in \(E_6\), so by (3)
\[
                 \sum_{\rm clean} b_i l_i P_4(c_i)c_i^j=0
                                     \qquad(j=0,1,2).
\]
On four distinct labels this barycentric nullspace has dimension one; the Lagrange leading-coefficient identity gives
\[
                  b_i l_i P_4(c_i)=\frac{\kappa_1}{S_4'(c_i)},
                                       \quad\kappa_1\ne0 .
\tag{9}
\]
Substituting (9) in (8) yields
\[
             \sum_{\rm clean}\frac{1}{l_i^2 S_4'(c_i)}=0,\qquad
             \sum_{\rm clean}\frac{c_i}{l_i^2 S_4'(c_i)}=0 .
\tag{10}
\]
These two divided-difference equations mean exactly that the unique cubic-at-most interpolation polynomial taking the values \(1/l_i^2\) at the four clean labels has degree at most one. Indeed the first sum is its degree-three coefficient, and after that vanishes the second sum is its degree-two coefficient (reading the leading coefficient of its clock multiple). Thus there is a common affine \(R_1\) with
\[
                          1/L_7(c_i)^2=R_1(c_i)>0
                                    \quad\text{on all four clean labels}.
\tag{11}
\]
Together with (5) this is an additional real four-point restriction on the unanchored two-parameter Legendre mesh. Equations (2), (5), (11) are exact pointwise constraints on actual physical cleaners, not approximations or assumptions about weighted averages.

## 4. A separate causal prefix reduction without an endpoint

Suppose for this section that \(P_4(0)\ne0\) and there is no weighted clean at clock zero. On the actual principal exterior array \(T\) (deleting the three literal mask rows, not just the clean array of §2), write \(w\) for its exterior head, equal to \(P_4(c_i)\) on dirties and zero on cleans. Call an exterior row active if its head value is nonzero. They are dirty singleton rows, and their labels are distinct. A zero-clock exterior, if present, is active.

By the true bands (1), \(AK\subset F_5\) and correction of any omitted scalar mask input gives the exact principal laws
\[
 \begin{array}{ll}
 Tp-Jp\in w\mathcal P_1,&\deg p\le4,\\
 Tp-Jp\in w\mathcal P_2,&\deg p\le5,\\
 Tw\in w\mathcal P_1,\quad T(Cw)\in w\mathcal P_2 .
 \end{array}
\tag{12}
\]
These use \(w\) cleared on the original literal masks. The principal commutator \(CT-TC-T^2\) maps scalar degree-\(\le4\) inputs and \(w\) itself into \(w\mathcal P_2\), by expansion with \(xJ-Jx=J^2\) and (12); it is a statement about this linear principal array.

### Five initial active dirty rows are impossible

If the first five physical exterior rows were active, write their distinct labels as \(z_1,\ldots,z_5\). Scalar inputs \(\prod_{j<i}(X-z_j)\), \(i=4,5\), of degree at most four first pivot at the stated row, with nonzero pivot. Their commutator has zero values on the preceding at least three distinct nonzero-head labels, hence zero quadratic multiplier everywhere. This makes both fourth and fifth actual diagonals zero. Applying the fourth pivot's zero commutator at the fifth shows \((z_5-z_4)T_{54}=0\) (both are explicit and the earlier inputs vanish), so \(T_{54}=0\). Thus rows four and five use only the same first three physical predecessors.

Consider the pairs \(p\in X\mathcal P_3,\ q\in\mathcal P_1\) with \(p(z_i)+w_i q(z_i)=0\) at those first three active rows. They have dimension at least three and inject into \(p\) (an affine \(q\) cannot vanish at three distinct nonzero-head labels). The actual mixed input \(p+wq\) has zero \(T\)-output through all five rows by the common-predecessor property. By (12) its primitive evaluations on these five labels lie in the three-dimensional evaluation space of \(P_4\mathcal P_2\). The map \(p\mapsto(Jp(z_i))_{i=1}^5\) is injective: a degree-at-most-five primitive with a double origin root cannot vanish at five distinct labels, even when one is zero. Consequently its image fills the entire three-dimensional space. In particular both \(P_4\) and \(xP_4\), of degrees at most four and five, can be matched on the five labels by primitives with double root zero. Their differences from those primitives must be scalar multiples of the common degree-five nodal hull. This would put their value/derivative pairs at zero into the same one-dimensional span, whereas \((P_4(0),P_4'(0))\) and \((0,P_4(0))\) are independent. This contradicts the scoped \(P_4(0)\ne0\).

### The earliest zero-head row is already a genuine clean nonroot

Let the first physical zero-head row have clock \(u\). It is nonzero by the scope in §4. At most four active dirty rows precede it by the preceding proof. At least three precede it: the two actual marks \(Tw,T(Cw)\) vanish there, and on at most two earlier distinct active labels their marked Vandermonde would force every incoming tap zero. Its exact scalar primitives of \(x,x^2\) by (12) would then require diagonal \(u/2=u/3\), impossible.

There are genuine clean nonroots because all four actual clean labels have \(P_4\ne0\). The principal input \(P_4(\mathbf c)-w\) is supported precisely on those actual cleans. At its first nonzero pivot \(a\) its commutator by (12) is in \(w\mathcal P_2\), zero there; hence its actual diagonal is zero. The scalar primitives on it and its clock multiple, whose profiles have degree at most four and five, respectively, give \(JP_4(a)=J[xP_4](a)=0\) there. If a zero-head row \(u\) preceded this first actual clean, it would be a dirty root \(P_4(u)=0\). Since both actual contrast inputs are zero through that prefix, (12) would also give \(JP_4(u)=J[xP_4](u)=0\). But the polynomial \(J^2P_4=xJP_4-J[xP_4]\) has degree at most six, a double root at zero, a triple root at \(u\) (its second derivative equals \(P_4\)), and a double root at the distinct nonzero \(a\). These seven root multiplicities are impossible for nonzero \(P_4\). Thus the first zero-head row is already the first actual clean pivot, explicit and with exactly three or four preceding active dirty rows.

If there are exactly three, its row has only those three earlier exterior inputs and diagonal zero. Its literal scalar primitives through degree five are exact by (12). The monic three-node polynomial is therefore orthogonal to all quadratics for the scalar integral from zero to \(u\) (multiply by any quadratic and use this exact row quadrature). After scaling by \(u\ne0\), its three distinct nodes are the fixed shifted Gauss-3 roots, all proper. This conclusion does not require the original unknown weights to have any sign; it follows from the positive scalar Gram on the normalized interval.

These prefix facts leave the later clean/dirty placements and the unanchored mesh still open. No pole or endpoint exclusion outside the explicitly stated §4 scope is asserted.

## Replay

The shared verifier pins the genuine rank and previous norm endpoints. The compact new checks verify the symmetric-defect formula and inverse-square interpolation identities by exact arithmetic, together with degree/rank budgets of the causal prefix. The actual row-clock and grade arguments above are mathematical, not a new native Lean certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
