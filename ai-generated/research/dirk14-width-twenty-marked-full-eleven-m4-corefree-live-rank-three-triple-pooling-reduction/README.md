# M4-double missing rank three: exact pooling of the nonzero-pool ordinary-zero triple

**Scoped reduction.** In the original real ordinary width-twenty order-fourteen tuple
\[
                  (e_6,e_7,e_8,e_9,e_{10},e_{11})
                      =(13,15,16,17,19,20)
\]
with zero reverse invariant core, \(C(2)\), live numerical \(q\)-pools, forward invariant rank three and invariant \(F_4\subset U\) of rank two, the one-literal-mask case may be replaced by a genuine tableau in the **same** tuple with three literal masks. The replacement has two of its masks at the same nonzero clock \(\sigma\): the first belongs to \(F_4\), the second is the missing \(U/F_4\) direction; the later ordinary-zero dirty at that clock agrees with the missing mask on all rooted profiles through grade five. Its original timing restrictions are retained. In the two-literal-mask case, the same reduction to three literal masks works on the nonzero-pool ordinary-zero pair if either \(L(\sigma)=0\) or its two physical profiles agree through grade five. This is an order- and rank-preserving reduction to literal missing-mask charts, not their exclusion. Opposite-pool pairs and unequal-profile pairs away from the root of \(L\) are not transferred.

## 1. The actual clock-local similarity

Use the [causal-cut perturbation and chronology proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-causal-cut-perturbation/README.md). In its one-literal-mask case the actual invariant core is \(U=K+U_\sigma\), with \(K\) the literal mask and \(U_\sigma\) the full two-dimensional \(q\)-kernel on three ordinary-zero dirty physical rows at the nonzero clock \(\sigma\), the unique root of \(L\) in \(d=D_3=qL(C)\). They have individual nonzero \(q\)-entries \(q_1,q_2,q_3\) and nonzero numerical sum \(Q_*=q_1+q_2+q_3\). Write \(F_4=K+\mathbb R u\), with \(u\in U_\sigma\) localized on that triple, and let \(u_1,u_2,u_3\) be its values in actual chronological order. The same proof pays \(u_1,u_3\ne0,\ u_1\ne u_2\), and the actual equations
\[
                            \sum q_i u_i=\sum q_i u_i^2=0 .
\]
Indeed equality of the first two nonzero values would force the third value equal and the pool zero by these equations.

Consider the clock-local real matrix, identity on all other coordinates, whose triple block in the original physical order is
\[
 S_\sigma=
 \begin{pmatrix}
 1&0&0\\
 -u_2/(u_1-u_2)&u_1/(u_1-u_2)&0\\
 q_1/Q_*&q_2/Q_*&q_3/Q_*
 \end{pmatrix}.
\tag{1}
\]
Every denominator is earned. This is invertible and lower triangular even for interleaved physical rows, and commutes with \(C\). Its rows sum to one, \(S_\sigma u=(u_1,0,0)^{\mathsf T}\), and \(S_\sigma^{-\mathsf T}q=(0,0,Q_*)^{\mathsf T}\) on these coordinates. Put
\[
             A'=SAS^{-1},\quad \mathbf b'=S^{-\mathsf T}\mathbf b=\mathbf b,
                          \quad q'=S^{-\mathsf T}q .
\]
Since every changed physical row is ordinary-zero, the clock, weights and literal terminal data are unchanged. The actual first three reflected defects transform by \(S^{-\mathsf T}\), by commutation with the clock and the defining adjoint equations. Thus \(D_1'=D_2'=0,\ d'=q'L(C)\) is zero at every changed row and remains nonzero globally.

The crucial issue is preserving the nonlinear elementary weights, not merely scalar primitives or the transpose equations.

## 2. Exact order preservation, including all product errors

For genuine rooted vectors write the covariance error as
\[
                    e_t=\boldsymbol\Phi_t(A')-S\boldsymbol\Phi_t(A).
\]
Extension is exactly covariant under \(A'S=SA\). For a rooted sum, the new error arising from two original inputs \(x,y\) before any propagated errors is
\[
                   \Delta_S(x,y)=(Sx)\odot(Sy)-S(x\odot y).
\tag{2}
\]
It is supported on the actual triple. If either original factor has constant values on the triple, (2) vanishes, because \(S_\sigma\mathbf1=\mathbf1\). In the original chart all profiles through grade three are constant there: the only nonzero pure cubic is supported on the original literal mask. The true local profiles of grades four and five lie in \(\operatorname{span}\{\mathbf1,u\}\). At grade four this is \(F_4\)'s local description; at grade five it follows from the proved untwisted \(F_5=F_4+h\mathcal P_1\), and \(B(u,h)=0\) on the triple by the genuine grade-nine \(q\)-pairing. Indeed for the nondegenerate diagonal form \(B(x,y)=\sum q_i x_i y_i\) on the three coordinates the orthogonal complement to \(u\) is exactly the plane spanned by \(\mathbf1,u\), since both are orthogonal to \(u\), independent, and \(u\ne0\).

So covariance is exact through grade seven. In grades eight and nine, any new product error uses two nonconstant local factors both of grade at most five. For these factors the \(q'\)-sum of (2) is zero. To see this explicitly, substitute \(x=\alpha\mathbf1+\beta u,\ y=\gamma\mathbf1+\delta u\); their original \(q\)-product is \(Q_*\alpha\gamma\) by the two true equations on \(u\), and their transformed \(q'\)-product equals the same value by (1). Thus such errors lie in \(S U_\sigma\subset S F_6\). At grade eight every error is in \(S F_6\), at grade nine in \(S F_7\): extension of a previous grade-eight error costs one, and multiplication by a lower profile with remaining grade at most one is scalar and clock-covariant. These lifted pure terms are killed by the ordinary weights.

For the last four grades we must also control all propagation, including products of previously changed inputs. Inductively every error is a sum of a term in the original transported pure space \(S F_a\) at its actual grade \(a\), and transported local error descendants whose source is supported on the changed rows at a grade at least ten. This follows as follows.
* Applying \(A'\) to a transported pure term advances its genuine old grade, since \(A'S=SA\).
* Multiplying a transported pure term \(S f\) by an original transported profile \(Sx\) gives \(S(f\odot x)\) plus (2). The first is again a transported pure vector of the sum grade, by the true rooted-product grade inclusion. The second is supported on the triple. If the profile's grade is at most three it is zero by its constant local values. Otherwise this multiplication of a previous error of actual grade at least eight has grade at least twelve, so any new localized term counts as a source of grade at least ten.
* A new product discrepancy between original factors is already handled if grade at most nine and is a localized source if grade at least ten. Multiplication or extension of a previously localized-source descendant simply adds that context's genuine grade cost. Two error factors require grade at least sixteen and cannot occur through thirteen.

This proves the stated decomposition by the true recursive tree operations, not just at selected chain trees.

It remains to verify that every localized source of grade at least ten contributes zero to the final elementary weight through grade thirteen. Its remaining context cost is at most three. If the context includes multiplication by a grade-three rooted profile, there is no extension and the source stays on ordinary-zero rows. Otherwise all multiplying profiles are of grade at most two and therefore globally scalar under \(C(2)\); their evaluations are scalar multiples of appropriate clock powers, unchanged by \(S\). Every context with an extension is thus a word of total cost at most three in \(A',C\). Such a word conjugates back to the original \(A,C\), with \(S^{-1}\) of the source still supported on the same triple and \(\mathbf b'^{\mathsf T}S=\mathbf b^{\mathsf T}\).

In the original tableau put \(Y=I-C\). The exact adjoint identities give
\[
 \mathbf b^{\mathsf T}A=\mathbf b^{\mathsf T}Y,\quad
 \mathbf b^{\mathsf T}Y A=\mathbf b^{\mathsf T}Y^2/2,\quad
 \mathbf b^{\mathsf T}Y^2 A=\mathbf b^{\mathsf T}Y^3/3+d^{\mathsf T}.
\]
Expand every word of length at most three using \(Y\) and \(A\) from the left. The first two equations keep it a weighted polynomial row. Only a final \(A\) at cost three can introduce a multiple of \(d\); there are no remaining advances after that. Both the weighted polynomial row and \(d\) vanish on every changed physical coordinate, since \(b_i=0\) and \(L(\sigma)=0\). Hence every such context contributes zero. All transported pure terms are killed by the original order and \(\mathbf b'^{\mathsf T}S=\mathbf b^{\mathsf T}\). This proves that (1) preserves **every** order condition through fourteen.

## 3. Why the transformed candidate has the same rank tuple

Exact covariance through seven preserves all \(E_j,F_j\) there. At grades eight and nine the preceding proof places the covariance error in \(S F_6\) and \(S F_7\), respectively. These are already in \(E'_6,E'_7\) by the exact lower covariance. Thus \(E'_8=SE_8,\ E'_9=SE_9\) (both inclusions follow by adding or subtracting these genuine lower-space errors). In particular the true \(q'\mathcal P_2\) annihilator of \(E'_9\) and both actual clock advances have ranks as before. The [common M4 flag](../dirk14-width-twenty-marked-full-eleven-m4-corefree-low-products-nine-zero-regular-singleton/README.md) pays
\[
                 \dim(E_9+CE_9)=18,\qquad
                 \dim(E_9+CE_9+C^2 E_9)=19.
\]
They survive the clock-commuting similarity exactly. So \(e'_{10}\ge18,\ e'_{11}\ge19\). The true nonzero \(d'\in\operatorname{Ann}E'_{10}\) gives \(e'_{10}\le19\), and the original strict ordinary rank growth through eleven holds for this genuine new real order-fourteen tableau.

If \(e'_{11}=19\), its same terminal and \(e'_6=13,e'_7=15\) give the already impossible [terminal-one rank-six tuple](../dirk14-width-twenty-marked-rank-six-complete/README.md). If \(e'_{11}=20,\ e'_{10}=18\), its tuple is precisely the already impossible [M3-double complete tuple](../dirk14-width-twenty-marked-full-eleven-m3-double-complete/README.md). Consequently any original survivor produces a genuine survivor of this **same** M4-double tuple. This dispatch is needed; pointwise covariance at grades ten and eleven is not asserted.

The reverse invariant core stays zero, since \(\operatorname{Ann}E'_7=S^{-\mathsf T}\operatorname{Ann}E_7\), and \(S\) commutes with \(C\). The numerical \(q\)-pools are unchanged: the local similarity has row sums one, and \(q'=S^{-\mathsf T}q\). The transformed forward core is \(U'=S U\) by clock commutation and \(F'_6=S F_6\). Its triple part is the span of the first two physical coordinate axes, both now literal joint-zero masks under \(q'\). Thus all invariant rank three is literal. The original fourth becomes the span of the original literal mask and the first triple mask; the second triple mask is precisely the missing invariant direction. The latter and the retained third dirty row have identical actual profiles through grade five, because every such original local profile lies in \(\operatorname{span}\{\mathbf1,u\}\), and \(Su\) is supported on the first triple row. Both have clock \(\sigma\ne0\), ordinary weight zero, and the retained third has nonzero \(q'\).

The previous physical ordering is unchanged. The retained numerical quotient after discarding the two new literal masks is the old normalized earliest-pivot quotient: on that triple the retained row is the \(q/Q_*\)-weighted combination, and outside it no row changes. Thus all old retained live-head labels are the same. In particular there were two or three distinct live labels before the missing second physical mask, and at least four before the later equal-profile dirty row. This completes the asserted reduction, without closing that literal chart.

## 4. A corresponding pair reduction

With two literal masks, the preceding causal-cut proof gives \(F_4=K\), and the extra invariant direction is the full local \(q\)-kernel on an ordinary-zero dirty pair at one clock \(\sigma\). Suppose its \(q\)-pool \(Q_*=q_1+q_2\) is nonzero. On that actual pair use
\[
                      S_\sigma=
                  \begin{pmatrix}1&0\\q_1/Q_*&q_2/Q_*\end{pmatrix}.
\tag{3}
\]
This is real, invertible, lower triangular, clock-commuting and row-stochastic, with \(q'=(0,Q_*)^{\mathsf T}\). The first row becomes a literal mask and the existing two masks are unaffected.

At the pair all true rooted profiles through grade four are constant, since \(F_4=K\) is identically zero there. Consequently (2) first becomes possible at grade ten. If \(L(\sigma)=0\), every error is a localized source or its descendant with remaining cost at most three. The same argument of §2 applies without the low-grade quadratic constraint, and preserves all order-fourteen conditions. Covariance is exact through nine, and the same rank-drop dispatch of §3 proves transfer to the same tuple. The projected \(F_5\) is unchanged, but no claim about equality of its profiles on the two new peers is made.

Alternatively, if the pair has identical physical profiles through grade five, product discrepancies cannot occur until grade twelve. Their remaining context cost is then at most one, and exact \(D_1=0\) with zero ordinary weights kills every such descendant, without needing \(L(\sigma)=0\). This is the special case of the [grade-six causal shear](../dirk14-degree-six-causal-same-clock-shear/README.md), with exact covariance through grade eleven and hence no rank-drop issue. Neither argument is used for unequal grade-five profiles away from the root or for a zero numerical pool.

## Replay

The two exact modes check the local matrices, invertibility determinants, \(q\)-transport, local grade-eight/nine product equation and the final three-context adjoint algebra. The rooted covariance and rank-drop dispatch are mathematical scope arguments. No unrestricted width-twenty exclusion or new whole-tableau Lean proof is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
