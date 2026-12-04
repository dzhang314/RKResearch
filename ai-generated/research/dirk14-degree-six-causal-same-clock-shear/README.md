# A causal same-clock shear preserving every elementary weight through order fourteen

**Reusable lemma.** Let \(A\) be an ordinary lower triangular tableau with weights \(\mathbf b\), clock \(C=\operatorname{diag}(A\mathbf1)\), and exact \(D_1=A^{\mathsf T}\mathbf b-(I-C)\mathbf b=0\). Suppose \(i<j\) are actual physical rows with \(c_i=c_j\), \(b_j=0\), and identical entries of every genuine rooted stage vector through **grade five** (grade equal to tree size minus one). For any \(\lambda\ne1\), the following lower triangular change preserves every elementary weight through order fourteen:
\[
  S\coloneqq I+\lambda \mathbf e_j(\mathbf e_i-\mathbf e_j)^{\mathsf T},
             \qquad A'\coloneqq S A S^{-1},
             \qquad \mathbf b'\coloneqq S^{-\mathsf T}\mathbf b .
\]
The transformed tableau retains the same literal clock vector and ordinary weights. This is an actual order-preserving change, not a claim that any projected test system is an order-fourteen tableau or that a physical row can then be deleted automatically.

## 1. Exact rooted covariance and the room for the first product errors

The only modified row of \(S\) is the later row \(j\); it becomes the row-stochastic combination \(\lambda z_i+(1-\lambda)z_j\). This respects the physical chronology. Its diagonal pivot is \(1-\lambda\ne0\), so \(S^{-1},SAS^{-1}\) are lower triangular. Since \(S\mathbf1=\mathbf1\) and \(S\) commutes with \(C\), the actual new clock is \(S A S^{-1}\mathbf1=S\mathbf c=\mathbf c\). Since \(b_j=0\), \(\mathbf b'=\mathbf b\) as vectors; in either notation \(\mathbf b'^{\mathsf T}S=\mathbf b^{\mathsf T}\). The exact \(D_1'=0\) follows by conjugating its equation and commuting \(I-C\) past \(S\).

For arbitrary coordinate vectors \(\mathbf x,\mathbf y\), the product difference
\[
     (S\mathbf x)\odot(S\mathbf y)-S(\mathbf x\odot\mathbf y)
       =-\lambda(1-\lambda)(x_i-x_j)(y_i-y_j)\mathbf e_j
\]
can be nonzero only if both pair differences are nonzero. Unary extension is exactly covariant since \(A'S=SA\). Adding branches corresponds to products of their grade contributions, with grade additive for rooted sums. Induction therefore gives
\[
                \boldsymbol\Phi_t(A')=S\boldsymbol\Phi_t(A)
                            \quad\hbox{through grade eleven}.
\]
Indeed a new product discrepancy first requires two grade-at-least-six factors since all actual stages at grades at most five agree on the pair; if a rooted product has more than two factors it can be grouped as successive pairwise rooted sums. Equality at each grade at most eleven applies to all true tree vectors and their linear combinations. In particular the grade-at-most-five actual vectors are literally unchanged, and the true \(E_k,F_k\) for \(k\le11\) are transformed by \(S\), preserving their ranks. The pure spaces transform because \(S\) fixes every scalar profile \(p(c)\). Entries outside row \(j\) are unchanged at these grades; coordinate marks on indices other than the pair transfer, while no invariance of an arbitrary individual coordinate mark inside the pair is assumed.

At grade twelve the entire covariance error is supported on row \(j\). At grade thirteen any new product discrepancy is again supported there; multiplying an earlier error by another vector cannot enlarge its support, and one unary extension of a grade-twelve error can additionally produce \(A'\mathbf e_j\). Consequently every covariance error at grades twelve and thirteen is in \(\mathbb R\mathbf e_j+\mathbb RA'\mathbf e_j\). Both vectors are killed by the new ordinary weights: \(b'_j=0\), and \(D_1'=0\) gives \(\mathbf b'^{\mathsf T}A'\mathbf e_j=(1-c_j)b'_j=0\). This proves preservation of every elementary weight through order fourteen (grade thirteen). The proof does not assert pointwise stage agreement at the last two grades.

The same argument with a grade cutoff \(k-1\) instead of five preserves actual rooted covariance through grade \(2k-1\) and every elementary weight through order \(2k+2\), under the corresponding equal-profile hypothesis and exact \(D_1=0\).

## 2. The guard for moving a quadratic adjoint component

For the true second reflected defect \(d=D_2=A^{\mathsf T}(I-C)\mathbf b-(I-C)^2\mathbf b/2\), the clocks commute with \(S\) and \(d'=S^{-\mathsf T}d\). In the mixed pair this reads
\[
                   d_i'=d_i-\frac{\lambda}{1-\lambda}d_j,\qquad
                   d_j'=\frac{d_j}{1-\lambda}.
\]
All other entries and the numerical pool at this clock are unchanged. If \(d_j\ne0\) and \(d_i+d_j\ne0\), the unique choice
\(\lambda=d_i/(d_i+d_j)\) sets \(d_i'=0,\ d_j'=d_i+d_j\), with \(1-\lambda=d_j/(d_i+d_j)\ne0\).
If \(d_j=0\), then \(d_i'=d_i\) for every invertible shear in this family: one cannot push a nonzero earlier component onto a zero later component by it. If both are zero there is simply nothing to move. If \(d_j\ne0\) but \(d_i+d_j=0\), killing the earlier component would kill both and is impossible for this invertible transformation. The formula is not used in either degenerate case. Disjoint pairs can be sheared successively; the grade-at-most-five data stay literally fixed at each step and exact \(D_1=0\) is retained.

## 3. Application where the original five-ghost premises pay the equal inputs

In the [tight nonterminal width-20 case](../dirk14-width-twenty-tight-quadratic-five-ghost-reduction/README.md), \(b_s\ne0,\ c_s\ne1,\ e_6=14\) and original \(D_1=0\), there are exactly five original literal joint-zero axes and \(F_5\) is supported on those axes. Thus two outside coordinates at one clock see identical actual rooted inputs through grade five: the only contribution on them is their common scalar model. The [precise head mesh](../dirk14-width-twenty-tight-quadratic-five-ghost-mesh/README.md) may permit double blocks at its exceptional Gauss clocks. Take any such double with both actual \(d\)-entries nonzero, nonzero numerical \(d\)-pool, and later ordinary weight zero. The shear above is paid on exactly those raw rows. It changes neither the last clock/weight nor the original \(e_6=14\) rank.

If both ordinary weights of this pair were zero, the transformed tight candidate would have a sixth literal joint-zero axis (the earlier row where \(d_i'=0\)); the five previously present axes are unaffected. This contradicts the true five-ghost theorem applied to the transformed order-fourteen tableau. Hence such a live dirty double must have some nonzero ordinary weight. If it has just the earlier ordinary weight nonzero, its shear makes a genuine weighted clean earlier row. There cannot be two disjoint live dirty pairs of this latter pattern: shearing both would create two verified weighted clean rows, excluded by the same tight case's actual Gauss-pair theorem. No conclusion is drawn here about pairs with both ordinary weights nonzero, the nonlive pooled pair, or a pair whose entries first differ before grade six.

## Replay

The two exact standard-library modes check the triangular conjugation, product discrepancy and its annihilation by the exact adjoint equation, and the true adjoint transformation/invertibility guards on rational controls. The rooted covariance induction and the conditional five-ghost application are mathematical. No claim is made that the rational controls are themselves order-fourteen tableaux.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
