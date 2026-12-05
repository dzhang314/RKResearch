# The last tight nonterminal cubic cell has one original quadratic stage and four distinct cubic ghosts

**Necessary conditions (real, scoped).** In the remaining original real ordinary lower triangular 20-stage order-fourteen tight nonterminal geometry \(e_6=14,b_s\ne0,c_s\ne1\), assume the quadratic pure defect has one support clock and the actual \(F_3\) is noninvariant (the other conditions were excluded by the preceding support/cubic proofs). Then:
* The actual quadratic defect is supported on **only the first physical row**. The other four literal ghosts have a genuine nonzero grade-three head \(\mathbf h\) at four distinct clocks.
* The physical first exterior row is nonzero and follows at least three of those four cubic ghost rows; in particular the first four physical rows are ghosts.
* The first two cubic ghost clocks \(a,b\) are nonzero and distinct, \(a\ne\alpha\) where \(\alpha=c_1\ne0\), and \(a\ne3b,b\ne3a\). Their actual prior taps have the rational expressions below.

No exclusion of this final moving-cubic chart or unrestricted stage improvement is claimed.

## 1. A local quadratic and the complete four-slot ghost flag

Use actual \(A,C=\operatorname{diag}(\mathbf c)\), \(\mathbf g=A\mathbf c-\mathbf c^{\odot2}/2\), true \(E_j,F_j\), and grade equal to rooted tree size minus one. The [tight five-ghost reduction](../dirk14-width-twenty-tight-quadratic-five-ghost-reduction/README.md) supplies the five literal pure coordinate axes \(K\), zero actual weights and adjoint defect entries there, \(F_5\subset K\subset F_6\), and \(f_2,f_3,f_4,f_5=1,2,3,4\). Its true first stage has \(\alpha=c_1\ne0\) (otherwise its zero row contradicts \(L_7(0)\ne0\) in \(F_7\)), and \(g_1=\alpha^2/2\ne0\). Since the assumed \(\mathbf g\)-support is one clock, it is \(\alpha\).

The noninvariance of \(F_4,F_5\) follows by the actual causal projection argument of the [invariant-cubic proof](../dirk14-width-twenty-tight-five-ghost-invariant-cubic-exclusion/README.md): projecting an invariant \(F_4\) or \(F_5\) leaves a rank-one degree-four scalar primitive error, impossible at two proper prefix witnesses by its anchored or unanchored exact determinant. This does not assume \(F_3\) invariant. Now causally project the actual one-dimensional clock-local \(F_2=\mathbb R\mathbf g\), removing its first physical pivot within \(K\). Write \(\pi,E,Q=I-E\pi,X,A'=\pi AE\) for reduction, reinsertion, projection, retained clock and retained causal operator. The retained ghost space \(K'=\pi K\) has exactly four coordinate slots. Since \(F_3\) is noninvariant and the later unit steps are likewise noninvariant, genuine clock advancement gives
\[
             \pi F_3=\mathbb R\mathbf h',\quad
             \pi F_4=\mathbf h'\mathcal P_1(X),\quad
             \pi F_5=\mathbf h'\mathcal P_2(X),\quad
             K'=\mathbf h'\mathcal P_3(X).
\]
Indeed dependence of the next clock power within any of these spaces would make its original space invariant, since the removed \(F_2\) is invariant and contained there. Thus the four retained ghost clocks are distinct and \(\mathbf h'\) is nonzero at every one of those physical slots.

The actual \(A\mathbf g\) has nonzero class modulo \(F_2\). Otherwise consider the first physical row with clock different from \(\alpha\), which exists by the exact scalar moments. All preceding rows have the common clock \(\alpha\), and hence quadratic defect \(\alpha^2/2\) by their true row sums. Since \(A\mathbf g\in F_2\) would vanish at this first different row, the sum of its earlier taps would be zero. Its own row sum would then equal its diagonal and \(g_i=c_i^2/2=0\) (its clock differs from the only defect clock), giving \(c_i=0\) and zero diagonal. All earlier rooted stage values are constant across that entire single-clock prefix (by induction on extension and rooted products, using row sum \(\alpha\)); their tap sums cancel. Thus all positive-grade rooted weights at this row vanish, and the \(L_7(0)\) pure relation is impossible. Hence choose \(\mathbf h'=\pi A\mathbf g\).

The products \(\mathbf g^{\odot2}\in F_4\) and \(\mathbf g\odot A\mathbf g\in F_5\) are local at \(\alpha\). Their projections are supported at at most one of the four distinct ghost labels. No nonzero vector in \(\mathbf h'\mathcal P_1(X)\) or \(\mathbf h'\mathcal P_2(X)\) can have that support, because its polynomial would vanish at the three other distinct effective labels. Hence both products belong to the removed line \(F_2\). The first proves \(\mathbf g\) is constant nonzero on its actual support; the second proves \(A\mathbf g\) is constant there. If that mask contained two or more rows, projection by its earliest pivot would make the projected \(\pi A\mathbf g\) zero on some retained mask peer. That is one of the four ghost slots, contradicting nonzero \(\mathbf h'\) at all of them. Consequently
\[
                         \mathbf g=g_1\mathbf e_1,\qquad g_1=\alpha^2/2 .
\]

The projection now simply deletes the first coordinate. The original pure vector
\[
                             \mathbf h=A\mathbf g-\alpha\mathbf g
\]
is cleared at that first row, and equals \(\mathbf h'\) on every retained row. In particular \(h_i=g_1a_{i1}\) for \(i>1\), \(\mathbf h\) is supported exactly on the four other ghosts, nonzero at each, and their clocks are distinct. The genuine original spaces are
\[
       F_3=\mathbb R\mathbf g+\mathbb R\mathbf h,\quad
       F_4=\mathbb R\mathbf g+\mathbf h\mathcal P_1(C),\quad
       F_5=\mathbb R\mathbf g+\mathbf h\mathcal P_2(C),\quad
       K=\mathbb R\mathbf g+\mathbf h\mathcal P_3(C).
\]
Every exterior row has \(a_{i1}=0\), by the actual support of \(\mathbf h\).

## 2. At least three cubic ghosts precede the first exterior

If the first physical exterior row had at most two preceding cubic ghosts, the true extensions \(A\mathbf h\in F_4\) and \(A(C\mathbf h)\in F_5\) vanish there. These two moments kill all such earlier taps by the distinct nonzero heads and distinct clocks (the diagonal input is zero since the row is exterior). Its tap to the first physical ghost is zero by §1. Thus it would be a diagonal-only row; at nonzero clock it has nonzero quadratic defect, at zero clock it is a zero row contradicting \(L_7(0)\). Hence at least three of the four cubic ghosts precede the first actual exterior row.

The first exterior row is also at nonzero clock. We give the exact factorization argument, independent of the signs of taps or ordinary weights. Work on the retained principal array after deleting the first coordinate. Every scalar polynomial of degree at most four has exact primitive at every exterior row: the original error is in \(F_5\subset K\) and the removed first-column contribution is zero there. On the four retained ghost slots, let \(\ell\) annihilate \(\mathbf h\mathcal P_2(C)\). It has nonzero entries at every one by the Vandermonde flag, and \(\ell,C\ell\) form a basis for the annihilator of \(\mathbf h\mathcal P_1(C)\). Thus each exterior's actual taps into these ghosts are \(\gamma_i\ell+\beta_i C\ell\), since it kills \(F_4\). On the genuine input \(C^2\mathbf h\in F_5\), its extension belongs to \(F_6\), whose exterior head trace is \(\mathbf w\mathcal P_1(C)\) by the [tight scalar mesh](../dirk14-width-twenty-tight-quadratic-five-ghost-mesh/README.md). As \(\ell\cdot C^2\mathbf h=0\), \(\ell\cdot C^3\mathbf h\ne0\), we get \(\beta_i=w_i R(c_i)\) with affine \(R\). On \(C^3\mathbf h\in K\subset F_6\) the extension belongs to \(F_7\), with exterior trace \(\mathbf w\mathcal P_2(C)\), giving \(\gamma_i=w_i P(c_i)\) for \(\deg P\le2\). Consequently
\[
                       a_{ij}=w_i\ell_j(P(c_i)+c_j R(c_i))
\]
at every exterior row and cubic ghost column. This includes all later columns by actual triangular zeros.

The ordinary \(x^2\) moment guarantees a nonzero exterior clock. At the first such row \(i\) with \(t=c_i\ne0\), all preceding exterior rows have zero clock. There must be at least two distinct nonzero preceding cubic ghost labels other than \(t\): otherwise \(x(x-t)(x-\xi)^2\) kills all inputs there (choose any \(\xi\) if there is no other label, and the first ghost tap is zero). Its primitive is nonzero by the strict sign under \(x=t u\) on \([0,1]\), contrary to exact scalar degree-four primitive.

If the first actual exterior row were at zero, its preceding rows are all ghosts and its first-ghost tap is zero. The exact scalar primitives of degrees one through four, whose diagonal contributions at zero vanish, now give the four conditions
\[
                   \sum_{\text{cubic ghosts}}\ell_j
                      (P(0)+c_j R(0))c_j^m=0,\quad m=1,2,3,4,
\]
after dividing by its nonzero \(w_i\) (the true \(L_7(0)=w_i S(0)\) relation). All later ghost taps are already zero; no presumed earlier occurrence of a later label is used. The at most four distinct nonzero cubic ghost labels give an injective positive-index Vandermonde system, so every scalar coefficient at a nonzero label vanishes. There are at least two such distinct labels by the first proper exterior argument, with \(\ell_j\ne0\) each. Hence \(P(0)=R(0)=0\), making all actual cubic ghost taps zero. The first column is already zero, and the row sum at zero forces diagonal zero, a genuine zero row contradicting \(L_7(0)\). Thus the first exterior is proper.

## 3. The first two cubic ghost labels and their exact taps

The first and second cubic ghosts are literally physical rows 2 and 3, before the first exterior. Let \(a=c_2,b=c_3\), distinct. The first has \(h_2=g_1a_{21}\ne0\). If \(a=0\), its true \(g_2=0\) gives \(\alpha a_{21}=0\), contradiction. If \(a=\alpha\), its whole physical prefix would have the same clock and its quadratic defect would equal \(g_1\ne0\), contrary to singleton support. Thus \(a\ne0,\alpha\).

Also \(b\ne0\). On the retained principal array deleting the first stage, the genuine scalar primitive error through degree two lies in a single line \(\mathbb R\mathbf h\): the original error belongs to \(F_3\), and the correction from removing the first stage is a multiple of its first column, proportional to \(\mathbf h\) on retained coordinates. Suppose \(b=0\). The quadratic input \(p=x(x-a)\) kills the full retained prefix through rows 2 and 3. At row 3 both numerical output and primitive vanish, while \(h_3\ne0\), so this error multiplier must be zero. At row 2 the same zero output is then inconsistent with \(Jp(a)=-a^3/6\ne0\). Hence \(b\ne0\).

For precision the paid scalar equations determine the actual first two prior tap rows. Set \(t=a_{21}\). From \(g_2=0\) and its row sum,
\[
                    t=\frac{a^2}{2(a-\alpha)},\qquad a_{22}=a-t .
\]
On every cubic ghost the actual scalar cubic defect \(A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\) is \(k\mathbf h\) for one scalar \(k\), since it belongs to \(F_3\) and \(\mathbf g=0\) there. Evaluating at stage 2 gives
\[
                         kg_1=\frac{(a-\alpha)(a-3\alpha)}3 .
\]
Put \(u=a_{31}\), \(v=a_{32}\) and \(a_{33}=b-u-v\). The true quadratic and cubic equations at row 3 are
\[
 \begin{aligned}
  (\alpha-b)u+(a-b)v&=-b^2/2,\\
  (\alpha^2-b^2-kg_1)u+(a^2-b^2)v&=-2b^3/3 .
 \end{aligned}
\]
Their determinant is \((a-\alpha)(a-3b)(a-b)/3\). The numerator determinant for \(u\) is \(-b^2(a-b)(3a-b)/6\). Thus \(a=3b\) would be inconsistent (the numerator would be nonzero), and otherwise the actual taps are
\[
            u=-\frac{b^2(3a-b)}{2(a-\alpha)(a-3b)},\qquad
            v=-\frac{b^2(a+b-4\alpha)}{2(a-\alpha)(a-3b)}.
\]
Since \(h_3=g_1u\ne0\), \(b=3a\) is also impossible.

These are necessary actual chronological and scalar conditions on the remaining singleton-quadratic chart, not a proof that the remaining third/fourth ghost rows or subsequent exterior tableau exist.

## Replay

The new replay checks the four-slot local support budgets, exponent/ghost-tap constraints and exact determinant identities by independent symbolic/rational computations. All ranks and earlier support exclusions are pinned. No global width-twenty or Lean-native result is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
