# Rank nineteen cannot have an invariant grade-four adjoint space at core rank three

**Theorem (real, scoped).** In an original real ordinary lower triangular 20-stage Runge–Kutta tableau of order fourteen with actual ranks \((e_6,e_7,e_{11})=(13,14,19)\), let \(U_r\) be the maximal clock-invariant part of \(M_6=\operatorname{Ann}E_7\). If \(\dim U_r=3\), the actual \(M_4=\operatorname{Ann}E_9\) is not clock-invariant. This excludes both values of the actual weighted coupling in this branch. It does not exclude all three-dimensional cores or improve the real stage interval 20–21.

## 1. The two projected primitive budgets

Write grade as rooted tree size minus one, \(M_j=\operatorname{Ann}E_{13-j}\), and work in reversed physical order. Let \(N\) be the reversed transpose of \(A\), \(Y\) the reflected diagonal clock \(1-c\), and \(\mathbf v\) the reversed ordinary weights. Write \(JP(x)=\int_0^x P(t)\,dt\). The true scalar primitive discrepancy
\[
 N\bigl(\mathbf v\odot P(Y)\bigr)-\mathbf v\odot (JP)(Y)
\]
belongs to \(M_{m+1}\) if \(\deg P\le m\). Here a polynomial of the diagonal denotes its coordinate values, and \(\odot\) is entrywise multiplication. The actual rank and nesting give \(\dim M_4\ge3\). If \(M_4\) is invariant then \(M_4=U_r\), and the strict gains from \(M_2\) give \(\dim M_3=2\).

Apply the [causal same-clock projection and two integration determinants](../dirk14-width-twenty-rank-nineteen-reverse-core-four-exclusion/README.md#1-a-rank-one-projected-scalar-error-cannot-pass-two-physical-pivots). With \(\pi\) reduction, \(E\) zero reinsertion, and \(Q=I-E\pi\) the projection onto \(U_r\), put \(N'=\pi NE\), let \(X\) be the retained clock, and put \(\mathbf v'=\pi\mathbf v\). The projected operator remains lower triangular. Every pooled scalar moment is unchanged because each local component of \(U_r\) kills summation. The exact primitive correction from projection is \(-\pi NQ(\mathbf v\odot P(Y))\). This is a linear test on the original tableau, not a construction of a smaller tableau.

For \(\deg P\le3\), the original discrepancy belongs to \(M_4=U_r\). The projected error map has rank at most one because \(N M_3\subset U_r\) and \(\dim M_3=2\). For \(\deg P\le4\), use instead the actual band
\[
 M_5\subset U_r+\boldsymbol\eta\mathcal P_1(Y)
\]
from the [genuine clock-advance cap](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md#3-the-k4-e1119-edge-has-its-double-gain-at-the-first-forward-step), with \(k=3\) in its general degree formula \(\deg L\le j-1-k\). Both the original discrepancy and the projection correction are in the projection of \(M_5\), the latter because \(N U_r\subset M_5\). Thus every degree-four projected error lies in \(\mathbf h\mathcal P_1(X)\), where \(\mathbf h=\pi\boldsymbol\eta\).

## 2. An early weighted origin supplies an affine root

Choose the first two distinct nonzero numerical clocks \(a,b\) on retained physical rows with nonzero \(\mathbf v'\)-entry, in their actual order of first occurrence. There are at least two by the exact scalar moments: if the only possible nonzero clock were \(a\), the nonzero polynomial \(x^2(x-a)^2\) would have zero quadrature and positive integral. If no weighted origin precedes the witness at \(b\), the degree-three rank-one budget above gives the unanchored two-pivot contradiction already proved in the cited determinant lemma.

Suppose there is such a weighted origin, at retained physical row \(o\). We need the actual \(\mathbf h_o\ne0\), not just a numerical pool. With zero weighted coupling, every raw non-Gaussian weight lies in its local \(U_r\), so the projection leaves no weighted origin. Otherwise the [weighted coupling theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md#2-weighted-multiplication-is-either-pure-core-or-injective-on-the-head) gives a three-dimensional forward core \(U_f\), a nonzero constant \(p\), and a forward head \(\mathbf w\) with
\[
 \operatorname{diag}(\mathbf v)\mathbf w\equiv p\boldsymbol\eta\pmod{U_r}.
\]
The actual shifted Legendre vector belongs to the forward grade-seven band, so \(L_7(c)=\mathbf u+\mathbf w S(c)\) for \(\mathbf u\in U_f\), \(\deg S\le3\). Ordinary weighted multiplication maps \(U_f\) into \(U_r\). Applying \(\pi\) to the weighted identity and evaluating at \(o\) gives
\[
              L_7(1)\mathbf v'_o=p\mathbf h_o S(1).
\]
The left side is nonzero, since \(L_7(1)=1\). This proves the required nonzero head at the **actual retained row**, even when it is one of several signed rows at the same clock.

For the whole two-dimensional polynomial space
\[
                         x(x-a)(x-b)\mathcal P_1(x)
\]
the weighted input is zero at every retained row through the witness at \(b\). Indeed every preceding weighted row has clock \(0,a\), or \(b\). Therefore, for every polynomial in this space, the projected output at \(o\) is zero by causality, and the exact scalar primitive there is also zero. Its error is \(\mathbf h R(X)\) for an affine polynomial \(R\). The nonzero entry at \(o\) forces \(R(0)=0\). The full projected error map on this two-dimensional space has image in the single line \(\mathbb R X\mathbf h\). It has a nonzero kernel polynomial \(P\); at both proper witnesses its exact primitive consequently vanishes, \(JP(a)=JP(b)=0\). The determinant on this polynomial space is \(a^3b^3(a-b)^3/120\), nonzero for the two chosen clocks. This is a contradiction.

**Separate necessary condition.** The affine-root argument itself only needs \(U_r\subset M_4\), not \(U_r=M_4\). In that broader case a retained head-live row at or before the witness at \(b\) is forbidden if it is either unweighted or at clock zero: the same anchored input makes its scalar primitive contribution zero, and its nonzero head forces the affine error to vanish at that row's clock. This again leaves a rank-one error map. The unanchored degree-three argument does require the stated rank-one degree-three budget and is **not** claimed for the whole broader case.

## Replay

Two modes check the exact two-primitive determinant, the affine-root reduction on signed fixtures, and the weight identity through same-clock projection. The mathematical proof uses original grades; the replay does not claim a Lean-native theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
