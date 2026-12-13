# Two silent rows after the second seed opening must share a clock and a column line

Work in exactly the two original maximal-midpoint charts of the [third-opening theorem](../erk16-width26-maximal-nine-pairs-third-debut-silent-tail/README.md): real strictly explicit width 26, rooted order sixteen, \(f_8=11\), eighteen quadratic-seed sites in nine pairs, and either \(r=8\) with dead origin pair or \(r=9\) without terminal overlap. Use the same physical silent offseed span \(G\), \(W_6=F_5+CF_5\), actual \(w\) and terminal-cardinal \(u\). Let \(i_1<i_2<i_3\) be the first openings of three distinct nonzero seed labels in original physical order, at clocks \(a_1,a_2,a_3\). Put \(T_2=\operatorname{span}\{e_j:j>i_2,\ j\text{ a silent offseed site}\}\). The third-opening theorem puts \(T_2\) entirely in the gap \(i_2<j<i_3\); its separate order-five prefix proof also gives \(\dim T_2\le2\).

If \(\dim T_2=2\), the two actual clocks must coincide and the actual two columns of \(A\) are nonzero and proportional. In particular the earlier of those rows has no tap into any row at or before the later one. There is no equal-clock clone, deletion, or width-27 claim for the surviving same-clock configuration.

## 1. The two-reading bank and the actual rank-one tail image

For \(q\in\mathbb R[X]_{\le1}\) put \(p=X(X-a_1)q\). The pair \((Jp(a_1),Jp(a_2))\) runs over \(\mathbb R^2\): a zero pair makes the degree-at-most-four primitive have double roots at \(0,a_1\) and a distinct simple root at \(a_2\), impossible unless \(q=0\). This includes any actual preceding zero or repeated seed peer; all strict seed predecessor inputs are killed by \(p\), and the literal terminal is future. For the fixed \(g(p)\in G\) equal to \(p(c_j)\) on each silent site, the two reads are those of
\[
       A g(p)-\Delta p,\qquad
       \Delta p=A p(c)-Jp(c)\in F_4 .
\]
Here \(\deg p\le3\), so the paid scalar discrepancy is in the actual grade-four space, and \(A g(p)\in F_8\). Any vector of \(T_2\) added to \(g(p)\) has zero \(A\)-read on both receivers by strictness. The span \(F_8=G+\operatorname{span}(w,Cw,C^2w,u)\) then forces at least one of \(w_{i_1}, w_{i_2}\) to be nonzero; if both were zero, \(u\) alone would supply the two-read image of rank two.

Assume \(T_2\ne0\). Its image in \(G/F_5\) cannot have rank two, the whole quotient rank. Otherwise choose a fixed linear lift from \(G/F_5\) into \(T_2\) to subtract the image of each \(g(p)\), producing \(\widetilde g(p)\in F_5\). The same pair of primitive reads would come from \(A\widetilde g(p)-\Delta p\in F_6\). But \(F_6=W_6+\mathbb R w\), and \(W_6\subset G\) has zero reads on the seed. This has restriction rank at most one.

Nor can the image of the nonzero \(T_2\) have rank zero. Then \(AT_2\subset F_6\) and its two early reads vanish, hence \(AT_2\subset G\) by the nonzero \(w\)-read just proved. Strictness gives \(AT_2\subset T_2\). The actual coordinate deletion of the third-opening theorem applies equally to this subspace: its ordinary weights are zero and there are no taps from deleted sources to retained rows, so all elementary output weights are unchanged. This contradicts the real floor of 26. The image of \(T_2\) in \(G/F_5\) therefore has rank exactly one.

## 2. The actual tail kernel, its invariance, and the two-row outcome

Let \(\ell\) be a linear functional on \(G\) with kernel \(W_6\). Since \(CF_5\subset W_6\), both \(\ell\) and \(\ell C\) annihilate \(F_5\). They are independent: otherwise \(W_6\) would be clock-invariant, contrary to \(W_6+CW_6=G\) with dimensions six and seven. Thus
\[
       F_5=\ker(\ell,\ell C)\quad\text{inside }G .
\]
Some silent \(e_j\in T_2\) has \(\ell(e_j)\ne0\): if each such coordinate had zero \(\ell\), it would also have zero \(\ell C\) since \(C\) is diagonal, contradicting the rank-one image. As an additional check this also makes **both** first reads \(w_{i_1},w_{i_2}\) nonzero. Adjust \(g(p)\) along that one future axis, using the single \(\ell\) constraint to land in \(W_6\). The same full rank-two primitive read now comes from \(F_7=G+\operatorname{span}(w,Cw)\), which cannot have rank two on the two rows with either \(w\)-value zero.

The rank-one image implies \((\ell C)|_{T_2}=\delta\,\ell|_{T_2}\) for some scalar \(\delta\). Therefore every axis of \(T_2\) with nonzero \(\ell\)-entry has clock \(\delta\), and
\[
       K=T_2\cap F_5=T_2\cap W_6
\]
has codimension one in \(T_2\). For each \(v\in K\), \(A v\in F_6\) by the genuine grade-five premise; its two original readouts vanish by causality, so \(A v\in F_6\cap G=W_6\). The causal support is strictly after \(i_2\), so \(Av\in K\). This is invariance of the actual kernel \(K\), not of all of \(T_2\).

If the two late sites are \(j<k\) and either \(\ell(e_j)\) or \(\ell(e_k)\) vanished, \(K\) would be the coordinate line of that site. It is \(A\)-invariant and \(A\) is strictly lower triangular, hence its column is identically zero. Delete that literal zero-output site to contradict the real floor. Thus \(\ell(e_j)\ell(e_k)\ne0\) and \(c_j=c_k=\delta\). The invariant line
\[
        K=\mathbb R\bigl(\ell(e_k)e_j-\ell(e_j)e_k\bigr)
\]
has zero \(A\)-action because \(A\) is nilpotent. This gives the genuine full-column identity
\[
                    \ell(e_k)A e_j=\ell(e_j)A e_k .
\]
The columns cannot be zero (otherwise either pure silent axis is directly deletable). At every row \(m\le k\), the \(A e_k\) coordinate is zero by strictness, hence so is the coordinate of \(A e_j\); in particular \(A_{k j}=0\). No row equivalence is asserted. With two such late sites the other five silent offseed rows have already occurred before \(i_1\), by the order-five prefix floor; there are no silent offseed rows between \(i_1\) and \(i_2\).

This rules out two-after-second configurations with distinct late clocks or with either late \(\ell\) entry zero. It leaves one-after-second and the same-clock two-after-second survivor open, along with all other midpoint, seed or pooled-rank charts.
