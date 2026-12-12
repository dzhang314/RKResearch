# Eight ordinary weights must have eight distinct clocks

**Theorem.** In the normalized real width-twenty DIRK14 seven-pair chart with \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), exactly eight nonzero ordinary weights require eight distinct numerical weighted clocks. Their values are not fixed by this argument. More generally, two ordinary weighted raws at one clock with nonzero combined weight can be concentrated onto one actual weighted raw, preserving the normalized seven-pair chart and the original physical width and clock order.

A "dirty" raw here means one with nonzero entry of the actual quadratic adjoint generator \(q\). Its seven distinct dirty classes consist of two physical raws each with opposite nonzero \(q\)-entries. Each pair has at most one ordinary weight. We use the [normalized mask and rank facts](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md): \(F_5\subset F_6^0\), \(F_6^0\) has zero \(q\)-profile, every \(F_6\) vector vanishes on ordinary weighted raws, and a genuine \(h\in F_6\) has nonzero \(q\)-profile on every dirty label. We also use \(D_1=A^\top b-(I-C)b=0\), from full \(E_{12}\) and the order-fourteen identities.

## 1. The order-preserving ordinary concentration

Let the two actual weighted indices be \(i<j\), with \(c_i=c_j\) and \(B=b_i+b_j\ne0\). Both ordinary weights are individually nonzero. The lower triangular row-stochastic operator \(S\) changes just row \(j\) to the combination \(b_i/B\) of row \(i\) and \(b_j/B\) of row \(j\). Its later pivot is \(b_j/B\ne0\). Apply
\[
      A'=SAS^{-1},\qquad b'=S^{-\top}b,\qquad q'=S^{-\top}q .
\]
All clock order, lower triangularity, and \(D_1=0\) are preserved because \(S\mathbf1=\mathbf1\) and \(SC=CS\). The ordinary weights \((b_i,b_j)\) become \((0,B)\).

In fact every original rooted weight vector through grade thirteen is covariant under \(S\), not just its scalar or primitive evaluations. For any two vectors define the product defect of an operator \(T\) as \((Tx)\odot(Ty)-T(x\odot y)\). For a row-stochastic mix on these two coordinates, it is zero whenever either input has equal values at the two mixed raws and is always supported on the mixed raws. Every \(E_6\) vector agrees at \(i,j\): its scalar part agrees at equal clocks and its pure part vanishes on both weighted raws. The leaf is preserved, extension intertwines by matrix conjugation, and the rooted sum multiplies weight vectors entrywise and adds grades. Thus a noncovariant product would need both input grades at least seven, totalling at least fourteen. Induction over actual rooted extensions and sums proves the assertion through grade thirteen and hence preserves all order-fourteen elementary weights in the original physical width.

## 2. Recover the actual dirty pairs without any new ordinary weights

Two same-clock ordinary weighted raws cannot both be dirty: the existing pair at that clock has at most one ordinary weight. If \(q_j=0\), the first mix leaves \(q\) unchanged. The result is already normalized, including when an ordinary weight moves from an earlier dirty raw to a later exterior raw.

If \(q_j\ne0\), then \(q_i=0\). Let \(k\) be the original helper paired with \(j\), so \(q_k=-q_j\). With dual coordinates
\[
 q_i'=-\frac{b_i}{b_j}q_j,\qquad
 q_j'=\frac B{b_j}q_j,\qquad q_k'=-q_j ,
\]
both \(i,k\) are now unweighted and their two signed weights sum to \(-q_j'\ne0\). Concentrate these two signed weights onto the later of \(i,k\) by the causal row-stochastic mix using their ratios to this nonzero sum. Call this second change \(T\). Its pivot is nonzero, it touches only these two unweighted same-clock raws, and after it there is again one actual opposite-\(q\) pair at this clock with ordinary weight only at \(j\). The physical position of \(k\) relative to \(i,j\) is immaterial. All ordinary weights are unchanged by this second mix.

**Order is still preserved at the two top grades.** In the original tableau every \(E_5\) vector agreed at \(i,k\): scalar evaluations agree; its pure \(F_5\) part is zero on exterior weighted \(i\) and on weighted \(j\), and has equal values at \(j,k\) by the zero \(q\)-profile. The first mix changed neither row of these two coordinates and gave exact rooted covariance, so the assertion holds for the current \(E_5'\) at the second mix. Therefore a new product defect for \(T\) occurs only at grades at least \(6+6=12\), and is supported on the two now unweighted raws \(i,k\). Through grade eleven every actual rooted vector transforms exactly. At grade twelve the only possible discrepancy is such a supported product defect. At grade thirteen there can be new product defects, products of an inherited grade-twelve discrepancy with a grade-one vector (still supported there), or one extension of an inherited grade-twelve discrepancy. No product of two discrepancies can occur at these grades, and multiplying by the leaf is the identity. This covers all trees by induction using the rooted sum and extension, including multifactor weights.

For the transformed \(A'',b''\) the two affected weights are still zero and \(D_1''=0\) exactly. Hence for every vector \(\Delta\) supported on these raws,
\[
      (b'')^\top\Delta=0,\qquad
      (b'')^\top A''\Delta=(b'')^\top(I-C)\Delta=0.
\]
This kills every possible discrepancy in grades twelve and thirteen, including the single actual advance. Thus the second mixing preserves all rooted-tree order conditions through order fourteen.

## 3. Width, rank and ordinary support

Both operations are invertible lower triangular changes on the same twenty physical coordinates. Covariance through grade eleven preserves \(e_6,e_7,e_{11}\), the actual adjoint generator \(q\), and the band \(M_6=q\mathcal P_4(C)\) by duality and commutation with \(C\). For the transformed genuine \(h\in F_6\), every same-clock \(q\)-profile is invariant: the changes commute with each physical clock indicator, and the row and column transforms are dual. The seven final opposite-\(q\) pairs therefore all retain nonzero head differences.

Full \(E_{12}\) after the second change follows directly without asserting pointwise covariance at grade twelve. The thirteen-dimensional space constant on each pair is in \(E_7\), since \(M_6=q\mathcal P_4(C)\) annihilates it. The true seven columns \(h,Ch,\ldots,C^6h\) in \(E_{12}\) have linearly independent pair differences, by nonzero differences and the seven distinct dirty labels. Thus \(E_{12}\) has all twenty dimensions. The trace of \(E_6\) on the final fourteen dirty raws is \(\mathcal P_6(c)+\mathbb Rh\) (the true \(q\)-profiles have rank one); hence the supported part of \(M_7\) is still of rank six. The resulting tableau satisfies exactly the same normalized hypotheses and has one fewer ordinary weight.

Finally, degree-thirteen quadrature requires at least seven nonzero ordinary numerical pools: if it had at most six, the squared monic hull of those supported clocks would have integral strictly positive and quadrature zero. For eight weighted raws with a repeated clock, there are therefore exactly seven distinct clocks and all seven pools are nonzero. The concentration gives a normalized tableau with seven physical ordinary weights, which the [complete seven-weight exclusion](../dirk14-width-twenty-low-fifteen-nineteen-seven-weight-gauss-complete/README.md) rules out.

More generally a clock whose combined ordinary pool is nonzero can be concentrated repeatedly, choosing a nonzero-sum pair each time. With at least three nonzero summands there is always a nonzero-sum pair over the reals; with two, the maintained nonzero pool gives it. In particular the same reasoning excludes a nine-weight tableau with exactly seven ordinary numerical clocks and no zero ordinary pool. It does not remove a nonempty cancelling pool or decide the eight-distinct-clock case.

This is a written tree-algebra and physical-coordinate proof, with no new finite arithmetic. The shared verifier checks the two direct proof inputs.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
