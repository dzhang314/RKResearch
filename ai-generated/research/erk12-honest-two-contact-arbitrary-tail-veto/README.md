# Five arbitrary tail rows cannot finish the fixed two-honest-contact head

Fix the published [two honest contacts](../erk12-honest-two-contact-grade-seven) with fourteen physical rows and exact third, fourth, and fifth Beta through size seven. No extension by two arbitrary rows has a third-Beta output through size nine, even allowing arbitrary signed weights at all earlier rough coordinates. Therefore no extension by five arbitrary rows gives a nineteen-stage ordinary order-twelve ERK tableau: its literal \(b^\top A^3\) would supply the forbidden through-nine row on the first sixteen. This is specific to the fixed fourteen-row inlet.

## 1. Scalar support of any through-eight row on the first fifteen

Write \(N=X(X-z)(X-r)(X-a)(X-1)\), \(M=(X-x)N\), and \(R=(X-y)M\) for the five-, six-, and seven-site old scalar nodals. Let \(w\) be the first new physical clock, at stage fifteen. The only old rough label outside the seven old scalar sites is \(h\), on one raw stage. At the other old rough labels \(z\) and 1 there are genuinely honest old rows.

A true row through eight, for any single Beta functional, satisfies the original lower marked identities. At old stages the size-two primitive discrepancy has only axis 2 nonzero, at \(z\). Linear marks distinguish it from an appended axis unless its clock is \(z\). For the chain discrepancy of size three, the clock powers separate the finitely many affected groups and kill the old rough singleton at \(h\) unless \(w=h\). In particular, if \(w\) is an old scalar clock, the possible pooled scalar support is still only the old seven clocks. This is impossible for a fourth-Beta row through eight because \(\ell_4R\ne0\).

If \(w\) is fresh outside the old scalar clocks, the size-two mark kills the old raw stage at \(z\), and the chain mark kills its second rough singleton there. The old raw unit pair has zero group sum of the linear chain discrepancy. The squared chain marks at orders seven and eight separate the unit label from the only possible other group, \(w\); hence the old rough unit pair has zero mass individually. If \(w=h\), the two potentially weighted oddities at \(h\) (the old raw singleton and new stage) have vanishing first and second chain-discrepancy sums. A nonzero pooled scalar mass at \(w\) then forces the old raw weight zero and the new chain discrepancy zero: if both discrepancies are nonzero, they either differ and kill both weights, or coincide and kill their total mass. The exact pooled scalar masses at \(w\) for third and fourth Beta through eight are nonzero because \(\ell_3 R,\ell_4 R\) are nonzero. Thus in every fresh case involving those two rows, their actual new weight equals the scalar mass there, with no retained old rough output.

## 2. No companion third/fourth Beta through eight on width fifteen

If both third and fourth Beta through eight existed on width fifteen, \(w\) would be fresh as above. Their terminal mass ratio would be
\[
 \lambda=\frac{\ell_3 R}{\ell_4 R}.
\]
Subtract \(\lambda\) times the fourth-Beta row from the third-Beta row. Its new coefficient vanishes, so its literal adjoint is supported on the first thirteen physical rows and represents \(\ell_4-\lambda\ell_5\) through size seven. Those first thirteen rows are all honest beyond the original rough stages. The old isolated rough weights are zero by the size-two, chain, and squared-chain rooted marks: the size-two mark first singles out stage 2, the linear chain marks separate the distinct singleton labels, and the single squared chain mark then isolates the old unit pair. This argument works for the linear combination of Beta functionals because it still has the same nominal value on all rooted profiles of each given size.

Consequently the six-site old nodal \(M\) must be annihilated by \(\ell_4-\lambda\ell_5\). Write \(P_j=\ell_jN\) and \(a_j=\ell_jM\). The construction's exact earlier paid causal projections give \(a_3/a_5=P_4/P_6\), \(a_4/a_5=P_5/P_6\), and
\[
 (1-x)(P_4P_6-P_5^2)=-P_5P_6 .
\]
Since \(a_5\ne0\), the new condition is \(\lambda=a_4/a_5\). Yet substituting \(R=(X-y)M\) gives
\[
 \ell_3R\,a_5-\ell_4R\,a_4
   =(1-y)(a_3a_5-a_4^2)+a_4a_5 ,
\]
which is nonzero for the fixed \(y\ne x\), by the exact identities above. No such companion pair exists. The argument has not prescribed a primal row at \(w\).

## 3. Both possible final clocks are blocked

Let \(p\) be a hypothetical third-Beta row through size nine on width sixteen, and write \(v\) for the last clock. The row \(pA\) is true for fourth Beta through size eight and is supported through physical fifteen.

If \(v\ne1\), the row
\[
 \frac{p(C-vI)+4pA}{1-v}
\]
is true for third Beta through size eight by adding a leaf and by unary extension. Both terms are supported through fifteen. This would be the forbidden companion pair of §2.

If \(v=1\), the row \(q=p(I-C)/4\) is instead true for fourth Beta through size eight, supported through physical fifteen, and gives every actual unit stage exactly zero weight. Scalar support of \(p\) is contained among the seven old effective sites and \(w\). To see this even with arbitrary new raw profiles, the size-two and chain linear marks distinguish the old off-grid rough singleton unless \(w\) shares its label; the last clock \(1\) is already on the old scalar grid. The ninth-degree budget gives scalar degree eight. Applying it to \((X-w)R\) forces
\[
 w=1-4\ell_4R/\ell_3R .
\]
This real number is about \(0.58207206598\), distinct from every old raw and honest clock. Thus the earlier support reduction for \(q\) applies and fixes all its pooled weights by scalar cardinal interpolation on the eight distinct clocks.

For the selected size-five child let \(H\) be its actual discrepancy divided by its fixed nonzero source amplitude. The order-eight linear marked conditions of \(q\) require \(q(C-aI)(C-wI)H=0\). This identity kills every entry at the two \(a\)-twins and at the new \(w\), while the unit entries are identically zero. The value is therefore fixed by old actual primitive data and the remaining nominal scalar masses. Its exact value is nonzero (about \(-0.00203819579\)), by the replay. This contradiction needs no assumptions about the two appended primal rows.

## Replay

Use Python 3 and python-flint with RK_RESEARCH_DIR set to the published research directory. The verifier pins the previously checked exact source and guards both algebraic contradictions and the old discrepant coordinate groups.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
