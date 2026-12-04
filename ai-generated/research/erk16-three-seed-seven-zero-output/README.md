# The three-quadratic-label rank-nine chart requires seven nonorigin zero weights

**Theorem.** Let a real, strictly explicit, 25-stage Runge–Kutta tableau satisfy ordinary rooted order sixteen. Use rooted grade equal to tree size minus one. Assume \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), and three numerical labels on the actual nonzero quadratic reverse seed sites. Then at least seven original **nonorigin physical stages** have \(b_i=0\). This is a necessary condition in the three-label chart; there is no unconditional width-25 exclusion. No premise on the weighted forward quadratic defect is needed.

Use \(C=\operatorname{diag}(\mathbf c)\), \(U_{\mathrm{rev}}=\operatorname{span}(\mathbf d,C\mathbf d,C^2\mathbf d)\), and the original \(F_j,E_j,L_j\). The three-label [reverse cyclic theorem](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md), [matched physical theorem](../erk16-width25-eighth-nine-rank-seven-low-seed-physical-count/README.md) and [full-rank trace](../erk16-width25-eighth-nine-three-quadratic-labels-full-trace/README.md) give:
* \(f_5,f_6,f_7=5,6,7\) with \(F_6=F_5+CF_5,\ F_7=F_6+CF_6\);
* \(E_{10}^\perp=L_4=U_{\mathrm{rev}}+\operatorname{span}(\mathbf h,C\mathbf h)\), where the class of \(\mathbf h\) has nonzero components at at least seven distinct numerical clocks in the quotient by the invariant three-dimensional \(U_{\mathrm{rev}}\);
* \(\dim E_9=19,\dim E_{10}=20\).

For \(j=9,10\), [the original anchored scalar bound](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-fourth-ghosts/README.md#1-paid-rank-bounds-for-physically-invariant-pure-subspaces) gives \(f_j\le\dim E_j-(17-j)\), i.e. \(f_9\le11,\ f_{10}\le13\). This does not assert full scalar separation at those higher grades. The same source gives the actual ordered outgoing gain from a clock-invariant \(V\subseteq F_j\) for \(j=7,8,9\), at least \(\lfloor(j+1)/2\rfloor\) additional dimensions in \(F_{j+1}\).

## 1. The entire weighted fifth space is in the three signed seed directions

Let \(V_0\) be the maximal original clock-invariant part of \(F_5\). The [universal one-head exclusion](../erk16-universal-grade-four-one-head/README.md) gives \(k=\dim V_0\le2\), using precisely the actual ranks and actual one-rank clock steps above. The one-drop cyclic decomposition of \(F_5\) writes it as
\[
        F_5=V_0+\operatorname{span}(\mathbf w,C\mathbf w,\ldots,C^{4-k}\mathbf w)
 \tag{1}
\]
for an actual \(\mathbf w\). In particular \(\mathbf w,C^2\mathbf w\) are both in \(F_5\), because \(4-k\ge2\).

The actual pure product law pays
\(\mathbf b\odot F_5\subseteq E_{10}^\perp=L_4\) at \(5+10+1=16\).
If \(\mathbf v,C^2\mathbf v\) both belong to \(F_5\), write the weighted rows modulo \(U_{\mathrm{rev}}\) as \(\mathbf h\odot P(\mathbf c)\) and \(\mathbf h\odot Q(\mathbf c)\), where \(P,Q\) are affine. Clock marking commutes with weighting and descends to the quotient, hence \(\mathbf h\odot(X^2P-Q)(\mathbf c)\) is zero in the quotient. There are at least seven nonzero quotient clock components of \(\mathbf h\); therefore \(X^2P-Q\) of degree at most three must be identically zero. This implies \(P=0\).

This applies to every vector of \(V_0\) by invariance, and to \(\mathbf w\) by (1). All the marks in (1) then have weighted image in the invariant \(U_{\mathrm{rev}}\), so the entire \(\mathbf b\odot F_5\) lies in \(U_{\mathrm{rev}}\). The same is true of any further actual clock marks of \(F_5\), within or outside the first three grades.

## 2. Two true clock advances give original pure dimensions eight and nine

The established expression for \(F_7\) is \(V_0+\operatorname{span}(\mathbf w,\ldots,C^{6-k}\mathbf w)\), of dimension seven. Let
\[
 W_8=F_7+CF_7\subseteq F_8,\qquad W_9=W_8+CW_8\subseteq F_9 .
\]
Each advance adds **at most one** dimension, since only one new highest mark of \(\mathbf w\) is added and \(V_0\) is invariant. If the first added none, \(F_7\) would be invariant, giving \(f_8\ge7+4=11>9\). Thus \(\dim W_8=8\). If the second added none, \(W_8\) would be invariant, giving \(f_9\ge8+4=12>11\). Thus \(\dim W_9=9\). Finally \(W_9\) itself cannot be invariant, since its outgoing grade-nine gain would give \(f_{10}\ge9+5=14>13\). All these gains use actual primitive and pure-order payments as in the cited outgoing theorem; the \(W\)-spaces are not formal numerical projections.

## 3. The physical silent axes give a contradiction below seven

Let \(Z\) be the span of the actual nonorigin coordinate vectors whose weights vanish, and put \(z=\dim Z\). All pure columns vanish at the literal origin by anchoring. Thus the kernel of \(\mathbf v\mapsto\mathbf b\odot\mathbf v\) on \(W_9\) is contained in \(Z\), also when the origin itself is silent. The weighted image of \(W_9\) is contained in the three-dimensional \(U_{\mathrm{rev}}\) by Section 1, so \(z\ge9-3=6\).

If \(z=6\), the weighted kernel on \(W_9\) is exactly \(Z\), and its image is exactly \(U_{\mathrm{rev}}\). For any \(\mathbf v\in W_9\), \(C(\mathbf b\odot\mathbf v)\) still lies in \(U_{\mathrm{rev}}\). Take an actual \(\mathbf u\in W_9\) with that weighted image. Then \(C\mathbf v-\mathbf u\) is supported on the silent sites and vanishes at the origin, so it lies in \(Z\subseteq W_9\). It follows that \(CW_9\subseteq W_9\), contrary to Section 2. Hence \(z\ge7\), counting only distinct original nonorigin physical zeros. No signed cancellation on a fibre has been counted as a zero output weight.

This is a written deduction from the actual paid flags and the universal one-head lemma. It is not a new unconditional order-sixteen stage floor.
