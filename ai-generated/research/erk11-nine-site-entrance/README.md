# A genuinely nonaligned nine-site real entrance with a full dense-six first eleven

This is a partial constructive milestone, **not** an ordinary ERK upper bound or a complete three-shift prefix. One strict fourteen-stage tableau over \(\mathbb Q(\sqrt5)\) has a dense-six physical/model decoder on its first eleven: it reads every linear functional of nominal polynomials of degree at most **five** on all real rooted-tree profiles through size **six**. On fourteen stages its three outputs for \(\ell_k(f)=\int_0^1(1-X)^k f(X)\,dX/k!\), \(k=1,2,3\), each pay **all 112 flat trees through eight**. For this literal each of the remaining **88 nonflat** trees fails for each shift. All nine supported weights are nonzero for each row. Both adjacent pointwise-alignment defects are nonzero on every supported coordinate, including the four final physical slots. The [aligned four-terminal obstruction](../erk11-aligned-staircase-exit/README.md) therefore does not eliminate this architecture. The first thirteen have full actual rank through seven even when restricted to flats.

## Literal head, true extra coordinate and rational leakage

Use the earlier [seven-head decoder](../erk11-fifteen-aligned-pair/README.md), now at \(w=3-\sqrt5,\ w^2=6w-4\), scaled by \(h=1/(5w)\). Its denominators involve only rational constants and \(w,w-1,w-2\), all nonzero. At this specialization the head's old mixed row is **the physical seventh coordinate itself** (\(w^2-6w+4=0\)). That coordinate is honest through size five, at its genuine nonzero clock \(z=wh=1/5\). Its size-six error is \(L_z E\Delta_t\), \(L_z=-12+95w/6\ne0\), where \(E=2e_4^T+e_5^T\) and the old differences are now taken at the scaled clocks. This is not an extra scalar datum supplied externally to a constructed method. The seventh stage precedes the seven subsequent physical high stages.

Take in physical chronology the nine supported sites
\[
       S=(0,\ z,\ r=1/9,\ 2/7,\ 4/9,\ 5/8,\ 3/4,\ 8/9,\ 6/7).
\]
Their physical coordinates are \(1,7,8,9,10,11,12,13,14\); stage 6 shares the seventh clock but has no output mass. Let
\[
 P=X(X^4-2X^3+4X^2/3-X/3+1/42).
\]
It satisfies \(\ell_1(X^jP)=0\) for \(0\le j\le3\), equivalently the required \(\ell_k(P)=\ell_k(XP)=0,\ k=1,2,3\). For the subsequent first high at \(r\), its actual raw leakage is fixed at \(L_r=L_*(r/h)\) by the old head. Fix \(\zeta,\kappa\) by
\[
    L_z(z-\zeta)=\kappa P(z),\qquad L_r(r-\zeta)=\kappa P(r).
\]
Here \(\zeta=177746/1549269+(121540/14976267)w\), distinct from every site, \(P(\zeta)\ne0\), and \(\kappa\ne0\). Put \(H_i=\kappa P(x_i)/(x_i-\zeta)\) at the sites. On the seven high rows choose the strict high-to-high couplings and old incoming coefficients in [verify.py](verify.py): the first-high tap on each later row enforces the prescribed leakage \(H_i\); its divisor \(L_*'(r/h)\) is nonzero. All other freely specified taps there are small explicit rationals. The actual normalized derivatives on the nine sites through size six satisfy \(\Phi_t-c^{|t|-1}=H E\Delta_t\), checked from the complete strict tableau, including row seven. In particular using that row for the ninth scalar coordinate preserves the exact high error model.

## The three real, nonaligned output rows

Let \(N=\prod_{i=0}^8(X-x_i),\ \omega_i=1/N'(x_i)\). For each \(k\), start with the degree-eight interpolatory masses on \(S\) for \(\ell_k\), then add the unique multiple of \(\omega\) that kills \(H\). This leaves scalar precision through degree seven intact. Uniqueness follows from \(\omega H\ne0\): since \(H=\kappa(P(X)-P(\zeta))/(X-\zeta)+\kappa P(\zeta)/(X-\zeta)\), the polynomial part has degree four and the simple-pole part has nonzero top nodal coefficient. Since \(XH=\zeta H+\kappa P\), and \(X^2H=\zeta^2H+\kappa\zeta P+\kappa XP\), each of the first three rows kills \(H,XH,X^2H\) exactly. Every flat tree here means a root with every immediate child of size at most five. Through size eight at most one child has size five; the eight nonorigin supported derivatives are honest through five, and the only resulting defect for flats is the displayed source times \(C^jH,\ j\le2\). This proves all flat payouts independent of the other free late taps. The checker also classifies every actual tree through eight for the specified taps.

Define \(\lambda_i=\omega_i(x_i-\zeta)\). Both adjacent defects \(D_k=q_k(I-C)-(k+1)q_{k+1}\) annihilate every degree-six polynomial. They also kill \(H\) by the preceding conditions. These constraints leave the one-dimensional row space spanned by \(\lambda\): \(P_6\) and the nonpolynomial interpolant of \(H\) are independent on \(S\). The two **exact** nonzero multipliers \(D_k/\lambda\), every coordinate of \(\lambda\), the three physical extra masses \(q_k(z)\), and all input leakages are listed as numbers \(a+bw\) in [literal.json](literal.json). All other physical coordinates of each defect row are zero. The real sign of a multiplier is unnecessary; nonvanishing follows directly from the irreducible quadratic field representation.

## Rank and exact reproduction

Through size six the first eleven physical coordinates, on zero-based tree IDs \(0,1,2,3,4,7,8,11,17,20,28\), have a nonzero \(11\times11\) determinant. Its full two rational coefficients are stored in [literal.json](literal.json), not replaced by a floating rank. The joint physical and nominal-polynomial rank on the first twelve is also exactly eleven: the verifier appends all six graded model coordinates and performs exact echelon elimination on every actual size-at-most-six column. Consequently projection from the joint image to the first eleven physical entries is injective, and every nominal linear functional factors there. Thus the dense decoder is already present on the **first eleven**, not only on the required twelve. This supersedes the corresponding entrance failure of the original fixed first twelve; it does not establish the next grade of dense coverage or any of the unpaid 264 shifted equations.

Run \`python3 -B verify.py\` beside the original \`erk11-fifteen-aligned-pair\` packet, then \`sha256sum -c manifest.sha256\`. The field arithmetic, determinants, profile enumerator, checks of the auxiliary polynomial moments, exact fourth-shift helper precision, and all 600 pass/fail classifications use exact rational operations. The only imported data are the prior seven-head decoder coefficients and deterministic tree catalog/circuit primitives. No numerical proof or field-to-ordinary transfer is used.
