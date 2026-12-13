# Strict predecessors of the early proper clean: live heads and a removable zero clone

**Exact scope.** Maintain the real ordinary width-twenty DIRK14 rank tuple \((12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), hidden cubic, active zero-\(\xi\)-pool double, and three exterior weighted cleans with a literal weighted origin. As in the [early-proper prefix theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-early-proper-prefix-floor/README.md), the first proper clean \(a\) is physically before the first pole raw \(i\). Write \(O\) for the literal origin, \(s\) for the sole nonfirst exterior pure axis, \(R\) for original signed support, and \(\rho\ne0\) for the pole clock. The first result proves every strict R predecessor with a nonzero clock is head-live (and \(a>0\)). The second is conditional on \(P(0)=0\) and an actual extra \(R\) zero before \(a\); that extra zero can be removed from the **order-seven prefix**, strengthening the proper predecessor count to five there. Both are source-only restrictions, independent of any norm test. They do not cover the first-proper straddle \(i<a<j\), or claim the last-proper straddle impossible.

## 1. Proper \(R\) predecessors cannot be head-dead

By the [three-clean theorem, §§1–2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-gated-chronologies/README.md), the true profile \(v\in F_4\) agrees with a nonzero polynomial \(P\) of degree at most four on off-pole \(R\). The normalized lower vectors satisfy \(v=(C-\rho I)w\) and, by the [active-pole census, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-active-pole-census/README.md#1-protected-local-square-and-the-two-exact-raw-counts),
\[
           F_6=\mathbb R e_s+w\mathcal P_3,\qquad
           F_7=\mathbb R e_s+w\mathcal P_4 .
\]
At a proper off-pole R raw, head-dead means \(w=0\), equivalently \(P(c)=0\). At a clean \(F_7\) vanishes. The early-proper theorem gives \(P(a)\ne0,\ A_{aa}=0,\ e_s\in F_3\).

For \(j=1,2\) take the genuine cleared mask
\[
                   f_j=C^j(P(c)-v)-[C^j(P(c)-v)]_s e_s .
\]
It has grade at most \(4+j\), scalar is \(x^jP\), and is zero at all strict originals before \(a\): the \(C\) factors kill \(O\), equality \(P=v\) kills all off-pole \(R\), and the pure correction kills \(s\). Since the real diagonal of \(a\) is zero, both true advances \(Af_j\) vanish through \(a\). Their scalar models are \(J[x^j P]\), with errors in \(F_{5+j}\), so
\[
                   \int_0^a xP(x)\,dx=\int_0^a x^2P(x)\,dx=0 .
\]
If a strict proper \(R\) predecessor were head-dead at its numerical label \(r\), its two pure errors would vanish by the same flags and give the same integrals zero at \(r\). Then \(r\ne a\) since \(P(r)=0\ne P(a)\). If \(a,r\) have the same sign, the interval from zero to the nearer of \(a,r\), and the interval between \(a,r\), each have both integrals zero (take their difference, with no restriction on orientation). If they have opposite signs, use the two intervals from zero to \(a,r\). In either case the interiors are disjoint and \(x\) has fixed strict sign in each interior. Thus \(P\) is orthogonal to all affine tests in each interval for the positive weight \(|x|\). At least two distinct sign-changing roots lie strictly inside each interval: otherwise the product of the zero or one sign-change factors is an affine multiplier giving a nonzero one-sign integral. This gives four distinct roots apart from the additional endpoint root \(r\), impossible in degree at most four. The argument does not require that the numerical clean labels be increasing or that all R raw clocks be different from \(a\).

In addition \(a>0\). The quotient \((x-a)(x-\rho)(x-t)P\) is proportional to \(H-\Lambda L_7\). This polynomial has at least six distinct sign-changing roots in \((0,1)\) and degree at most seven by the positive \(x\)-weighted argument in the early-proper theorem. If \(a<0\), it is its only possible noninterior root. All roots of \(P\) are then in \((0,1)\), so the first displayed primitive cannot be zero on the interval from \(a\) to zero. Properness already rules out \(a=0\).

## 2. Conditional deletion of a true strict zero clone

Suppose now that \(P(0)=0\) and a genuine extra \(R\) raw \(o\) with \(c_o=0\) is strictly before \(a\). There is at most one such raw by the off-pole singleton count. Then \(w_o=P(0)/(0-\rho)=0\); this is not a division by a possibly zero pole. Also \(e_s(o)=0\), so \(F_7\) vanishes at \(o\), as it does at the clean \(O\). Their scalar clock values agree. Consequently all original rooted stage columns through tree order eight agree at \(o,O\): each has grade at most seven, its scalar model depends only on the common clock, and its actual pure error vanishes at both. In the non-Gauss weighted-origin quotient \(P(0)=0\) is exactly \(\Lambda=-14\), since \(H(0)=14,\ L_7(0)=-1\) and all three proper quotient labels differ from zero.

Let \((\widehat A,\widehat b)\) denote the true strict order-seven prefix of the early-proper theorem, obtained by rescaling its original strict submatrix and its actual output row by \(a\). Lower triangularity and homogeneity transfer the stage-column equality to this prefix through the same grades. In that prefix delete only \(o\) by taking, on retained indices,
\[
       \widetilde A_{h,\ell}=\widehat A_{h,\ell}
                           +\mathbf1_{\ell=O}\widehat A_{h,o},\qquad
       \widetilde b_\ell=\widehat b_\ell
                           +\mathbf1_{\ell=O}\widehat b_o .
\]
This transfers the entire deleted output tap to the literal first row; all other output taps are unchanged. For each retained stage \(h<o\), the added column tap is zero; for \(h>o\) the receiving column \(O\) is legal. Thus the new lower triangular matrix is causal and no stage is reordered. For the recursion of a rooted stage column through tree order seven, argue by induction in its child columns. Every modified advance uses the transferred coefficient on the original \(O\) value, which equals the original \(o\) value in the needed lower-grade column. Consequently each retained stage column agrees with the restriction of the old one, including products at the root of a non-unary tree. The same equality for the whole output column and the explicit change of weights preserve every order-seven output. This is a genuine finite-grade clone deletion, not a quotient comparison that drops the deleted weight.

The new tableau has \(k+2\) rows, where \(k\) counts the actual proper off-pole \(R\) predecessors. The ordinary unrestricted native order-seven floor from [UniformDIRK](../../lean/RKCert/UniformDIRK.lean), instantiated exactly as in the early-proper theorem, gives \(k+2\ge7\). Thus \(k\ge5\) in this conditional extra-origin case as well. No deletion is asserted when \(P(0)\ne0\), no global 19-stage order-fourteen construction is asserted, and this does not rely on any exact reverse identity of the prefix.
