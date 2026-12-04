# Three quadratic-seed clocks force the original grade-twelve jump to be two

Let a real strictly explicit 25-stage Runge–Kutta tableau satisfy the rooted order conditions through order sixteen. Assume \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), and exactly three distinct numerical labels on the physical support of the quadratic seed. Let \(E_j,F_j\) be the original full and pure spaces in rooted grade \(j\), tree size minus one. Let \(Y\) be multiplication by \(\mathbf 1-A\mathbf 1\), \(N=A^{\mathsf T}\), and \(\mathbf d=2N(Y\mathbf b)-Y^2\mathbf b\). Then the original numerical ranks are
\[
 \begin{array}{c|rrrrrrr}
 j&8&9&10&11&12&13&14\\ \hline
 \dim E_j&18&19&20&21&23&24&25.
 \end{array}                                                                  \tag{1}
\]
In every displayed grade \(E_j^\perp=L_{14-j}\). In particular, grade twelve, not some later grade, is where the original numerical full space gains two dimensions.

**Proof.** The [backward count](../erk16-width25-eighth-nine-backward-census/README.md) gives \(\dim E_8=18\) and the paid inclusions \(L_{14-j}\subseteq E_j^\perp\). There is no numerical plateau \(E_{j+1}=E_j\) for \(8\le j\le13\): the unary and clock operations would make \(E_j^\perp\) invariant under \(N,Y\) and it contains \(\mathbf d\) by the order budget. The [causal invariant-seed theorem](../../lean/RKCert/ReviewedNative/CausalStage.lean), applied in the actual reversed physical order, would then put \(Y\mathbf b\) in \(E_j^\perp\). Its pairing with the constant is \(1/2\), impossible. This strict growth uses \(\mathbf d\), not a nonzero first seed.

By the [third-rank theorem](../erk16-width25-eighth-nine-three-quadratic-labels-third-rank-excess/README.md), \(\dim L_2=2,\ \dim L_3=4\). Paid flag growth and \(\dim L_6=7\) then give \(\dim L_4=5,\dim L_5=6\). Strict numerical growth from \(E_8\) makes these inclusions equalities from \(E_8\) through \(E_{11}\). In particular
\[
   E_{11}^\perp=L_3=U+\mathbb R\mathbf h,\qquad
   U\coloneqq\operatorname{span}\{\mathbf d,Y\mathbf d,Y^2\mathbf d\}.
\]
The [cyclic decomposition](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md) gives \(Y U\subseteq U\) and \(Y\mathbf h\notin L_3\). Thus the annihilator of \(E_{11}+YE_{11}\) is exactly \(U\), since it consists of rows \(\mathbf v\in L_3\) such that \(Y\mathbf v\in L_3\).

If the advance to \(E_{12}\) had rank one, the genuine inclusion \(E_{11}+YE_{11}\subseteq E_{12}\) would imply \(E_{12}^\perp=U\). The unary advance \(AE_{11}\subseteq E_{12}\) would then imply \(NU\subseteq E_{11}^\perp=L_3\). This contradicts \(N(Y^2\mathbf d)\notin L_3\) from the [paid entry theorem](../erk16-width25-eighth-nine-three-quadratic-labels-entry-dispatch/README.md#1-the-quadratic-seeds-second-clock-mark-supplies-a-genuine-new-direction). Therefore \(\dim E_{12}\ge23\). It is exactly 23 because \(L_2\subseteq E_{12}^\perp\) has rank two. One more strict advance with \(0\ne\mathbf d\in E_{13}^\perp\) gives \(\dim E_{13}=24\); the final strict advance gives \(E_{14}=\mathbb R^{25}\). This proves (1).

**Consequences for actual weighted pure columns.** By the [true pure product law](../../lean/RKCert/ReviewedNative/GradedProducts.lean), \(\mathbf b\odot F_j\subseteq E_{15-j}^\perp\). Thus
\[
          \mathbf b\odot F_2\subseteq \mathbb R\mathbf d,\qquad
          \mathbf b\odot F_3\subseteq\operatorname{span}(\mathbf d,Y\mathbf d).
                                                                                \tag{2}
\]
In particular, for \(\mathbf q=2A(A\mathbf1)-(A\mathbf1)^{\odot2}\in F_2\) either \(\mathbf b\odot\mathbf q=0\), or it is a nonzero scalar multiple of \(\mathbf d\). In the latter case *every* physical seed site has nonzero output weight and \(b_i/d_i\) is constant on each actual seed fibre: \(F_2\) is uniform there by the cyclic theorem, and \(\mathbf q\) must be nonzero there. Also \(\mathbf b\odot F_3=L_2\) in that case, since \(\mathbf q,Y\mathbf q\in F_3\) supply the two independent rows in (2). These are identities on the original stages, not conditions imposed on a projected tableau.

This is a written exact rank and trace theorem. It neither excludes the remaining transport branch nor makes an end-to-end Lean claim.
