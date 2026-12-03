# Two square moments detect both genuine heads on a full chain

**Theorem.** Over a characteristic-zero field, let \(A,b\) be a lower triangular Runge–Kutta tableau of order at least eight, of width at most ten, with common diagonal \(g\ne0\). Suppose there is a nine-edge strict path ending at an individually nonzero output weight. The ordinary accelerated head on the fourth physical stage and the signed accelerated head on the fourth physical stage counted from the other end are **each nonzero**. Their three-hop coupling is consequently nonzero. This is an alternative written proof of [full-chain head detection](../sdirk-eight-depth-nine-delayed-head-rational-certificates/README.md); it does not exclude a nine-edge path. The square exit below uses only clocks, pooled mass moments and two ordinary squared-defect moments, not a reconstruction of the strict matrix or normalization by any output weight. The new part is not a native Lean theorem.

## Goal 1: Find the repeated label and retain every possible opposite shift

Assume either genuine head is lost. Number the ten original stages \(0,\ldots,9\) from that end, and let \(z_j\) denote the ordinary clocks or, for a signed loss, the reflected clocks in reversed physical order. These choices do not identify signed and ordinary nonlinear stages. Let \(x\) be the normalized opening on the lost side, \(Y\) the opposite opening. The [native four-factor cover](../sdirk-eight-nine-chain-short-diagonal-cover-native/README.md) proves \(x=1\) or \(2\), and forces the two original cubics \(M=L=0\); one of the corresponding \(f_3,f_{12}\) vanishes at \(g\). At either phase we recover these factors from the original integer table, including the multiplicities at \(g=0\). No nonzero diagonal is discarded.

Over \(K=\mathbb Q[g]/f\), the quadratic coefficient of \(M_3L-L_3M\) is a unit. Make this quadratic monic. For \(f_3\) retain it in its entirety as \(h\). For \(f_{12}\) take the monic linear remainder of \(M\) modulo that quadratic; its linear coefficient is a unit in \(K\). Thus every physical point under consideration defines a homomorphism out of \(T=K[Y]/h\). The four full rational dimensions are \(6,12,6,12\). The base inverses are checked before passing to \(T\); no splitting, reducedness, real embedding or prime is needed.

The [original complete opening](../sdirk-eight-nine-chain-missing-defect-support-native/README.md) gives \(z_j=g(1+jx)\) for \(0\le j\le3\). The [three opposite-tail reads](../sdirk-eight-nine-chain-opposite-clock-grids-native/README.md) give \(Dz_{4,5,6}\) from the three one-mark insertions into the genuine nonzero two-hop read \(D\), and \(z_4=(3-x)g=z_{2-x}\). Finally \(z_7,z_8,z_9=1-g-2gY,1-g-gY,1-g\). Each of these equations is checked in its original orientation. After merging positions \(4\) and \(2-x\), all 36 pairwise differences among the nine remaining labels are units in \(T\). The inverse of their product is archived. Call the duplicated label \(a\), the other three opening labels \(E\), and the five remaining singleton labels \(U\).

## Goal 2: Use the true ordinary quadratic in either orientation

Write \(d=2Ac-c^2\) and \(d'=2A^\top((1-c)b)-(1-c)^2b\), where \(c=A\mathbf1\) and products of vectors are componentwise. With an ordinary lost head, use \(q=d\). For a signed lost head with \(\operatorname{diag}(b)d\ne0\), the actual [weighted quadratic line](../../lean/RKCert/ReviewedNative/SDIRK8SignedQuadraticTransfer.lean) gives \(b_id_i=\alpha d'_i\) at every stage. Here \(\alpha\ne0\); put \(q=d/\alpha\), indexed in the selected order. No \(b_i\) is inverted. On an opening singleton of physical height \(j\), the actual balanced block has defect coefficient
\[
 e_j=g^2(1+jx(2-x)).
\]
In the ordinary orientation \(q_j=e_j\); in the signed orientation \(b_jq_j=d'_j=b_je_j\), so \(b_jq_j^2=b_je_j^2\) even when a weight vanishes.

Both orientations use the same **ordinary** pure column, up to a constant scale. By the ordinary tree product rule its first marked sums through clock degree five and its squared sums through clock degree three vanish. Indeed \(2Ac-c^2\) has grade two and scalar profile zero, and its square has grade four and scalar profile zero. These tests remain true for \(z=1-c\) by expansion. The ordinary quadrature with weights \(b\) is exact through degree seven in either \(z\). Nothing assumes a signed pointwise multiplication rule.

## Goal 3: Eliminate the masses without excluding zero masses

For each of the nine labels \(c_i\), let \(w_i,h_i,v_i\) be the sums of \(b,bq,bq^2\) on its physical stages. Define
\[
 G(Z)=\prod_i(Z-c_i),\quad D_i=G'(c_i),\quad
 m_i=\int_0^1\frac{G(Z)}{Z-c_i}\,dZ .
\]
The quotients in the integral denote monic degree-eight polynomials. All \(D_i\) are units on the entire algebra. Let \(\theta=\sum_j b_jz_j^8-1/9\), an unknown not assumed zero. Since every monic degree-eight polynomial has the same quadrature error, the nine exact mass identities are
\[
 D_iw_i=W_i(\theta),\qquad W_i(t)=m_i+t .
\]
Degree-eight exactness has **not** been used.

The polynomial \(\sum_i h_iG(Z)/(Z-c_i)\) has degree at most two: its top six coefficients vanish successively by the six paid moments \(\sum_i h_ic_i^k=0,\ 0\le k\le5\). This follows also by expanding \(\sum_i h_i/(Z-c_i)\) at infinity. Its value at \(c_i\) is \(D_i h_i\). The three distinct singleton sites in \(E\) therefore determine it by interpolation, from values \(e_iW_i(\theta)\). Thus \(D_ih_i=H_i(\theta)\), with each \(H_i\) affine. The independent comparator instead verifies six degree-five cardinal moment relations, without interpolation or division.

For \(k=0,1\), the original square test \(\sum_i(c_i-a)c_i^k v_i=0\) costs clock degree at most two, within the paid range. The factor \(c_i-a\) discards the duplicated site *before* imposing a singleton identity; its two stages can have different \(q\)'s and opposite weights. At \(i\in E\), \(D_iv_i=e_i^2W_i\); at \(i\in U\), singleton status gives the undivided identity \(D_iW_iv_i=H_i^2\), valid even for a silent stage. Multiplying the square test by \(\prod_{j\in U} W_j\) consequently gives \(P_k(\theta)=0\), where
\[
 P_k(t)=
 \sum_{i\in E}\frac{(c_i-a)c_i^k e_i^2}{D_i}\,W_i(t)\prod_{j\in U}W_j(t)
 +\sum_{i\in U}\frac{(c_i-a)c_i^k}{D_i}\,H_i(t)^2
               \prod_{\substack{j\in U\\ j\ne i}}W_j(t).
\]
There is **no division by \(W_i\)** in either the derivation or the checked identities. In particular, we did not cancel an extraneous early weight from a cleared resultant. The formal bound before computation is six; both exact polynomials have degree five. In each \(T[t]\) the archived degree-four cofactors give an actual identity \(B_0P_0+B_1P_1=1\). This excludes the two cases treated above under every specialization, even if a leading coefficient or a pooled mass specializes to zero.

## Goal 4: Dispose of the remaining signed loss without scaling the defect

If the signed head is lost and \(b_id_i=0\) at every physical stage, use instead the first two **ordinary** stages. Their \(d_i\) are \(g^2\) and \(g^2(1+2Y-Y^2)\): the second has only its first-stage donor with strict tap \(gY\). The latter scalar has a certified inverse on each complete \(T\). Both original weights must vanish. In the selected signed ordering these are \(z_9,z_8\), two distinct singleton labels, so their two offsets \(m_9,m_8\) would coincide. The inverse of \(m_8-m_9\) is also archived. Neither assumption of an otherwise live weight nor division by the detection scale \(\alpha\) occurs in this case.

The alternatives are exhaustive for either lost head. The only possible contribution to the three-hop coupling now joins those two nonzero heads by three genuine consecutive nonzero taps.

## Replay

With Python and python-flint 0.9.0, from this directory:

~~~sh
python3 -B certify.py | cmp - original-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
~~~

The generator rebuilds the factors, algebra, all coefficients and cofactors and compares the decompressed archive. The independent route reconstructs the base reductions, contracts the literal balanced head polynomials and original determinant, checks nine cardinal integrals by an exact quadrature formula, and verifies every coefficient in the cofactor identity. It invokes no quotient-field inverse, Euclidean algorithm, linear solver or selected-root routine. Seven rational mass parameters check the independently formed square polynomials of degree at most six; these are exact coefficient determinations, not finite-field sampling. The two scripts never reconstruct the last six rows of the tableau.
