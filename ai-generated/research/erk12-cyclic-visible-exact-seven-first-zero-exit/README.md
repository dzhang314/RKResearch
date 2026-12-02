# The first off-core zero excludes seven physical zero weights

**Scope.** There is no real strict eighteen-stage ordinary order-twelve tableau with pure grade-six rank six in the non-eigen, clock-noninvariant cyclic visible-stable case with exactly seven original physical zero weights. This is a written result with a replayable exact rational sign check. It does not exclude the other cyclic-visible masks, and it is not an end-to-end Lean proof.

## 1. Why an original stage would have to integrate a quartic hull to zero

Work with the original physical stage order, beginning at stage 1. As in the [seven-zero Gaussian residue theorem](../erk12-cyclic-visible-exact-seven-gaussian-residue/README.md), write \(F_j\) for the pure space at rooted grade \(j\), \(\mathbf c\) for the abscissae, \(C\) for their diagonal matrix, and \(\boldsymbol\ell^{\mathsf T}\) for the first residual. A site is active if \(\ell_i\ne0\) and raw if \(b_i=0\). These are statements about individual coefficients, not weights pooled at a common abscissa.

By that theorem, the physical origin is raw and residual-null. The pure core \(U\) is supported exactly on the three nonorigin sites with \(b_i=\ell_i=0\), and contains the three individual coordinate axes there. For a choice of nonzero head \(\mathbf w\), we have

$$
F_4=U+\mathbb R\mathbf w,\qquad
F_5=U+\mathbf w\,\mathcal P_1(\mathbf c),\qquad
F_6=U+\mathbf w\,\mathcal P_2(\mathbf c),
\tag{1}
$$

where \(\mathcal P_d\) denotes polynomials of degree at most \(d\), evaluated and multiplied coordinatewise. At every active site \(w_i=R(c_i)\) for a polynomial \(R\) with degree four. In addition, \(L_6=-RQ\), where \(L_6\) is the shifted Legendre polynomial and \(Q\) has degree two. The two residual-null living sites have abscissae at the two distinct roots of \(Q\). The same theorem gives \(b_iw_i=\ell_i P_0(c_i)\) for a scalar polynomial \(P_0\).

Choose the first physical nonorigin site \(j\) outside the core support with \(w_j=0\). Either of the two residual-null living sites gives a candidate, so \(j\) exists. Its abscissa is a root of \(L_6\): if \(\ell_j\ne0\), then \(R(c_j)=w_j=0\); if \(\ell_j=0\), the site must have \(b_j\ne0\) since it is neither the origin nor a core site. Its abscissa is then a root of \(Q\). This covers both possibilities without requiring \(j\) itself to be living.

Every vector in \(F_6\) has zero coordinate \(j\), by (1). If \(k\) is a core site, its coordinate vector \(\mathbf e_k\) lies in \(U\subset F_4\), so \(A\mathbf e_k\in F_5\subseteq F_6\). Consequently \(A_{jk}=0\) for each of the three original core columns, individually. Also \(C\mathbf w\in F_5\), so \(AC\mathbf w\in F_6\) and its \(j\)-th coordinate is zero.

For each earlier nonorigin site \(i<j\) outside the core support, the definition of \(j\) gives \(w_i\ne0\). If \(\ell_i=0\), then this nonorigin off-core site has \(b_i\ne0\), contradicting \(b_iw_i=\ell_i P_0(c_i)\). Hence \(i\) is active and \(w_i=R(c_i)\). The physical origin contributes zero to the comparison because \(c_1=0\). Later sites and the diagonal contribute zero by strict triangularity. Combining these individual facts, one obtains

$$
0=(AC\mathbf w)_j
  =\bigl(A\,(\mathbf c\odot R(\mathbf c))\bigr)_j.
\tag{2}
$$

The input polynomial \(XR(X)\) has degree five. The actual grade-six [primitive defect theorem](../../lean/RKCert/ReviewedNative/GradedPrimitives.lean) places \(A(\mathbf c\odot R(\mathbf c))-(J(XR))(\mathbf c)\) in \(F_6\), with \(J\) denoting the ordinary primitive vanishing at zero. In coordinate \(j\), this defect vanishes. Thus (2) forces

$$
 \int_0^{c_j} X R(X)\,dX=0.
\tag{3}
$$

This step uses the genuine rooted grade-six space on the original tableau, not a scalar replacement of any row.

## 2. Why the primitive never vanishes there

The six roots of \(L_6\) are distinct and real, each in one of six disjoint rational boxes. This is also certified by the [native root-box theorem](../erk12-eighteen-native-gauss-real-root-boxes/ERK12WidthEighteenGaussRealRootBoxes.lean). Since \(L_6=-RQ\) and \(\deg R=4\), dividing \(R\) by its nonzero leading coefficient gives the monic hull of four of these six roots. This factor cannot change whether (3) vanishes.

The standalone [check.py](check.py) checks the box endpoint signs directly using the integer numerator of the shifted Legendre polynomial. It then evaluates rational intervals for the following polynomial at all six target boxes, for each of the fifteen quartic hulls. Here the \(a_k\) are the coefficients of the selected monic hull.

$$
 \int_0^x X\sum_{k=0}^4 a_k X^k\,dX
   =x^2\sum_{k=0}^4 \frac{a_k}{k+2}\,x^k.
\tag{4}
$$

The boxes are strictly inside \((0,1)\), pairwise disjoint, and each spans a sign change. The intermediate value theorem and the degree-six root bound therefore identify the boxes with exactly the six roots. The interval operations enclose every real choice from those closed boxes, including when the target is itself one of the four variables in the hull. No independence of those choices is needed.

The sign enclosure is the prior primitive60 calculation divided by the positive constant 60: it uses the same coefficient construction by multiplying \(X-a\), the same Horner evaluation, and the same denominator factors \(60/(k+2)\), which are all exact integers. The replay explicitly compares both interval calculations for every target and hull. All 90 cases exclude zero. Among the 60 cases with the target in the chosen hull, 34 are positive and 26 negative, with a certified absolute lower bound greater than \(2/10^7\). Among the 30 remaining cases, 18 are positive and 12 negative, with a certified absolute lower bound greater than \(1/10^5\). These are signs for the monic hull; a nonmonic \(R\) may reverse them but cannot produce a zero.

Since \(c_j\) is one of those roots, (3) is impossible. This excludes exactly the stated seven-zero visible-stable case.
