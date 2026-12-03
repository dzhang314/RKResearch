# Four original profiles suffice at size nine on a seven-rough-row old bank

There is a useful alternative to checking 286 separate rooted-tree conditions while designing the old bank of a disjoint 14+6 fold: once an eight-dimensional span has been verified, **four named profiles are necessary and sufficient** for the size-nine Jacobi condition on its measured coordinates. This is a statement about the measured stage profiles, **not** a test for ordinary order nine or fourteen. We give a genuine twelve-row partial construction which attains two of the four conditions but fails the other two. Thus the two conditions which previously excluded the fixed ten-row prefix are not an obstruction when its tenth physical row is released.

## The reduction

Let \(y\) denote physical abscissa and use the functions from the [Jacobi condition](../dirk14-degree-nine-jacobi-ninth-rigidity/README.md):
\[
 j(y)\coloneqq y J_6(1-y),\qquad
 V\coloneqq\operatorname{span}\{yJ_5(1-y),\,j(y),\,(1-y)j(y)\}. \tag{1}
\]
Use the [previous definitions](../dirk14-degree-nine-ten-old-jacobi-exclusion/README.md#1-which-stage-profiles-must-agree) of the scalar primitive defects \(\boldsymbol\rho_k\) and \(\mathbf d=C^3\boldsymbol\rho_2\). Let \(F_n\) be the span on **all these physical rows** of the deviations of the actual Butcher weight vectors of sizes \(1,\ldots,n\) from their continuous profiles \(|t|\mathbf c^{\odot(|t|-1)}/t!\).

Suppose only seven rows can be unmeasured, the measured rows are exact on all trees through size seven, \(\dim F_6=4\), and **all** eighth-order defects on measured rows are multiples of \(j\). Suppose also that the following eight vectors are independent:
\[
 \text{four basis vectors of }F_6,\quad
 \mathbf d,\quad C\mathbf d,\quad\boldsymbol\rho_6,\quad A\mathbf d. \tag{2}
\]
Then every size-nine rooted-tree defect belongs to \(V\) on the measured rows if and only if
\[
 \boldsymbol\rho_7,\qquad AC\mathbf d,\qquad A\boldsymbol\rho_6,\qquad A^2\mathbf d
 \quad\text{all belong to }V\text{ there}. \tag{3}
\]

Indeed, measured restrictions give \(F_8\) at most one dimension while the kernel of restriction has dimension at most seven. All eight vectors (2) lie in \(F_8\), so they form a basis. For a size-nine tree with a single child, apply \(A\) to the child's scalar seventh power plus its deviation in \(F_8\). On measured coordinates \(A\) kills \(F_6\) by exactness through seven; \(A\mathbf d\) already gives a multiple of \(j\). The only remaining conditions are (3). For a root with at least two children, all children are of size at most six unless one has size seven and the other is a single vertex. In that case the only deviation is \(y\) times an eighth-order deviation, which lies in \(V\) since \(yj\in V\). This exhausts all trees; conversely all four conditions come from homogeneous combinations of genuine ninth-order trees. No assertion of functional independence among the four equations is needed.

## A released tenth-row construction

Fix only the first **nine** rows of either embedding of the [original normalized donor](../dirk14-degree-seven-cauchy-zero-whole-pool-radical-five/README.md), with its original physical scale. Keep measured rows 1 and 8 and add measured rows 10, 11, and 12. On the first nine rows \(F_7=F_6+\langle\mathbf d\rangle\) by restriction of the [earlier donor proof](../dirk14-fourteen-old-degree-nine-seven-measured/README.md). Extraction of scalar polynomials of degree four modulo \(F_6\) is possible: the five scalar columns and four original defect columns have nonzero determinant. At each new row, impose the primitive moments through degree five and annihilation of the four defects. At row 10 these determine the diagonal once its abscissa is given. At rows 11 and 12 there are enough degrees of freedom to impose additional conditions. Induction on each child gives actual purity through size seven, not just agreement on scalar powers. In particular \(F_7\) extends by zero at the new sites. For size eight the only possibly non-pure shape is an extension of a size-seven child; hence all eighth-order defects there are combinations of \(\boldsymbol\rho_6\) and \(A\mathbf d\).

Here are the three remaining equations used to choose the three new abscissae. Row 10 determines \(\kappa,\eta\) from its \(\boldsymbol\rho_6,A\mathbf d\). At row 11, prescribe \(\boldsymbol\rho_6=\kappa j\) to fix the diagonal and then impose \(A\mathbf d=\eta j\). In the degree-six decomposition at row 12 the scalar moment already incorporates \(\kappa j\); prescribe \(A\mathbf d=\eta j\) there to fix its diagonal. Impose both ninth-order continuations in \(V\) for \(\boldsymbol\rho_7\) and \(AC\mathbf d\) at row 12, using their values at rows 8, 10, and 11. These last two equations, and the row-11 equation for \(A\mathbf d\), form a square system in the three abscissae. The exact moment construction uses only polynomial integration and the old vector decompositions; in each step a nonzero scalar pivots the actual physical row. The replay independently reconstructs all its entries from the original low and scalar constraints.

In either seed a genuine solution has physical abscissae near
\[
 (c_{10},c_{11},c_{12})\simeq(0.500566469,\ 0.318625081,\ 0.221147652). \tag{4}
\]
For each seed separately an outward three-variable fixed-point certificate has radius \(10^{-38}\), Lipschitz constant below \(2\cdot10^{-27}\), and center displacement below \(4\cdot10^{-56}\). The displayed rounded coordinates coincide, but their exact equality between seed embeddings is not assumed. The four low columns and four exceptional columns in (2) have a genuine physical minor of absolute value greater than \(6\cdot10^{-35}\); all pivotal denominators in the row formulas checked in the transcript are nonzero.

Finally, compare each of the last two profiles in (3) at row 12 with its unique \(V\)-interpolant from rows 8, 10, and 11. In both seeds the \(A\boldsymbol\rho_6\) residual lies strictly between \(-4.90\cdot10^{-8}\) and \(-4.89\cdot10^{-8}\), and the \(A^2\mathbf d\) residual lies strictly between \(-1.33\cdot10^{-9}\) and \(-4.8\cdot10^{-10}\). Independent enumeration of all 286 genuine size-nine trees bounds 48 of their residuals strictly away from zero. Thus this is an **attained partial matching** and an explicit warning against treating its three solved equations as an order-fourteen construction. It does not settle other roots with the same initial nine rows. These proof-and-replay statements have not been formalized in Lean.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
