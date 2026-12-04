# An order-sixteen explicit Runge–Kutta method needs at least 26 stages over the reals

A real explicit Runge–Kutta tableau satisfying all ordinary rooted order-sixteen conditions has at least **26 stages**. The verified real upper bound remains **34**. The same lower bound holds over every ordered field, by transfer from the reals; no unordered-field or commutative-ring improvement is asserted. This is a written proof joined from original-chart reductions, exact arithmetic certificates and existing Lean components. It is not an end-to-end Lean theorem.

## 1. The original width-25 chart is forced to have one reflected seed

Suppose there are 25 stages. Write \(F_j,E_j\) for the pure and full spaces, where \(j\) is rooted grade (tree size minus one). The [native ordered eighth-surplus theorem](../../lean/RKCert/ReviewedNative/ERKGradeEightSurplus.lean) gives \(f_8\ge9\); the [complete full-eighth dispatch](../erk16-width25-full-eighth-complete/README.md) gives \(f_8\le9\) over characteristic zero. Thus \(f_8=9\).

Put \(\mathbf c=A\mathbf1,\ \mathbf y=\mathbf1-\mathbf c,\ Y=\operatorname{diag}(\mathbf y),\ N=A^\mathsf T\). Use the original reflected monomial flags \(L_j\), the first seed \(\mathbf s=N\mathbf b-Y\mathbf b\), and the quadratic seed \(\mathbf d=2N(Y\mathbf b)-Y^2\mathbf b\). The [real first-seed dispatch](../erk16-width25-eighth-nine-real-first-seed-zero/README.md) proves \(\mathbf s=0\), and after its [rank-six exclusion](../erk16-width25-eighth-nine-rank-six-complete/README.md) earns \(L_6=E_8^\perp\) of rank seven. The literal terminal is live with clock one and its axis belongs to \(E_8\). The [backward census](../erk16-width25-eighth-nine-backward-census/README.md) earns that \(L_1\) is the nonzero quadratic seed line. No rank or support premise on a shortened tableau is used.

## 2. Exhaust the actual numerical labels of the quadratic seed

Let \(n=|\{y_i:d_i\ne0\}|\). This is a numerical label count of the actual nonzero physical entries; no step counts signed pools instead.

| \(n\) | Complete original-chart exclusion |
|---|---|
| \(1,2,3\) | The [actual low-label cyclic theorem](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md) earns the two cyclic flags. The [forward rank-below-two exclusion](../erk16-low-label-forward-rank-two-forced/README.md) forces forward invariant rank two, and the [single grade-eight direction](../erk16-low-label-forward-two-invariant-localized-exclusion/README.md) excludes that rank. An earlier [separate three-label join](../erk16-width25-three-quadratic-labels-complete/README.md) remains available for \(n=3\). |
| \(4,5,6\) | The actual invariant completed seed band charges too many genuine dimensions in the next reflected flag, by the [backward census](../erk16-width25-eighth-nine-backward-census/README.md). |
| \(7\) | The [seven-label disposition in the scope ledger](../erk16-width25-real-scope-ledger/README.md#1-original-rank-and-seed-census) joins the seed-only case to the fourteen-physical-site offseed case and the independent rank-two and rank-three deficits. |
| \(8,\dots,14\) | The [complete eight-to-fourteen dispatch](../erk16-width25-eighth-nine-eight-to-fourteen-complete/README.md) treats both seed-only and offseed support. |
| \(n\ge15\) | The [high-label disposition in the scope ledger](../erk16-width25-real-scope-ledger/README.md#1-original-rank-and-seed-census) joins the seed-only and literal offseed exits with the diffuse and monochrome extra-restriction cases. All three five/six-label final fits are excluded in the monochrome branch. |

Thus no original 25-stage real tableau exists. For an explicit method with fewer than 25 stages, one may append zero-output stages with new zero rows and columns to obtain 25 stages without changing any rooted order conditions: the original coefficient entries and weight-vector coordinates are unchanged and the new output weights are zero. Equivalently one can apply the existing [ordered floor of 25](../../lean/evidence/erk16-ordered-stage-floor25/README.md) for those smaller widths. Therefore every real explicit order-sixteen method has at least 26 stages.

For ordered fields, take a real closure of the coefficient field. Existence at fixed width is an existential sentence given by the finitely many rooted-tree equations with integer coefficients after multiplying by tree factorials, together with the strict triangular zero constraints. Its truth is the same in all real closed fields, by completeness for that theory. A counterexample over an ordered field would survive embedding in its real closure and give a real counterexample. This extension does not require an ordered subfield of \(\mathbb R\) or any analytic continuity over the coefficient field.

The [real-algebraic constructions list](../../upper-bounds/README.md) still records a 34-stage upper bound. The real interval is therefore **26–34**.
