# Three unpaid top-order reads on the fixed real 13-label geometry

This is a **fixed-geometry/flag rigidity result**, not an exclusion of moved clocks or all order-13 DIRK. Use the exact nodes, weights, cubic values g, tilt τ, and polynomial P from the [literal order-12 construction](../dirk13-tilted-fourth-copy-real12/README.md). Its six already-paid full scalar readouts and three already-paid new cubic readouts are

    sum_new w_i x_i^k V_i = −w_s τ s^k,   k=0,…,5;
    sum_new w_i g_i x_i^k V_i = sum_new w_i g_i x_i^k P(x_i),   k=0,…,2.

They are nine linear equations in the nine new V entries. Up to scaling of columns by the nonzero weights and the invertible change from Y to x powers, this is exactly the nine-feature matrix used for the final reverse row. `fixed-gates.py` independently reconstructs V from these equations and the rational defining cubic alone, without the tableau or N. Its directed determinant enclosure excludes 0. Thus keeping these exact clocks, weights, g, and paid equations fixes V, regardless of unused late tableau taps.

The three following additional order-13 requirements all fail with definite signs:

* `sum_all b V x⁶`: (2.24280934558857304 ± 0.00000000000000000133) × 10⁻⁶. This is the genuine tree `b·c⁶ A(c⁵)` minus its exact monomial integral; the normalized residual is 78 times this value. The old tilted row contributes w_s τ s⁶.
* `sum_new w g x³ (V−P)`: (8.47150827703760485 ± 0.00000000000000000477) × 10⁻⁸. This is the next signed cubic projection. Here G annihilates B4 P5 because the known scalar cofactor Q is affine. Hence the degree-nine copy-polynomial remainder at this top budget is paid, and applying the physical D2 to a size-seven release input times c³ really does require this vanishing; it is not an extra convenience for constructing the stencil.
* `sum_all b V²`: 0.569443337929458439 ± 0.000000000000000000466. This is the grade-12 paired defect, or rooted order 13. The old tilted term is w_s τ²; the three true integrated old copies have V=0.

The rows are three distinct necessary projections; this does **not** assert their statistical or algebraic independence under arbitrary changes of geometry. See `fixed-gates.txt` for the direct outward-rounded output, including the matrix determinant −2.31354220530368516e−32 ± 3.66e−50. Run `python3 -B fixed-gates.py` with SymPy and python-flint.
