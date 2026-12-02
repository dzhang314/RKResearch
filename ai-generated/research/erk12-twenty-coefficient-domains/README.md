# Coefficient domains of the twenty-stage ERK12 witness

The [twenty-stage construction](../erk12-f9-offmesh-interleaved-repeat-twelve/README.md) gives an exact order-twelve explicit tableau over the field of real algebraic numbers. In fact it gives one over every real closed field. The minimum over every such field lies in **19–20**. The same twenty-stage upper bound holds over every algebraically closed field of characteristic zero, without transferring the ordered lower bound.

## Transfer of the bounds

Strict triangularity, the normalized elementary weight equations through order twelve, and a nonzero chain defect at order thirteen are finitely many polynomial equations and one polynomial inequation in the matrix and output coefficients, with integer coefficients. Thus the existence of a twenty-stage tableau satisfying them is a first-order sentence, with no constants other than integers. It holds over $\mathbb R$ by the construction and therefore over every real closed field by [Tarski's theorem](https://www.ucpress.edu/books/a-decision-method-for-elementary-algebra-and-geometry/paper). The inequation ensures exact order, not merely order at least twelve.

Likewise, the [real lower bound of 19](../erk12-eighteen-real-coverage-join/PROOF.md) means that the finite first-order sentence asserting nonexistence with at most eighteen stages is true over $\mathbb R$. It transfers to every real closed field, irrespective of which inequalities were used in its proof. Every ordered field embeds into its real closure, so the same lower bound also follows for arbitrary ordered fields; this argument does not supply a tableau over such a field.

Take now the tableau over the real algebraic numbers. Its finitely many coefficients generate a finite extension of $\mathbb Q$, which embeds into any algebraically closed field of characteristic zero. That embedding preserves the equations and the inequation, giving the upper bound there. This argument does not identify a minimal coefficient field, show that a rational tableau exists, or rule out methods with fewer than nineteen stages over unordered fields.
