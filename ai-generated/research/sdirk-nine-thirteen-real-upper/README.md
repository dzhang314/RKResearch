# Strict SDIRK of exact order nine in 13 stages

This real-algebraic tableau attains the [13-stage lower bound](../../lean/RKCert/SDIRKStageFloor.lean). Its common diagonal is approximately 0.338265863443080213. All 486 rooted-tree order conditions through order nine vanish exactly, and the order-ten chain condition fails. This gives the exact minimum over the reals. The lower bound is formalized in Lean; the upper bound here is checked by exact number-field arithmetic and rational real-root isolation.

## Tableau and verification

The [exact archive](tableau.json.gz) is the definition of the tableau. The [ordinary 13-row tableau](real-tableau.csv) shows its coefficients rounded to 18 decimal places; the rounded entries are not themselves an exact order-nine tableau.

Choose the isolated roots $q\in(0.13660,0.13662)$ and $z\in(1.29427,1.29430)$ of the degree-eight and cubic polynomials stored in the archive. Polynomial signs at the endpoints and a derivative of fixed sign prove existence and uniqueness in each interval. The exact calculations take place over $\mathbb Q(q,z)$, which has degree 24. The two defining polynomials are irreducible of coprime degrees.

The archive gives eight successive blocks of dimensions $1,2,2,1,2,2,2,1$. A single-stage block uses scalar coordinates. A pair is represented by functions linear in a coordinate $h$, with multiplication reduced modulo the stored monic quadratic $h^2-S h+P$. The coefficient basis in each pair is $(1,h)$. Rational interval calculations in the selected real embedding prove that all five quadratics have two distinct real roots. Evaluating at those roots identifies the algebra with two real stage coordinates and makes multiplication entrywise. For the physical ordering, use the smaller root first within each pair.

The archive's matrix $N$ acts in these coefficient coordinates. Its block diagonal and all blocks above it are exactly zero. Consequently $A=\gamma(I+N)$, with $\gamma=(7q+2)^{-1}$, has precisely this nonzero common diagonal in ordinary stage coordinates. For each block the stored weight represents a scalar or a linear function of $h$. The output is the sum of the products of these weights and stage values at the individual roots. Equivalently, apply the trace of the block algebra to the product of the stored weight and the stage vector. This equivalence avoids adjoining the five square roots when checking the elementary weights.

The verification starts from the leaf and recursively applies this actual $A$ to the child weight vectors and takes their entrywise product in each block. It computes the tree factorial independently from the same root decomposition. No simplifying order assumptions are used by the archive readback.

## Reproduce

Use Python with `python-flint` and SymPy. Run:

- `python3 -Bu real.py` to certify the root intervals, the nonzero diagonal, and the five positive discriminants.
- `python3 -Bu readback.py` to verify all 486 conditions directly from the archived coefficients.
- `python3 -Bu chain10.py` to check the exact order-ten chain failure.
- `python3 -Bu produce.py` to reconstruct the exact archive from the source equations.
- `python3 -Bu table.py` to verify the rounded ordinary 13-row CSV from rational enclosures.

The SHA-256 of the uncompressed exact archive is `824794a915237949399e5a13d270235c8a8bb07c18bb674e612da890115dda40`.
