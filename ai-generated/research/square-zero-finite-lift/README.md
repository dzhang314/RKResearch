# Prescribed square-zero common diagonal: exact minima through order eight

Let \(R\) be a nonzero commutative unital \(\mathbb Q\)-algebra,
and fix \(\gamma\ne0\) with \(\gamma^2=0\). The minimum number
of stages of an RK tableau of order at least \(p\) with lower
triangular \(A\) and every diagonal entry equal to \(\gamma\) is

| Order | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum | 1 | 2 | 3 | 4 | 6 | 7 | 9 | 11 |

The upper witnesses below also have exact order \(p\).
This is a written argument with exact arithmetic replay, not yet
a Lean certificate for the lifted tableaux. It concerns a prescribed
**nonunit** diagonal only, not strict SDIRK over a field or the
unit-diagonal bounds. It also does not contradict the
[full-series conversion](../moenius-nonreduced-sdirk/README.md)
or its [sharpness](../canonical-rk-realization/INTEGRAL-DOMAIN-BOUNDARY.md):
only the order conditions through a fixed \(p\) are being preserved.

## Proof and construction

**Lower bound.** Reduction modulo any maximal ideal kills
\(\gamma\) and preserves the order conditions and number of stages.
The residue field has characteristic zero, so the known ERK lower
bounds yield precisely the displayed stage floors.

**Upper bound.** Let \((A,\mathbf b)\) be an exact rational
ERK tableau. For a lower triangular rational matrix \(D\) with
diagonal 1 and rational vector \(\mathbf e\), set
\[
 A'\coloneqq A+\gamma D,\qquad
 \mathbf b'\coloneqq \mathbf b+\gamma\mathbf e.
\]
Every rooted-tree elementary weight is a polynomial in the entries of
the tableau. Since \(\gamma^2=0\), the coefficient of \(\gamma\)
in this polynomial substitution is exactly the directional derivative,
and no higher derivative is needed. Thus the order conditions
reduce to a rational linear system for the strict entries of \(D\)
and the coordinates of \(\mathbf e\).

The replay contains eleven witnesses, including multiple classical
methods of orders four and five and the minimum-width rational
order-seven and order-eight seeds from our existing Lean certificates:
[order seven](../../lean/RKCert/ReviewedNative/ERK7FactorialNine.lean)
and [order eight](../../lean/RKCert/ReviewedNative/ERK8FactorialEleven.lean).
For the latter two, the derivative-system ranks are 38 of 45 free
directions and 57 of 66 free directions, respectively. All 85 and 200
rooted order conditions hold after the lifts. For order six, the
seven-stage Butcher seed has derivative rank 24 in 28 free directions.
The rational base defects at the next grade remain nonzero in every
residue field of a nonzero rational algebra, proving exact order.

For a concrete compact example at order four, use the classical
3/8 method and
\[
 D=
 \begin{pmatrix}
 1&0&0&0\\
 -2&1&0&0\\
 0&0&1&0\\
 4&0&-6&1
 \end{pmatrix},\qquad \mathbf e=\mathbf 0.
\]
All eight conditions hold in the square-zero coefficient algebra.
The order-five bush cleared residual has constant part \(1/54\).
This tableau and the first three displayed minima hold even over
every nonzero commutative unital ring with \(p!\) invertible and a
prescribed nonzero square-zero diagonal. Their rational denominators
are paid by \(p!\), and the tall tree of order \(p+1\) remains
impossible after residue reduction because \(s=p\).
For orders five through eight, the exhibited corrections use
additional primes; the universal paid-ring extension has not been
established here.

## Reproduction

Run `node solve.cjs` to generate the rational derivative systems,
their exact ranks, and the corrections via elimination.
Run `node replay.cjs` to verify the embedded witnesses independently
using direct arithmetic over \(\mathbb Q[\gamma]/(\gamma^2)\).
There are no package dependencies. The latter enumerates 1, 1, 2, 4,
9, 20, 48, 115, and 286 rooted trees in grades one through nine,
checks every cleared-order equivalent rational identity through the
required grade, and exhibits a genuine rational defect at the next
grade. The standard classical seeds in the generator include the
tableaux recorded by [NodePy](https://github.com/ketch/nodepy/blob/master/nodepy/runge_kutta_method.py).
