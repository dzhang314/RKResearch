# A strict order-sixteen explicit tableau needs 25 stages in characteristic 103

Over every field of characteristic \(103\), a strictly explicit
ordinary order-sixteen Runge–Kutta tableau needs at least 25
physical stages. It also follows for any nonzero commutative
unital coefficient ring of characteristic \(103\) with the
denominator-cleared rooted order conditions: reduction by any
maximal ideal gives such a field and preserves every condition,
strictness, and the width. This packet does not claim the floor
over all positive characteristics or an end-to-end Lean proof.

The [field-paid physical ingress](../erk16-paid-physical-weak-ingress/README.md)
earns the same two actual weak scalar packets at width 24, with
no exceptional physical-prime cases. Its midpoint count already
excludes smaller widths. The
[low-degree scalar arithmetic](../erk16-paid-low-degree-weak-ports/README.md)
excludes weak-four degrees through three and weak-five degrees
through two at every paid prime. The
[complete weak-five split-projective proof](../erk16-weak-five-quartic-split-projective/README.md)
directly excludes the higher weak-five scalar at 103: its integer
quotient filter is coprime modulo 103 and all 49 allowed parameter
pairs have no projective fibre over the algebraic closure.

The remaining quartic weak-four case is precisely the two
integer degree-280 determinant polynomials of the
[compound companion norm](../erk16-weak-pencil-exterior-power-exits/README.md).
The original leading-coefficient guards are units at 103.
The included replay verifies that their exact resultant modulo
103 is 40, nonzero. For completeness the cubic weak-five
companion comparison gives resultant 54 at the same prime.
Thus both necessary determinant zeros are impossible at any
root in any characteristic-103 extension.

The integer polynomials have degree bounds 280 and 120.
Since 103 is smaller than the first bound, evaluate the same
division-free determinant matrices instead in
\(\mathbb F_{103}[i]/(i^2+1)\). The polynomial \(i^2+1\)
is irreducible since \(103\equiv3\bmod4\).
Use the distinct nodes \(j\bmod 103+\lfloor j/103\rfloor i\)
for \(0\le j\le D\), where \(D\) is the applicable exact bound.
Newton divided differences over this field recover the full
polynomials by the bound. The replay verifies that every
coefficient lies in the prime field, checks the theoretical
leading term and another actual determinant sample, and
computes the two prime-field resultants without any loss of
degree. No dependence on an unknown solution lying in
the prime field is used.

All width-24 alternatives have therefore been exhausted.
This is an exact specified-characteristic strengthening of the
24-stage all-ring floor at order sixteen. The general
positive-characteristic exceptional set remains a separate
arithmetic problem.
