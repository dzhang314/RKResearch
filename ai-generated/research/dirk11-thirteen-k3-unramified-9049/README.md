# 13-stage DIRK11 over the unramified degree-360 ring at 9049

Let D be the positive-leading degree-360 clock polynomial D360.
For 1 ≤ e ≤ 4 let

    R_e = (Z/9049^e)[Z] / (D(Z)),

where the leading coefficient is a unit and D is made monic. All
twelve tied-clock reconstructions have exact order 11 in 13
ordinary DIRK stages over R_e, and hence over every nonzero
commutative R_e-algebra. In particular R_1 is the field with
9049^360 elements. This is not a construction over the prime
field F_9049 or over arbitrary rings of either characteristic.

## Reconstruction and exact order check

The [clock-field packet](../dirk11-thirteen-k3-clock-field/)
proves irreducibility of D modulo 9049 and gives the root seed
for a, p₀, r, s, τ. The ordinary cubic has three distinct roots
in R_1. In the replay their constant coefficients are 2513, 1608,
78; the two Radau ratios are 7375 and 3485 in R_1. The replay
independently validates the supplied roots by polynomial evaluation.

At higher precision, simple roots are lifted in sequence by a Newton
correction. The modulus is the integer D reduced and made monic
at that precision, not a coefficientwise lift of its residue.
Scalar inverses are Euclidean. For quotient elements, invert first
in the residue field and double the inverse precision by Newton iteration; the
product with the original element is checked to be exactly one.
All twelve choices then use the same quotient, combining six
ordered old-root choices with two Radau orientations. The
reconstruction checks the extra V moments, zero fourth reversed
diagonal, lower triangularity and actual row sums. In physical
indices the clocks of stages 2 and 5 agree; the first diagonal
is zero and the second is a unit.

The forest calculation works over both rings, not just the field.
Represent a forest by an augmented vector of length 14: thirteen
stage coordinates, then the product of inverse tree factorials.
A degree n−1 forest (u,v) makes a branch (Au,v/n) of degree n;
forests combine by coordinatewise multiplication. By induction all
forests of a given degree are spanned by products of the branch
and complementary forest generators. At each degree the verifier
checks span inclusion by elimination using **unit** pivots. If a
remainder has no unit pivot but is nonzero, the replay fails; it
does not discard it by reducing modulo 9049. On the full degree
n−1 span the order condition is the linear read bᵀu = v/n.
Thus the span checks through degree 10 imply all 3,047 rooted
equations through order 11. The order-12 tall defect has nonzero
residue norm at all twelve choices, so it is a unit at all four
precisions and remains a unit over every nonzero target algebra. The first orientation
at precision four agrees with the published precision-two literal in
all 195 matrix, weight and clock coordinates after reduction.
The independent Python replay enumerates rooted trees by leaf
grafting for the selected literal at both exponents two and four.

In characteristic 9049 each tableau generates the full field:
the physical ninth clock recovers z = 1−c₉. Its 360 Frobenius
conjugates have distinct ninth clocks, and the twelve ordered
choices at each such clock are distinguished by the old labels
and the Radau ratios. This gives 4,320 distinct ordered tableaux
over the field. It does not assert minimality over this domain.

## Towards the characteristic-zero theorem

All twelve completions of the candidate clock field above 9049
use the same unramified degree-360 base: the simple old cubic
and Radau pair already split in its residue field. If D₀ is a
common nonzero algebraic-integer denominator for the exact entries
of A and b in the candidate number field, the normalized tree
defect at grade n clears to the algebraic integer

    E_t = D₀^n (γ(t) bᵀΦ_t(A) − 1).

If M ≥ 1 bounds the conjugate absolute values of D₀ and all
entries of D₀A and D₀b, then each conjugate of E_t has absolute
value at most (n!·13^n + 1) M^n. The degree-n homogeneous tree
read has at most 13^n stage assignments. If the cleared defects
vanish to precision j at all twelve primes over 9049, their norms
are divisible by 9049^(4320j). Thus precision satisfying

    9049^j > (11!·13^11 + 1) M^11

would prove exact order through eleven. A separate absolute Weil-height calculation gives a concrete, but
conservative, cutoff without choosing D₀. If a nonzero residual α
vanishes to precision j at all twelve primes, then
h(α) = h(1/α) ≥ j log₂(9049): the weights of the twelve places sum
to one. The clock height inputs are checked by integer Graeffe
transforms, Jensen's and Mahler's inequalities, and cleared coefficient
bounds. The factored tableau replay tracks coefficient 1-norm and
multidegree, giving h([1:A:b]) ≤ 222,141 bits. In grade n the order
residual is homogeneous of degree n after homogenizing with the
leading coordinate 1. Its coefficient sum is at most n!·13^n+1,
so its height is at most **2,443,617 bits** for n ≤ 11.
The exact comparison 9049^1000 > 2^13143 therefore makes
**185,926 digits** sufficient. The cutoff applies to an exact
candidate and all twelve local reductions of that same candidate.
It is not claimed that such a run is practical; exact scalar
reconstruction is the preferred use of the finite data.
The four digits checked here do not prove real order.

## Replay

From this directory with Node.js:

    seed=../dirk11-thirteen-k3-clock-field/seed-9049.json
    RK_EXPONENT=1 node replay.mjs "$seed"
    RK_EXPONENT=4 node replay.mjs "$seed"

Optional argument 0 through 5 selects one permutation and both
Radau orientations. Environment variable RK_LITERAL records
the first orientation of permutation 0 in the requested file.
Check the supplied literal independently with Python and
`python-flint==0.9.0`:

    python3 -B verify_literal.py selected-9049-power2.json
    RK_EXPONENT=4 RK_LITERAL=/tmp/candidate-e4.json node replay.mjs "$seed" 0
    python3 -B verify_literal.py /tmp/candidate-e4.json
    python3 -B clock-height.py
    node height-replay.mjs replay.mjs

These are exact arithmetic certificates and mathematical transfer
arguments, not a new end-to-end Lean theorem. The real DIRK11
interval remains 13–14 stages.

The [integral-trace reconstruction](TRACE-RECONSTRUCTION.md) gives
exact algebraic a and p₀ and independently checks their two cleared
equations. It also supplies attainable precision targets for the two
remaining marked ghost scalars without claiming their reconstruction.
