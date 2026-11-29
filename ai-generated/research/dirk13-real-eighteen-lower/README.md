# Eighteen stages are necessary for ordinary real DIRK order thirteen

Let A be any real lower-triangular s×s matrix, b any real output
vector, c=A1. If the rooted Runge–Kutta conditions through order
thirteen hold, then **s≥18**. No diagonal restriction, stage-time
ordering, weight sign, distinct-site assumption, stage-order
hypothesis, or special block architecture is imposed. This proof
also rules out order greater than thirteen at smaller width since
the same initial rooted conditions must hold. It is a **lower**
theorem: it does not construct an eighteen-stage tableau or
independently certify the previously tabulated upper endpoint.

## Short dependency dispatch

1. The existing [unrestricted lower baseline](../../lower-bounds/characteristic-zero/dirk_order13_weighted_reverse_nonlocal_and_compound_pencil_forbids_sixteen_20261123.md)
   excludes s≤16. It suffices to consider s=17; its last output
   is nonzero since a trailing zero could be removed.
2. The [complete non-C(2) exclusion](../dirk13-real-seventeen-forces-c2/README.md)
   forces Ac=c²/2. Briefly a nonzero quadratic forward defect
   would saturate the late grade ranks, giving D₁=D₂=0 and
   opposite minimal cubic one-mark dimensions 1,2,3,4. The
   physical signed [large](../dirk13-real-nonc2-three-reverse-clocks/README.md)-
   and [small](../dirk13-real-seventeen-forces-c2/README.md)-support
   theorems exclude that flag, including verticals and unequal
   repeated directions.
3. In C(2) the first physical row really is zero.
   The existing [universal grade-six surplus](../../lower-bounds/characteristic-zero/dirk_universal_grade_six_surplus_from_genuine_closed_bridges_and_origin_jets_20261123.md)
   already gives f₆≥5 (also independently proved by a forward
   cubic-flag argument). If f₆≥6, the anchored scalar Gram and
   saturated terminal-cardinal argument contradict the nonzero
   final weight. If D₁=D₂=0 at f₆=5, the 15 strictly interior
   coordinates, the two endpoint-restricted pure spaces and
   six-dimensional opposite scalar Gram again give that same
   impossible minimal cubic flag. The [essential-adjoint proof](../dirk13-real-seventeen-c2-essential-adjoint/README.md)
   contains both endpoint injections, no-stall, and the exact
   order-13 degree ledger. It follows that f₆=5,f₇=6 and
   dim E₆,…,dim E₁₀=12,13,14,15,16.
4. The [exact causal rank-one surgeries](../dirk13-real-seventeen-terminal-must-miss-one/README.md)
   normalize D₁=0 without changing the true clocks or rooted
   order and show c_s≠1. In this representative, in physical
   reverse order, v=b, Y=diag(1−c), N=Aᵀ after reversal, and
   d=N(Yv)−vY²/2 has first component v₁Y₁²/2≠0.
   The [quadratic flag reduction](../dirk13-real-seventeen-quadratic-adjoint-flag/README.md)
   gives full marked ranks 1,2,3,4,5 in grades 2 through 6.
   A localized quotient excludes invariant M₃, two detectors
   exclude invariant M₄ and M₅, and a delayed cubic-head repair
   handles a singleton quadratic label. Thus d has at least five
   distinct supporting numbers and M_j=dP_(j−2), j=2,…,6.
   These are true signed linear one-mark identities, not an
   assertion that a reversed RK tableau has full rooted order.
5. The opposite ten reads now follow, with zero-grade clock
   multiplication interpreted componentwise:

       N(vP)=v JP+d T(P),   deg P≤5;       N(dQ)=d U(Q),   deg Q≤3.
       T1=0, T(Y)=1, deg T(Y^k)≤k−1 (2≤k≤5), deg U(Y^k)≤k+1.

   The genuine F₆→F₇ unit gain and Hermite refund give
   F₇=F₆+CF₆. The fixed degree-seven forward H(c)∈F₇ from
   the anchored 7+5 test therefore satisfies bH(c)=dR₅(1−c):
   for every f∈F₆, b f annihilates E₆ and hence equals dP₄.
   H(1)=1 in its integer normalization. Thus at Y=0 every
   physical pair (v,d) lies on ONE line, with no nonzero
   pure scalar pair. Old physical quadrature supplies at least
   seven distinct scalar labels and zero sums of d,Yd.
6. After omitting only zero/proportional earlier observations
   at the same clock in this linear read system, the first
   nonzero scalar is the true first reverse row and normalizes
   to clock 1 and head/scalar 1/2. A first vertical after only
   that label violates the T(Y−1)=1 test. A second independent
   direction at an old proper site with at most three distinct
   scalar labels on the prefix violates its degree-five hull
   test; zero cannot support a plane. Therefore the second
   observation must be regular, distinct, with nonzero head.
   If the third is regular then the [arbitrary three-regular
   theorem](../dirk13-real-quadratic-three-regular/README.md)
   closes ALL continuations (allowing a zero second or third
   clock, an exceptional fourth slope at infinity, and an
   attempted subsequent same-clock independent line). If the
   third is vertical the independent [arbitrary first-vertical
   theorem](../dirk13-real-quadratic-third-vertical/README.md)
   likewise closes ALL continuations. All future zero/proportional
   observations alone leave too few true scalar labels. These
   exhaust the cases, proving the stated lower bound.

The intermediate seven-Radau-site and low quadratic-label censuses
are useful separate results but are not additional hypotheses of
this unrestricted conclusion. The ten-read algebra does not
suppose that the last or any other non-ghost stage has positive
weight.

## Ordered-field corollary and verification status

The same lower bound holds over **every ordered coefficient field**.
For any fixed s≤17 the finitely many rooted identities at order
thirteen are polynomial equations over the rationals. A solution
over an ordered field remains a solution in its real closure;
by completeness of the theory of real closed fields, the same
existential sentence would hold over the reals, just ruled out.
This corollary is not an upper bound over each ordered field.

The sibling packets give exact symbolic computations over rational
function fields and separate exceptional-fiber checks. The
stock-Lean file here certifies the decisive three-moment quadratic
clock Gram, with exact determinant 5 after scaling by 60, and
the algebraic no-plane implication at zero. The complete
tableau-level lower theorem is a mathematical proof with
reproducible exact replays; it is **not** yet an end-to-end native
Lean theorem.
