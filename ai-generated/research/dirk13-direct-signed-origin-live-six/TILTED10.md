# A ten-row exact tilted real low bank with both reverse scalar gates

This is a constructive real **partial tableau**, not a 17-stage
ordinary order-13 solution. It builds the zero origin, one dirty
row, one weighted anchor and all seven distinct ghost rows. It
also certifies the nine-site signed scalar rule, the two genuine
reverse cubic scalar conditions and the full shared grade-six
ghost release. The seven other weighted rows and grade-seven
and higher causal actions remain unconstructed.

The generator is V=U+v from [TILT](TILT.md), not the pure
weighted U of [the earlier ten-row trial](EXTENSION.md). This
difference pays both XQ and X²Q conditions where the earlier
clock-repair trial still failed. The first six **normalized**
physical rows are from [README](README.md). The physical
anchor is now the exact negative rational a=−1/50: clocks and
normalized A entries are multiplied by a, which is permitted
for ordinary lower-triangular RK tableaux. Also fix normalized
ghost clock z7=−17/30 and fifth ghost amplitude h5=3/8. The
unknowns are z4,z5,z6,h4.

## Exact square removal in the fourth row

Let the new normalized clock be z and k=1/h_z.
In the formula for its five nonzero nondirty source taps,
specify moments as M0_m(z)+k M1_m(z)+delta_(m=5) e,
where e=lambda v_z/h_z is the normalized released E6
term and lambda is the live coefficient at the anchor.
As in [TILT](TILT.md) the corresponding A(zh)/h target is
S(z)+rho e with rho=nu/lambda (normalizations at this stage
are consistent). The exact same five-site cardinal recovery
therefore makes
A(zh)/h−z Ah/h−S(z)+zR(z)−rho e exactly

    q(z)+p(z) k+r e,

where r is a nonzero constant over Q(√6,√31). The moving
diagonal tap cancels out of this combination, even though
it does not cancel from the separate Ah read. Eliminate
e=−(q+pk)/r. Multiply the Ah read by its harmless nonzero
moving-clock factors and by k, and substitute this e. Its
remaining quadratic is A2 k²+A1 k+A0. The exact ring
calculation in tilt_ten.py proves

    A1²=4 A2 A0,
    A2=lc(A2) · z^4 (z−1)^4 (z+(1+√31)/10)²,   lc(A2)≠0.

Thus the exact equation on this bracket is the linear square
root k+A1/(2A2)=0. Testing instead the nearly zero original
quadratic yields a singular derivative and cannot justify
an interval contraction. The extra negative algebraic root
of A2 is explicitly avoided, not assumed impossible
throughout the chart.

## Four-dimensional guarded contraction

Use the anchored polynomial expression for Q and solve its XQ
equation exactly for gamma, as in TILT.md. Compute v from the
unique cubic formula with the first three releases zero.
The four equations are:

* The remaining X²Q scalar moment.
* The regularized fourth-row inverse-amplitude equation above.
* The fourth shared release equation e+(q+pk)/r=0.
* The fifth-row remaining nodal annihilator on its six ghost moments.

Formula and kernel proofs reduce the other low equations to
literal cardinal recoveries. The exact rational center, inverse
preconditioner and radius are recorded in tilt_ten.py. For
reference its center starts at approximately

    (1.165890950619390, 1.291465379985200,
     −0.173868868464358, −1.031630084681812).

No float test is used. With a fixed rational preconditioner C,
outward-rounded rational automatic differentiation on the
closed radius-10^−22 box proves

    ||I−C Df(box)||_infty < 1/2,
    ||C f(center)||_infty < radius/2.

Thus x ↦ x−Cf(x) maps the box into itself and contracts.
The first inequality also proves C invertible (I−C Df has
operator norm less than one at the center), so the unique
fixed point is a genuine zero of f. Operations are real
algebraic and the isolating box is rational, so the chosen
solution is algebraic. Interval arithmetic validates strict
guards, not equality by closeness.

The scalar solution has alpha∈(3.40,3.41), gamma∈(1.31,1.32),
and the actual XQ gamma pivot in (−0.10,−0.09) in the
normalized ghost functional. In particular this is not the
terminal-zero member of the earlier pencil. Seven opposite
sign brackets isolate the proper Q roots, including the
exact anchor −1/50. Both endpoints of the rule are separate
and all physical dirty/ghost clocks avoid every weighted
clock and one another. All seven amplitudes, U(a), H(0), H(1)
and inserted denominator guards are nonzero. The first
negative proper root in (−0.0246,−0.0245) is a non-anchor
site with nonzero true reconstructed g ordinate; this leaves
a valid planned last-proper ratio sigma from TILT.md. That
ratio is not yet an assertion about the actual Aᵀ of a
completed tableau.

## Literal rows and scope

At the isolated solution, recover the ghost tap moments
m'_0,…,m'_5 as in TILT.md. At four and five available
ghost sources, the solved annihilator equations make the
first four/five Vandermonde moments imply the rest. At
six use all six, and at seven use the first six with zero
self tap. The anchor, dirty and origin taps complete the
literal causal rows. The replay independently encloses
their row sums and all paid low births and low actions on
actual chronological coordinates. These independent
enclosures are checks, not the proof of equality.

Consequently this ten-row bank pays E1…E6 and the low
actions through the tilted D6, and the attached signed
scalar/g profile satisfies both scalar reverse cubic
conditions and the four required V moments. No weighted
completion, higher action closure, or unrestricted width
improvement is claimed. The nonzero gamma will give a
scalar order-14 bush failure if the remaining order-13
tableau can be completed.

Run `python3 -B tilt_ten.py` with SymPy after the prior packets.
