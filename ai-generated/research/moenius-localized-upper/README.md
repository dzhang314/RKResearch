# Localizing the asymptotic upper construction at p!

**Status.** Written proof, not Lean-formalized. Uses the rational
local-block, joining, and adjoint endpoint constructions of Marlon
Moenius (December 2026), with the reduced degree observation in
the finite upper refinement.

Let R be any nonzero commutative unital ring in which p! is a unit.
For sufficiently large p, there exists an explicit order-p tableau
with coefficients in R and at most (4/3+o(1))p^(3/2) stages; the
little-o can be chosen independently of R. In conjunction with the
lower refinement this extends the Θ(p^(3/2)) result to this entire
domain, not just to fields of characteristic zero. It also applies
to DIRK, since its diagonal is allowed to vanish.

## Coefficient localization

It suffices to construct the rational tableau over S_p=Z[1/p!].
The denominator-cleared equations then hold in S_p by its injection
into Q and transfer along the canonical map S_p→R.

Use the half-order dense predictor and linear adjoint constructions,
with target order n≤floor(p/2). At any lift from k to n'=k+R,
choose R≤floor(k^(3/4)), use the degree-reduced local circuit with
N=n'≤p/2, and split R−1 into widths w≤w0=floor(sqrt(2N)).
For a local block choose a=ceil(sqrt(N/2)) anchors.

All sites of a single block can be chosen from a pool of at most
2a+w−1 points. Indeed the anchor-value algorithm uses groups of at
most a+w−1 points and the paired-digit recovery needs at most
2a+w−1 points including the anchors. Different groups inside a block
may reuse sites; only the pools of different joined blocks need be
disjoint. For B=ceil((R−1)/w0) blocks the union requires at most

    B(2a−1) + R−1
      ≤ 4R + sqrt(2N)+1
      ≤ 4(p/2)^(3/4)+sqrt(p)+1.

Here w0≥sqrt(2N)/2 and 2a−1≤sqrt(2N)+1 imply
(2a−1)/w0≤3 for N≥2, and width-one lifts require no circuit.
For p≥256 the last expression is less than p: divide by p, observe
each term decreases, and check at p=256 (128^(3/4)<40).
Choose all needed nodes from the p points i/p, 0≤i<p. Differences
of distinct points and all nodes belong to S_p, and nonzero
differences are units. This suffices for interpolation, anchor
evaluation, monic division, and the joining denominators.

The remaining scalar divisions in the local solver are by factorials
of integers at most w, digit indices at most N+w, and integration
denominators at most N+w. Since N≤p/2 and w≤sqrt(p), N+w≤p for
p≥256. The forcing interpolation and integration in the dense and
linear lifts similarly use at most p points and denominators at
most p. Differentiation, monic polynomial division, truncation,
and rational linear operations with already constructed coefficients
introduce no other primes in denominators.

The final adjoint pairing is the only additional degree issue.
Its individual integrals of products of the adjoint weight polynomials
and the forcing could nominally have degree greater than p−1.
Instead of integrating each polynomial exactly, use the linear
functional

    I_p(F) = integral_0^1 (F mod t^p) dt.

This has denominators at most p. It preserves the combined pairing
through grade p: the exact graded adjoint has its coefficient of
h^j of degree at most j, while the forcing has valuation at least
n+1 and its coefficient of h^r has degree at most r−1.
Consequently the coefficient of h^j in the product through j=p
has degree at most j−1. The approximate adjoint matches the exact
one at all grades that can influence this pairing. Thus truncating
before integration changes no coefficient of the required order.
Linearity makes this replacement compatible with the transposed
linear program.

The modified construction introduces no extra stages and can use
the same widths and asymptotic costs as Moenius's construction.
This yields the claimed leading upper constant 4/3 in S_p.
The finite exceptional orders p<256 can be covered by ordinary
Euler extrapolation with subdivisions 1,…,p, whose denominators
also lie in S_p. No uniform estimate with the improved finite
constant 5/3 over S_p is claimed here without separately checking
the finite schedules' site and integration bounds.
