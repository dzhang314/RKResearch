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
also lie in S_p. The following section verifies the finite schedules as well.

## Uniform finite constant 5/3 over S_p

The same localization applies to the improved finite count in the
companion upper-refinement note, for every order. Write m for the
target order of a single primal or adjoint lift, so m≤floor(p/2).
The total word width W=m−k−1 is at most m. At most two local blocks
are joined, each with a=max(1,floor(sqrt(floor(m/2)))) anchors in
the finite recurrence. Their disjoint site pools need at most
4a+W−2 points. For m≥2, 4a≤m+2 since 2a²≤m and
2a²+2−4a=2(a−1)²≥0. Hence at most m+W≤2m≤p sites
are needed. A width-one lift uses only forcing interpolation.

For the analytic schedule from 3j² toward 3(j+1)² (j≥3), use the
partial final lift rather than extend beyond the half-order target.
Take at most two widths whose sum W≤6j+2 and a=j+1 anchors.
The site count is at most 4a+W−2≤10j+4≤6j²≤2m≤p.
The partial count is bounded by the full-lift count since the cost
is nondecreasing in its positive widths and target degree. For all
these blocks, factorials, digit indices, and anchor integration
denominators are at most N+w≤m+W≤2m≤p. The same p-node grid
and final truncated endpoint functional apply.

Thus the exact same 5/3 finite bound is valid over S_p for all p,
and hence over every nonzero commutative unital ring where p! is a unit.
For p=1 the explicit Euler tableau needs no divisions.
The tall tree condition proves that the unit hypothesis is necessary
for *any* order-p tableau, regardless of sparsity.
