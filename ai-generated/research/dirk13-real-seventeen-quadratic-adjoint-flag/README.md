# The only remaining normalized 17-stage real DIRK13 has a five-clock quadratic adjoint flag

Begin with any putative real order-13 ordinary DIRK in 17 stages.
Use the [order-preserving last-row surgery](../dirk13-real-seventeen-terminal-must-miss-one/README.md)
to set D₁=0, leaving b and all true clocks unchanged. In this
representative D₂ must have nonzero entries at **at least five
distinct numerical reflected clocks**. This statement is not about
the original unsurgered D₂. It supplies the full quadratic signed
flag below; unlike the previously excluded cubic flag, its first
physical reflected clock is nonzero.

In reversed physical chronology set v=b, Y=diag(1−c), N=Aᵀ
with the corresponding simultaneous index reversal,
D_j=N(Y^(j−1)v)−vY^j/j, d=D₂. At the very first reverse row,
Y=t≠0, v₁=b_s≠0, N₁₁=t, d₁=v₁ t²/2≠0. The numerical subscript
d₁ here means the first component of d=D₂, not the identically
zero first adjoint D₁.

Let M_j be the actual full grade-j pure one-mark spaces. By the
[ordinary staircase](../dirk13-real-seventeen-c2-essential-adjoint/README.md)
they lie in Ann E_(12−j), of ranks j−1 for j=2,…,6. M₂ contains
d≠0. No step M_j→M_(j+1) in that range can stall: the common space
would be N,Y-invariant, contain both D₂ and D₃ (D₃ is in M₃
also for a stall at j=2), and be killed by coordinate summation.
In the causal same-clock-pivot quotient, the nonzero first coordinate
of Yv survives somewhere by sum Yv=1/2, and D₂,D₃ vanish there,
forcing its diagonal to equal y/2 and y/3. This is the usual
[reverse quotient lemma](../../lower-bounds/proof-dependencies/dirk_reverse_quotient_independent_audit.md).
Thus dim M_j=j−1 for j=2,…,6, and these are the actual containing
annihilators, not speculative single-head models.

## Invariance at grades 3,4,5 is impossible

The [signed two-detector argument](../dirk13-real-seventeen-forces-c2/README.md)
excludes Y-invariant M₄ or M₅ at their next single gains; it never
needed the special starting index of a cubic defect. M₃ cannot
be Y-invariant either, by the following slightly different refund.

If U=M₃ were invariant, take h∈M₄ outside U. Forced
noninvariance of M₄ and M₅ and the unit increments yield

    M_j=U + h P_(j−4),                j=4,5,6.

Localize U by the numerical Y and use echelon basis elements
at distinct chronological pivots within each same-site block.
Write π for cancelling those pivot coordinates then deleting them
and E for reinserting zeros. Q=I−Eπ projects onto U, commutes
with Y, and is lower triangular (each pivot subtraction changes
no earlier retained row). Thus N'=πNE is causal, Y'π=πY,
v'=πv, h'=πh. Summation is unchanged on projected errors and
scalar polynomials because SUM kills U. For any physical z,

    N'πz=πNz−πNQz.

The latter correction is in π N U⊂πM₄=span(h'). Expanding
K=YN−NY−N² in the same way gives corrections in the sum of
π N U, π Y N U, π N² U, hence in πM₅=h'P₁(Y'). This includes
pieces πNQNz and πNQNQz, both already in πNU. The genuine
primitive on vP−hq for degrees m=3,4,5 and its scalar commutator
for m=3,4 now have exactly the projected head bounds h'P_(m−3)
and h'P_(m−2). These are the hypotheses of the [weighted grade-four
four-knot theorem](../../lower-bounds/proof-dependencies/dirk_multigrade_confluent_cut_rank_and_weighted_reflection_20261123.md).
It forbids four distinct proper nonzero scalar sites in the quotient,
contradicting its still-exact quadrature. This proof projects a
possibly two-dimensional U, not a false true RK fold.

If the actual d has r=2,3,4 supporting labels, dP_(r−1) has rank
r, fills M_(r+1), and is Y-invariant by the r-site hull. These
three possibilities are therefore impossible.

## A singleton quadratic label: delayed exact causal repair

Suppose d is supported only at t (it has nonzero first component).
Then Yd=t d. Write ρ=2/t²,

    z=v−ρd,              h=(N−t I)d.

Both are zero at the first coordinate. The invariances excluded
above imply M_j=span(d)+h₀ P_(j−3) for j=3,4,5,6, where h₀ is
any nonzero terminal-zero member of M₃ (remove its d part at
the true first reverse row). Every terminal-zero member of M_j
therefore belongs to its h₀ band, as the entire band vanishes
at the terminal while d does not.

If h≠0 it is such a generator h₀. The true relations are

    Nz=Yz−ρh,             N(Yz)=Y²z/2−ρt h.

For k=2,…,5, N(Y^k z)−zY^(k+1)/(k+1) is in M_(k+1):
it is the old scalar residual minus ρ t^k Nd plus
ρ t^(k+1)d/(k+1). Every such expression is terminal-zero and
thus lies in hP_(k−2). Similarly N(Y^m h) belongs to hP_(m+1)
for m=0,1,2. These index savings use Y^k d=t^k d exactly; they
are not asserted for a spread-out quadratic head. Also SUM
zY^k=1/(k+1) through k=10 because d kills E₁₀, and h,Yh have
zero sums.

Adjoin one synthetic scalar origin preceding every real observation:
its z=1,h=0,Y=0, its row and incoming column of N are zero, and
give it coefficient zero in the external summation functional.
All displayed scalar/head identities still hold there. Choose the
first real coordinate w with Y_w z_w≠0, which exists by the
scalar moment. Through the strictly preceding prefix h is zero
by the second scalar read: Yz is zero there, including the
synthetic origin, tρ≠0, and Y²z is zero as well. Define a linear
functional ℓ using just the synthetic scalar origin and the w
coordinate by ℓ(z)=1, ℓ(Yz)=t. For example its coefficient at w
is t/(Y_w z_w) and its coefficient at the origin is 1−t/Y_w.
Set N*=N+ρ h ℓᵀ. This is causal because h is zero strictly before
w and ℓ uses nothing after w. The first two corrected scalar reads
are exactly N*z=Yz, N*(Yz)=Y²z/2. Every remaining read changes
only by a constant multiple of h, so all their displayed polynomial
degree bounds persist. In particular the new cubic residual is κh
for a constant κ, and κ cannot vanish: D₂*=D₃*=0 would force
diagonal Y_w/2 and Y_w/3 at the first nonzero Yz. Rescale the
new head to κh. This gives the *exact* canonical nine reads of
the [general-functional cubic chronology](../dirk13-real-forward-grade-six-four-impossible/README.md).

If instead h=0, choose h₀ as above; then the first two scalar
reads on z are already exact. For k≥2 the same terminal-zero
calculation gives residuals in h₀P_(k−2), and N(Y^m h₀) has its
required terminal-zero bounds. The cubic coefficient is again
nonzero by the same earliest proper scalar test. Adjoin the same
zero-weight synthetic origin with h₀=0; no correction is needed.

In BOTH cases scalar moments are only claimed through ten after
subtraction. This suffices for that cubic chronology's proof:
every finite closed nonmonomial prefix in its chronology has at
most FIVE scalar labels (including its true or synthetic origin);
the square of a ≤5-site hull has degree ≤10. The alternative
monomial ending contradicts the signed zero sums of the restored
cubic head or its Y multiple using scalar moments of degree ≤4.
Thus the impossible cubic flag excludes even r=1. The synthetic
construction is a linear test system, NOT an alleged new order-13
RK tableau, and its added zero weight does not enter a physical
surgery on the candidate.

## The genuine residual system that remains open

For r≥5, the independent dP_(j−2) already fill every M_j, 2≤j≤6.
Hence in the true reversed chronology

    Nv=vY,       N(vY)=vY²/2+d;
    N(vY^k)−vY^(k+1)/(k+1) ∈ dP_(k−1),       k=2,3,4,5;
    N(dY^m) ∈ dP_(m+1),                        m=0,1,2,3.

These are ten true signed vector reads with a nonzero reflected
first clock and a quadratic, not cubic, head. The unrestricted
C(2) candidate with this flag remains unexcluded by this packet.
