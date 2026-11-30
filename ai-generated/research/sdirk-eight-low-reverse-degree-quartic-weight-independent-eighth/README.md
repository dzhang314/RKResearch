# Lower reverse degree: the quartic and the zero-adjacent quintic are impossible at an actual silent eighth

Over any characteristic-zero field consider a strict ten-stage SDIRK tableau of order ≥8 whose physical first is ordinarily and reversely silent and is the **only** row of nonzero quadratic defect. The nine nonfirst clocks are pairwise distinct; eight stages carry nonzero ordinary weights and the other ordinarily silent, **actually reverse-live** stage is physical eighth. Let S,T be the nine-site numerators of the [true Padé construction](../sdirk-eight-silent-one-nine-site-pade/README.md), not independently reduced rational profiles. When **0≤deg T≤1**, neither of the following is possible, for either literal opening:

* deg S≤4, including an ordinary shared zero of S,T;
* S a genuine quintic proportional to (X−ρ)L₄.

This is not a proof for a general mixed quintic, another silent placement, or the unrestricted real interval **10–11**. It uses no equal-original-terminal-weight premise.

## Actual signed data; two different cofactors

Write D for the monic polynomial on the **eight ordinary** pegs, I(Yʲ)=1/(j+1), L=L₄ the shifted monic fourth Legendre polynomial, P=L₅, and W(A)=I_Y[(A(X)−A(Y))/(X−Y)]. The nine-site identity is S(e)=T(e)hₑ even at an ordinary hole. The reverse-live silent eighth is the unique root of the nonconstant affine multiplier in bᵢhᵢ=wᵢP₁(cᵢ); T(e)=D₉′(e)wᵢ, with D₉=(X−c₈)D. Cancel just the physical difference e−c₈ at each ordinary peg to get **bₑhₑD′(e)=μT(e)**, μ≠0. Harmless powers of γ in h,w change only μ. Degree-seven quadrature gives W(D)(e)=bₑD′(e). Therefore

    S W(D)−D W(S)=μ T².

At the eight ordinary pegs both sides agree without division by T or h. The left side has degree ≤4: it is the polynomial part of D(X)I(S(Y)/(X−Y))−S(X)I(D(Y)/(X−Y)), where the first three moments of S vanish. The right has degree ≤2 here. For deg S≤4 the third moment also vanishes: X³S has degree ≤7 and the actual quadrature sum of X³Th is zero by the defect moments through four. Since S≠0 the [Padé orthogonal basis](../sdirk-eight-silent-one-nine-site-pade/README.md#three-scalar-numerators) forces S=σL, σ≠0. Write Q=T/σ, so Qh=L on all nine pegs. The consecutive identity L W(P)−P W(L)=1/44100 gives, by eliminating W(L) from the two identities,

    D = λ Q²P + L R₄,     λ≠0,    deg R₄≤4.

More explicitly D=44100 (μ/σ) T²P+44100 L[D W(P)−P W(D)], and replace T by σQ. The degree bound follows after subtraction from monic degree eight. The leading term of R₄ need not be zero. No factor X−ρ is present in this case.

In contrast, for S=σ(X−ρ)L, W(S)=σ(X−ρ)W(L) because I(L)=0. The signed identity forces X−ρ to divide T². A nonzero constant T is impossible, and an affine one is ν(X−ρ) with ν≠0. Away from ρ, h=(σ/ν)L. The silent eighth has T(c₈)≠0. At an ordinary clock ρ the possible discrepancy is the **only** one in the ordinary moment sum Σ b(h−σL/ν)=0; its weight is nonzero, so the same formula holds there. This proof does not assign a continued value at a removable singularity. The two pure-profile quartics below then suffice; no nodal cofactor from the first branch is imported here.

## Correct physical head, terminal and fifth

Put g=γ, 2v²=1; normalized head clocks A=2+2v, B=2−2v (star) or 3+4v (arithmetic), with m=0 or (1+6v)/2 respectively. Their actual amplitudes are hA=(A−1)/2, hB=(B−1−m)/2, both nonzero. Put x=1−g, c=x−gu, k=1+2u−u², u³−4u²−u+2=0. The [corrected rear](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md#what-the-actual-reads-give) gives the actual 2h(c)=kh(x), not an unweighted nodal derivative comparison. If h∝L, symmetry L(1−Z)=L(Z) gives two degree-four parents

    (A−1)·70L(Bg)−(B−1−m)·70L(Ag)=0,
    2·70L((1+u)g)−k·70L(g)=0.

At (p,v,u)=(1031,752,316) both keep degree four and their full resultant is **929** on the star and **394** on arithmetic. At (1129,203,238) the corresponding values are 460 and 266. The defining quadratic and cubic are disjoint irreducibles over Q (coprime degrees; rational-root test for the cubic), and these residues are simple. The indicated original resultant is thus nonzero in the full coefficient field, excluding every embedding. Independently the direct program computes its nonzero **exact norm to Q** after doubling the first parent, using the integral generator z=2v with z²=2.

For the quartic case set a=gA, b=gB and Δ=b−a. The actual Q has degree **at most** one and Qhat=ΔQ is its affine interpolant (b−X)L(a)/hA+(X−a)L(b)/hB. This covers constant Q without inverting its slope. The head and rear give Γ=2L(c)Qhat(x)−kL(x)Qhat(c)=0. Let s=c₄/g; its true H(s) follows from the three strict predecessor power moments with at most two nonfirst taps: writing the normalized clock Z and amplitude h,

    M₀=Z−1−2h,  M₁=Z²/2−Z−2h,  M₂=Z³/3−Z²−4h/3,
    M₂=(A+B)M₁−AB M₀.

The resulting H is cubic with fixed unit denominator −4/3+2(A+B)−2AB. The original fourth equation [ΔL(gs)−H(s)Qhat(gs)]/[(s−A)(s−B)]=0 has degree at most two. The pads are earlier physical clock gaps, not a division by the fourth amplitude.

For y=c₅/g use the [true rank-only fifth law](../sdirk-eight-quadratic-quintic-zero-adjacent-weight-independent-eighth/README.md#a-true-fifth-stage-determinant-supplies-the-missing-finite-parameter). The four columns h, Xh, A′h, τ₄ lie in the true pure-four flag; its dimension is four and it contains the first coordinate axis, so their restriction to nonfirst rows has rank ≤3 **regardless of deg T**. Here A′ is the tableau divided by g, X is the normalized clock and τ₄=A′X³−X⁴/4. On physical 2–5 the resulting determinant vanishes. Multiply the fifth row by Qhat(gy); all its entries are affine in h₅ by the three predecessor moments, so replace h₅Qhat(gy) by ΔL(gy) even if both vanish. After removing the three earlier pads (y−A)(y−B)(y−s) the remaining polynomial J has nominal degree two. No independent mixed graph, fourth nonhole or fifth slope was assumed.

## An incompatible actual fifth root

Over every retained finite fourth component the five pegs e=a,b,c,x,gs are distinct and all five L(e) are units. This is tested **after** obtaining the full Γ and fourth parents, not used to omit a shared fourth. Let N₅ be their monic product and W=Qhat²P. The five values W(e)/L(e) determine the unique degree-at-most-four polynomial R. The physical signed cofactor above forces L R−W to be a nonzero scale of D: normalize the coefficient of W to −1, legal since λ and Δ are nonzero. Thus the actual ordinary fifth must zero

    K(y)=[(L R−W)/N₅](gy),   deg K≤3.

This is precisely the pure slope of the old affine-in-ρ cofactor, but here it is a **standalone actual nodal condition**, not a coordinate to be divided or fitted. Every residue field of every Γ factor retains the full fourth degree two. On every fourth, J keeps degree two and the **fixed (2,3)** resultant of J,K is nonzero. The source computes it as lc(J)³ times the norm of K modulo monic J, also valid if K drops degree. There are 18 fourth conjugates over each chosen base place and head. The CRT receipts combine true leading coefficients, legitimate interpolation gaps and L-values, the resultant and the squarefree derivative of Γ; no residual candidate is discarded.

For the original-field implication, a hypothetical g is algebraic and integral at a prolongation of the selected place by the full ninth degree of Γ. Each possible reduction preserves the full fourth leading degree, so s is integral too. Its reductions have the five distinct pegs and unit L, so the actual R and every coefficient of J,K are integral there. At an actual y the fixed Sylvester determinant must vanish in characteristic zero, even if y itself failed to reduce; its nonzero residue is the contradiction. No tableau tap, weight, or uncalibrated amplitude is presumed to reduce. Both head signs and every rear embedding follow by the original coefficient-field conjugacies.

## Replays and formal scope

With python-flint 0.9.0 from this directory run `python -Bu certify.py`, then `python -Bu direct.py`, and `python stock.py /absolute/path/to/lean EMPTY_DIRECTORY`. The main calculation imports only the genuine original front/terminal/fourth inputs, rank-only fifth determinant and finite-field arithmetic from the [published weight-independent zero-adjacent source](../sdirk-eight-quadratic-quintic-zero-adjacent-weight-independent-eighth/source.py). It does not call any endpoint derivative or the previous fit for ρ. The direct control at 1783 and 65521, both signs and heads, rebuilds Γ, derives H from trial actual fourth amplitudes 0 and 1, and constructs J from literal predecessor-tap sums and seven checks. Instead of fitting R at five pegs it tests all six ordinary-site columns L(e)·(1,e,…,e⁴), Qhat(e)²P(e) at each possible genuine fifth. All 36 weighted fifths per label and prime give nonzero determinants, independently and without dividing any L(e). The pure-profile original integer norms are also recomputed from scratch. The eight kernel proofs in the [module-first, Init-only portable certificate](../../lean/RKCert/ReviewedNative/SDIRK8LowReverseQuarticWeightIndependentEighth.lean) check source-bound, carry-free Bézout receipts, not an end-to-end formalization of the RK extraction.
