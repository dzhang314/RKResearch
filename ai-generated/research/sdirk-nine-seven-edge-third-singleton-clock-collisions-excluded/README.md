# The ordinary third singleton does not repeat a first- or second-height clock

Consider an ordinary order-nine strict SDIRK tableau over a characteristic-zero field, width at most thirteen, exact active dependency depth seven, ordinary cubic pure rank two, k=3 its ordinary singleton, and ordinary first-pair parameter B=β≠0. **Its singleton shift c=3q differs from both first and both second shifts.** This is an exclusion of two concrete physical coincidence faces, not the entire third-singleton case. It makes the two specific polynomials H₁(c), H₂(c) below nonzero; it does not establish disjoint first and second pairs, nonzero individual output weights, or any condition on the opposite pure rank or on the unrestricted 13–14 interval.

We first derive small exhaustive equations for the early clocks using only true cardinal polynomials. Then we will show each remaining original field candidate fails at the fifth height, with the two individual rows at a repeated clock kept separate.

## Original prefix and distinct roles

Use N=A/γ−I, h=N1, Fⱼ=Nʲ1, Rⱼ=bᵀNʲ, T=1/γ=7q+2, and the irreducible degree-eight field K=ℚ(q) from the [shifted diagonal proof](../sdirk-nine-seven-edge-ordinary-rank-two-first-slack-excluded/README.md#exact-first-slack-prefix-and-a-genuine-square). Write e=2d for the actual ordinary doubled quadratic defect. Write D=2δ for its common value on the second pair. By [the regular second-defect guards](../sdirk-nine-seven-edge-third-regular-second-defects/README.md) and the [separate source-equality veto](../sdirk-nine-seven-edge-third-source-equal-second-defects-excluded/README.md), D≠0,B,1. These preclude no otherwise untested equality in this packet. The first pair are the two different nonzero roots of H₁=X²−2X+B−1; in particular B−1≠0. Each has e=B, while the source has e=1 and shift zero. The second pair are distinct, with monic H₂=X²−sX+P. They are roots of the monic original cubic obtained by dividing

    B C₃(X)+D k(X),    C₃=X³−6X²+3X+4,    k(X)=(4+B)X−4B

by B. This follows from the true height-two equations, not an ansatz for a third root. Write w for the remaining root, counting multiplicity: it may coincide with either physical second root. Vieta gives s=6−w, D=1+wP/4, and B[(s−2)P+24s−4s²−16]=16D. P≠0: a zero second shift in the original cubic would give D=1 (also its second F₂ would vanish). We do not presume w distinct when using these relations.

Write μ(f)=R₄ f(h) for the original scalar moments, μᵢ=μ(Xⁱ), W₀=R₄ at the source, Wc=R₄ at the physical singleton, and E=e at that singleton. The [height theorem](../sdirk-nine-width-thirteen-seven-edge-profile/README.md) gives c=3q, R₄ supported through c, and λ=R₄,c F₃,c≠0. In either collision, H₁(c)H₂(c)=0. The original scalar and marked grade-four cardinals give

    W₀(B−1)P = μ(H₁H₂);
    (1−D)(B−1)W₀ + (E−D)Wc H₁(c) = −D μ(H₁);
    (1−B)P W₀    + (E−B)Wc H₂(c) = −B μ(H₂).                 (1)

Here the second and third equations are R₄ applied to (e−D)H₁ and (e−B)H₂. All four physical rows in the pairs vanish in the *appropriate* cardinals even if other clocks match. If c were in both pairs then B=1+2c−c², k(c)=−C₃(c), and the second cubic at c gives (B−D)C₃(c)=0. Original gcd with the diagonal polynomial gives C₃(c)≠0; B≠D was already paid. So the two following cases are disjoint.

## Case 1: c is a first shift

Now B=1+2c−c² is fixed in K. Use the first two equations of (1) to eliminate W₀. Since 1−D=−wP/4 and P≠0, the exact result is

    μ(XH₁) w² + [μ(X²H₁)−6μ(XH₁)]w −4μ(H₁) = 0.            (2)

The leading coefficient and discriminant are units in K, checked by original-field Euclid. Also the original norm of k(w) against (2) is nonzero (the resultant with the full original linear polynomial), so the reconstruction D=−B C₃(w)/k(w) has no missing pivot; P=w²−6w+3+(4+B)D/B. We need not assume the quadratic irreducible: we keep both roots in every residue fibre. Formula (1) gives W₀=−Dμ(H₁)/[(1−D)(B−1)].

## Case 2: c is a second shift

Let z be its **other physical** second shift, not the unoccupied root w. The first and third equations in (1) give μ[(X²−2X−1)H₂]=0. Thus

    z=μ[X(X−c)(X²−2X−1)] / μ[(X−c)(X²−2X−1)].

The original denominator is a unit of K. Then s=c+z, P=cz, w=6−s, and the two Vieta identities above give D and B rationally over K. The coefficient reconstructing B is a unit since the right hand side is 16D≠0; exact Euclid independently checks the resulting guards. The third equation of (1) reads W₀=−Bμ(H₂)/[(1−B)P].

## Individual third coordinate, without equating the coincident rows

In either case let G=B or D be the e-value at the earlier row of shift c, and O=D or B the other pair's e. The true cubic rank-two identity is F₃=C₃(h)/6+k(h)e/(6B). F₃ is zero at the earlier row by height. At the third singleton it is nonzero. Hence the actual tall reading gives Wc(E−G)k(c)=6Bλ≠0. Meanwhile the physical grade-four square yields

    Wc(E−B)(E−D) = B D μ₀−(1−B)(1−D)W₀.

Together these give E=O+k(c)[BD μ₀−(1−B)(1−D)W₀]/(6Bλ), with no comparison of the two R₄ entries, no denominator involving an individual b, and no assumption E differs from *both* B and D. It need only differ from G. For example at the first proof place below E actually reduces to D at both w choices.

## Both original field fibres fail the fifth-height two-site equations

Use φ=(1,h,h²,e). The [two-plane source proof and integral reduction](../sdirk-nine-seven-edge-third-source-equal-second-defects-excluded/README.md#second-goal-check-the-true-fourth-and-fifth-two-site-planes-for-that-remaining-value) uses only six known sites, distinct clocks within each **next** height, and original order-nine moments. Its initial δ=1/2 calibration is not imported. Briefly, for each cardinal Lⱼ of weighted grade ≤3 on the six known sites, Tⱼ=R₃(φLⱼ) lies in the span of φⱼ and the unknown two fourth columns. Thus four original homogeneous determinant equations and the Klein quadratic constrain their nonzero Plücker ray. On the two recovered fourth sites, the eight-site grade-four cardinals, the residual e² minus its interpolant, and R₂ produce a homogeneous necessary equation on the prospective fifth two-plane. This uses at most eight grades in total. A full six-dimensional unit minor excludes every fifth ray at both possible fourth lifts of every initial w.

| face | p | q | full list of w residues |
|---|---:|---:|---|
| first | 409 | 2 | 362, 368 |
| first | 2539 | 2188 | 304, 2489 |
| second | 107 | 42 | 22 |
| second | 127 | 95 | 5 |

Each choice of place for its face is complete on its own. Identify any purported embedded K with ℚ[q]/D₈; the marked simple q-root lifts by Hensel. All original polynomial and rational coefficients in (2) and in the second-case solution have p-unit rational denominators. In case 1 the leading coefficient of (2) is a unit and **both** distinct w roots are checked, so w is integral at any extension and its residue is listed. All finite divisors used to construct B,D,W₀,E, including k(w) in the first case and the coefficient of B in the second, are units at every checked w. Both monic initial clock quadratics split simply; both assignments within each are tested (four combinations). The six-site cardinal determinant is a unit despite the repeated h: the two colliding rows have different e. Four certified original rows have unit minor on the first four Plücker entries. The resulting quadratic on (P₁₃,P₂₃) has unit leading coefficient at (1,0). Its two finite simple roots are both retained; a quotient with P₂₃=0 is impossible already in the original field. At either root P₀₁ is a unit, so the monic fourth clock quadratic and affine fourth e reading are integral. Its distinct residue roots must both occur; both fourth orders have been checked. The final eight-site basis and a full six-by-six fifth veto have unit determinant on every such lift. This argument uses no reduction of free tableau weights, no assumption about the ordering between height blocks, and no normalization involving any fifth clock. Permuting the prospective fifth columns changes only the sign of their nonzero bivector, which cannot alter the contradiction.

## Reproduction and independent accounting

With python-flint 0.9, `python3 -Bu certify.py`, `fibres.py`, `direct.py`, and `kernel.py` reproduce the four outputs, all under one second. The independent standard-library replay enumerates the original undivided scalar-cardinal matching equations, recovers five **pooled** R₄ masses by a five-node Cramer solve, and extracts E from the first and second e moments. It then independently solves for **all six separate physical R₄ entries**, checks that only the appropriate pair sums to the pooled contribution, checks three linear e moments and its square and verifies Wc F₃,c=λ. Finally it recovers the two fourth rays in a different chart and vetoes the fifth by a three-dimensional quotient test rather than the primary six-by-six inversion. The eighteen portable finite arithmetic receipts check the six split quadratic rays and twelve full inverse minors; the RK and lifting arguments are source proofs, not end-to-end native HasOrder theorems.
