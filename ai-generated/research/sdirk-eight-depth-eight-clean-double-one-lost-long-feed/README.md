# The signed second-feed coefficient cannot vanish in the last ordinary nine-clean depth-eight layout

Over any characteristic-zero field, suppose a lower triangular ordinary RK tableau of order ≥8 has at most ten stages, common diagonal g≠0, true active depth eight, a sole **forward double at height one**, and original quadratic defect δ=Ac−c²/2 supported only at its source. For the long signed first normalized shift v and η=1+2v−v², the coefficient **κ=4v−η(2−v) is nonzero**. Both squared true original tap conditions give contradictions on every component of the cubic exception. No sign assumption, presumed nonzero interior weight or putative source/terminal clock separation is imposed. Ordinary-clean candidates with κ≠0 are not excluded here, and the real width remains 10–11.

## A lost signed feed forces one particular original weight zero

Use the original double-first heights from the [signed/ordinary orientation proof](../sdirk-eight-depth-eight-double-first-nonzero-second/README.md). Their complement supplies a strict edge-increasing long signed cover. Its levels 0,1,2 (original heights 8,7,6) are singletons. The existing eight-edge path crosses every successive level and all three initial edges/weights used below are genuine: the original sink has b*≠0, the first two consecutive signed taps M₁₀,M₂₁ are nonzero, and b₁gv=b* M₁₀ by the signed D₁ law. Here M=Nᵀ and b₁ denotes the **long** level-1 weight, not the original source. Thus gv and b₁ are nonzero. In the notation of the [single-feed identity](../sdirk-eight-saturated-signed-reverse-heights/README.md#singleton-signed-feed-all-branches), with U=b₁ M₂₁≠0,
```
U·gκ/2 = b_long2 · (gv) · g(3v−2).
```
This proof uses the three singleton cover positions and live consecutive taps; they need not be identified as true reversed heights elsewhere. If κ=0 then v is a root of v³−4v²−v+2=0, and v and 3v−2 are nonzero on it (in particular v=2/3 is not a root). Therefore the **individual** ordinary weight at original height six is zero. The physical first also has b₀=0 by bᵀδ=0 and δ₀=g²/2. We do not divide by either one, and do not need to invoke a chronologically labeled eighth-weight theorem.

## Why the two finite places cover the original fibre

The cubic for v is irreducible over Q (none of ±1,±2 is a root). The actual two ordinary donors have distinct normalized shifts a,2−a with a²−2a−1=0: each sees just the ordinary source and its true quadratic defect is g²(1+2a−a²)/2=0. One may work in the composite of Q(v) and Q(√2) and choose either donor ordering. A cubic field and this quadratic field are linearly disjoint in characteristic zero. The complete field places used below have simple roots for both base equations. No inequality selects a sign.

By the [unaltered long-factor implication](../sdirk-eight-depth-eight-only-long-d42/README.md), D42(g,v)=0. Its original g-degree bound 42 stays exact at (p,v,a)=(1031,316,474) and (10009,992,4420); the complete gamma factor degrees are respectively 1,2,2,6,31 and 1,1,9,12,19, all simple. Take either valuation of the base field and extend it to a hypothetical solution. The full-degree unit lead of D42 first makes g integral; the residue may lie in **any** of the indicated factors. On each one the three [original physical short x-cubics and clock maps](../sdirk-eight-depth-eight-long-ordinary-finite-diagonals/README.md) apply, without using a silent-site normalization. The first truly has full x-degree 3 and unit leading coefficient, hence x is integral. Their entire common residual gcd is linear, fixing x in that residue field. Both bilinear denominators for the true long sites 3,4 are units. Every required physical clock is now integral. The finite checks show that the source and all nine nonsource clocks are distinct at every factor, for **both** donor assignments. In particular any supposed original collision would specialize to a collision and is excluded before using reciprocals; all ten original distinctions are paid in this particular cubic stratum.

In ordinary chronological height order after the source the clocks are
```
g(1+a), g(3−a), g(1+x), g(1+3x/2), 1−B, 1−A,
1−g(1+2v), 1−g(1+v), 1−g.
```
A,B are the long clocks at levels 3,4, respectively. Omit long level 2, whose original clock is 1−g(1+2v), and the already omitted source. The eight remaining true weights solve ordinary quadratures through degree seven by a unit Vandermonde. Equivalently for their monic node polynomial E, b_i=W_E(c_i)/E′(c_i) with W_E(z)=∫(E(z)−E(y))/(z−y)dy over [0,1]. All eight individual weights so obtained are nonzero at **every** residue factor; we do not assume this from the physical count.

## Original single-source taps and their two squares

Write n=N/g and t_i=n_i0. At the two original donors these taps are literally a,2−a. At height 2 let Y=(n²1)₂ and x=(c₂−g)/g. Its quadratic defect gives Y=(x²−2x−1)/2. If the two donor feeds at this row are u,w, the [parameter-free true grade-three identity](../sdirk-eight-saturated-first-two-heights/README.md) gives
```
ua+w(2−a)=Y,      ua²+w(2−a)²=xY/2.
```
As both donor shifts satisfy h²=2h+1, u+w=(x/2−2)Y and the source tap is x+(1−x/4)(x²−2x−1). This argument needs no assumption that either u or w is nonzero individually.

Since δ=(g²/2)e₀, the genuine profile-zero column Nδ is a nonzero common scalar multiple of the vector of these strict source taps. Consequently ∑ b_i t_i c_iʲ=0 for j≤4 and ∑b_i t_i²c_iʲ=0 for j=0,1. On eight separate live nodes the numerator interpolating b_i t_i E′(c_i) has degree ≤2: its Cauchy transform divided by E has the first five Laurent coefficients zero. The three early taps just computed therefore fix that entire quadratic. Divide only by the already verified unit W_E(c_i) to recover the remaining t_i. The two individually evaluated squared sums are nonzero on each of the five gamma factors at either complete place, for either ordering of the donors. Their original equalities cannot both (or even individually) hold. The two zero-weight stages had zero contribution regardless of their source feeds.

With python-flint 0.9.0 run `python3 -Bu certify.py`, `python3 -Bu direct.py`, and `python3 -Bu kernel.py` (under a second each here). The independent direct route uses literal rooted factorial words, solves the two donor slopes directly, then solves five remaining individual weighted taps from the five unsquared moments instead of interpolating the numerator. Every coefficient of both square residuals agrees. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds the [stock Init arithmetic certificate](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightCleanLostLongFeed.lean) and its separate public consumer. The twenty Bézout units certify that the two square polynomials do not vanish in each selected residual field; the physical deductions and integrality lifts above are source proofs, not a native tableau endpoint.
