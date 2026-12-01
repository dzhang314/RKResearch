# Zero-diagonal multiplicities and an integral opposite ratio on the full clean-source chain

Use the characteristic-zero, ordinary order-≥8, strictly singly diagonal, width-at-most-ten, active-nine-edge hypotheses of the [clean-source univariate projections](../sdirk-eight-depth-nine-source-affine-projection-at-infinity/README.md). The forward first ratio u satisfies u²−2u−1=0; let F=ℚ(u), V be the opposite ratio and Rⱼ=Resᵥ(S,Iⱼ) be the four original uncancelled projections, in zero-based omitted-row order.

**Result.** The exact orders of R₀,R₁,R₂,R₃ at γ=0 are **2910,2910,2574,2052**. Thus at any genuine tableau its γ annihilates each strict polynomial Rⱼ/γᵏʲ. At the designated place 1009, u↦440, these strict polynomials have unit leading **and constant** coefficients. Every extension of that place to an actual solution therefore has γ and γ⁻¹ integral. The opposite ratio V is integral there too. The strict original common divisor has degree at most **11,886 over F**; the four-way reduction of the strict projections has 644 distinct possible geometric γ, not necessarily liftable. These statements do not exclude the whole source-only case or alter the real stage interval 10–11.

## Original curve at zero

The V-leading coefficient of S is a unit at γ=0, also after the named reduction. The original specialization S(0,u,V) has triple roots at the two roots of 2V²−6V+3 and degree-six multiplicities at each of V=1,2. All subsequent calculations take place over exact number fields. For a polynomial in t,Y at a multiple ordinate Y₀, first translate to Y−Y₀, then take every positive lower Newton slope r/e. Put t=wᵉ and Y−Y₀=wʳZ and divide only the common symbolic w-order of the complete polynomial. The nonzero roots of the resulting side polynomial, with multiplicity and all field embeddings, exhaust the horizontal length of the side. Distinct sides and distinct roots do not count a branch twice. At a simple ordinate invert the derivative and solve the coefficients successively in characteristic zero. Eventually all branches are simple, with common possible parameter t=√γ. Roots already over series in γ may be viewed there by composition. In particular this procedure does not ignore a branch whose first side has a repeated root.

| initial center | field degree over F | γ in terms of leaf variable t | successive positive slopes | four orders in t |
|---|---:|---:|---|---|
| quadratic | 2 | t | 1 | 65,65,61,46 |
| quadratic | 4 | t | 1,1 | 97,97,89,64 |
| 2 | 2 | t | 2 | 244,244,212,177 |
| 2 | 2 | t | 2,1 | 280,280,244,198 |
| 2 | 2 | t | 2,1 | 276,276,240,195 |
| 1 | 2 | t² | 1/2 | 216,216,192,160 |
| 1 | 2 | t² | 1/2,1,1 | 288,288,256,202 |
| 1 | 2 | t² | 1/2,1,1 | 288,288,256,202 |

The quadratic-center counts include both roots. To construct each relative extension, use a shifted primitive generator θ=Y+hθ₀. Its rational resultant is factored including multiplicities, then the full gcd over ℚ[θ] between the previous defining polynomial and the shifted new equation must be linear, explicitly recovering the old generator. Every lift and degree/multiplicity sum is checked; the eight degrees add to eighteen over F. Evaluate the [original incidence polynomials](../sdirk-eight-depth-nine-source-previous-186-all-ranks-impossible/README.md) in these fields on the formal branches. Truncation retains a certified first unknown order; each of the 32 first nonzero coefficients lies strictly before it. In the resultant product the V-leading coefficient of S has order zero, so each leaf contributes d times its stated t-order divided by its ramification exponent. This proves the orders stated above in F, not merely at a residue. Only then is γᵏʲ removed, since γ≠0 at every true tableau.

At every primitive-field component over 1009,u=440 the degree is preserved and the original leading rational element has a defined nonzero reduction; a separate finite-field jet agrees. Multiplying their norms and the V-leading coefficient gives the first nonzero coefficients 505,273,324,133 in the primitive convention, respectively 1002,214,334,761 in the raw public parametrization. A direct bivariate elimination and literal rooted-word/cardinal slice confirm the latter.

## Why V is finite, even at a singular calibration

Let R be the valuation ring at the designated F-place. The [infinity result](../sdirk-eight-depth-nine-source-affine-projection-at-infinity/README.md) pays all leading degrees, and strict deflation leaves each Rⱼ/γᵏʲ monic up to an R-unit with an R-unit constant. Its root and reciprocal are integral at every extended valuation. The monic original common gcd reduces with full degree into the finite four-way gcd. The direct replay computes that full degree-11,886 residue gcd and its squarefree radical G of degree 644. The complete V-leading coefficient l of S has degree 42 in γ; a Bézout relation for G mod l and l gives gcd(G,l)=1. Any genuine reduced γ must be a root of G, hence l(γ) is a valuation unit. The degree-18 equation S can consequently be made monic over the extended valuation ring and V is integral. No equivalent inference is made for a fourth clock, an individual weight, or any possibly vanishing cofactor. The 644 finite-field points are not original characteristic-zero exclusions.

Run `python3 -Bu certify.py`, `python3 -Bu kernel.py` and independently `python3 -Bu direct.py` with python-flint 0.9.0. The independent four full eliminants take about 65–85 seconds. The [stock Init source](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineSourceZeroAndRatio.lean) checks the ramification-weighted arithmetic, finite nonzero leading residues and finite-ratio Bézout certificate; `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds a public consumer. This is not a full native formalization of the local-field proof or RK reduction.
