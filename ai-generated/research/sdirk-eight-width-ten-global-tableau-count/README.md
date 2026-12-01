# An explicit covering polynomial and a global bound of 113,724 ordered strict SDIRK tableaux

For ordinary order at least eight over any characteristic-zero field, there are at most **113,724 ordered tableaux of width at most ten with a common nonzero diagonal**, across all diagonal values combined. There are at most 56,862 triples consisting of a diagonal and an **unordered** pair of actual opening ratios. We give an explicit nonzero univariate integer covering polynomial of degree at most 60,804 for the diagonal; it is specified by a multivariate resultant of three completely reproducible integer inputs, not by a table of 60,805 expanded coefficients. A separate projective argument gives the weaker global tableau bound 121,608 without a mixed-volume theorem. These are upper bounds on the number of solutions, not a list of solutions or an improved bound on the number of stages. The real ten-versus-eleven question stays open.

## The original equations and every division

By the [full active-chain theorem](../sdirk-eight-width-ten-full-active-chain/README.md) and [clock rank-three theorem](../sdirk-eight-depth-nine-clock-rank-three/README.md), a candidate has exactly ten stages with nine consecutive nonzero strict taps. Its two actual ratios u,v in the forward and original signed reverse openings are unequal; in each orientation s, the values s, s−1, s−2, β=1+2s−s², k=4s−β(2−s), j=4s³−12s²+3s+2 are nonzero. All ten original individual defects and weights are live. Also true is the independent [rank three of the even Legendre pencil](../sdirk-eight-depth-nine-quartic-rank-three/README.md). Thus any fixed (γ,u,v) supports at most one **ordered complete tableau**, even upon extension to an algebraic closure. The fixed-γ count does not count all diagonal values.

Use the original integer symmetric clock and even Segres S, G of the [clock](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md) and [quartic](../sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/README.md) pencils; rewrite exactly in σ=u+v, π=uv. Their respective (γ,σ,π) degrees are (42,18,18), (16,15,14), and total degrees in (σ,π) are 18 and 15. With the minors numbered from zero, the first true local fourth clock divided by γ is X=J₁/(γJ₀). The normalized even coefficient is B=Q₂/Q₁ for the displayed columns (Pᵣ,−P𝒻,D𝒻,−Dᵣ). The other nonzero scale compares **individual same-site defects**, not raw weights; the first three even interpolation equations have all denominator scales nonzero. The true finite kernel vectors have nonzero first clock coordinate and nonzero Q₁-coordinate. Divide the two numerator/denominator pairs by their exact original polynomial gcd. Each removed factor divides a known nonzero physical denominator. In reduced terms write X=n/t and B=e/d; their tridegrees are (23,12,12) for n,t and (10,8,8),(6,8,8) for e,d.

In local dimensionless coordinate Z let Φ=(Z−1)(Z−1−u)(Z−1−2u), and L(x)=70x⁴−140x³+90x²−20x+1. Let D interpolate the three normalized individual defects and P interpolate L(γZ) divided by those same defects at Z=1,1+u,1+2u. Write U=∫₀ᶻD−D and V=(Z−1)/β−D₁/2−D₂[1+Z+(Z−1)/β]/3. The [true fourth](../sdirk-eight-depth-nine-fourths-avoid-own-initial-triples/README.md) avoids the three earlier clocks, has V(X)≠0, and its defect is U(X)/V(X). Therefore the actual fourth satisfies the quotient by Φ of

    L(γZ) V² − P U V + B (D U V − U²).

This statement does not require V to retain degree one or this polynomial to have a simple fourth root. For the exact denominator clearing used in source.py, D and P have common scalar h=2u²kβj, and the original U,V numerators are scaled by 6βh. After the monic Φ division the eight coefficient polynomials of the degree ≤3 affine pencil have gcd **−32 u⁶ β³ j²**, a physical unit. Denote their reduced blocks by Aᵢ,Bᵢ. Then

    Fraw(γ,u,v) = Σᵢ (d Aᵢ + e Bᵢ) nⁱ t³⁻ⁱ

is necessary. Its original degrees are (79,58,44); it has 161,890 nonzero integer coefficients. Divide exactly by the unit u⁶(u−1)⁴(u−2)² βkj and make primitive to get F. The true opposite fourth satisfies F(γ,v,u)=0 by applying the same *local* argument to the signed reverse opening, with its own normalized coefficient and fourth. This never equates two raw terminal weights. Thus the symmetric polynomial

    H(γ,σ,π) = primitive [(F(γ,u,v)−F(γ,v,u))/(u−v)]

vanishes at the physical unordered pair. Its original degrees are (79,43,40), its total ratio degree is 43, and it has 66,545 nonzero integer coefficients. The division loses no physical equal-ratio branch because that branch was independently excluded. The canonical integer SHA-256 fingerprints of all three rows are in the transcripts; the full polynomials are independently rebuilt, not assumed from the fingerprints.

## A nonzero diagonal eliminant and isolation

Write Sₕ,Gₕ,Hₕ for homogenizations in (σ,π,w) to degrees 18,15,43. Our explicit cover is the ordinary ternary homogeneous resultant

    R(γ) = Res(Sₕ,Gₕ,Hₕ) ∈ ℤ[γ].

Integer specialization commutes with this fixed-degree polynomial in the coefficients. Every physical finite common zero makes it vanish, even if one specialized degree drops. Multihomogeneity gives deg R ≤ (15·43)42 + (18·43)16 + (18·15)79 = **60,804**.

At (prime,γ)=(1009,3),(1013,4) the binary leading forms of S and G have respective nonzero resultants 127,880. The literal σ-projection of the full affine pair is squarefree of degree 270. Euclid over its quotient gives the unique linear π and both original constraints vanish coefficientwise in that quotient. Thus all 270=18·15 affine intersections are covered with no point at ratio infinity. The affine norm of H times the leading-form resultant to power 43 gives, in the displayed convention, ternary resultant 701 or 678, respectively. In particular the original R is nonzero; neither test γ is asserted to be physical. Independently every factor of the original 540-degree ordered projection at each place is tested by source-level evaluation at its u,v. The two complete Bézout receipts are losslessly encoded for Lean.

For **every** γ≠0, not just these two test sections, the [two exact original axis tests](../sdirk-eight-depth-nine-finitely-many-tableaux/README.md#no-exceptional-diagonal-supports-an-infinite-ratio-fiber) give a finite affine S,G intersection in (u,v). Their two primitive univariate γ-section polynomials have gcd exactly γ²⁴. Over an algebraic closure every unordered affine (σ,π) has at least one lift (u,v) via z²−σz+π; hence the symmetric S,G intersection is also finite at every nonzero γ. Since nonzero R gives only finitely many γ, the entire open part γ≠0 of the **full** common zero locus of S,G,H is finite. Its points are isolated in that locus, not only isolated within their own fibres. Components contained in γ=0 cannot pass through them. In ℙ¹×ℙ² the three hypersurfaces have bidegrees bounded by (42,18),(16,15),(79,43). Isolated-point multihomogeneous Bézout gives 60,804 unordered candidates or 121,608 tableaux without any torus hypotheses; components lying entirely on boundary divisors do not invalidate this upper bound for isolated points.

## Sharper integer mixed volume, with the two coordinate boundaries paid

γ≠0 by strictness and π≠0 since u and v are both genuine nonzero first tap ratios. We do **not** assume σ≠0. After the finiteness and isolation just proved, choose one integer shift of σ that avoids every finite solution in γ≠0. This is an invertible affine translation over the prime field and cannot change isolation. For each support exponent (i,j,k) of a source polynomial, its translate contributes only (i,t,k) with 0≤t≤j. Thus it suffices to augment the original Newton polytope by (i,0,k) at each source exponent; all intervening exponents lie in that segment. There is now no true point on an excluded torus-coordinate face.

[Bernstein's isolated-root mixed-volume bound](https://www.mathnet.ru/eng/faa2258) over the algebraic closure, and monotonicity of mixed volume, apply to these three enlarged lattice polytopes. For the seven nonempty Minkowski sums in the order S,G,H,SG,SH,GH,SGH, their **sixfold Euclidean** volumes are:

    34776, 10585, 387362, 176401, 1182458, 884052, 2151360.

The alternating sum divided by six is **56,862**. The full points are counted without multiplicities, so this upper bound is valid in particular when a point is not transverse. Each unordered pair labels at most two ordered triples and each ordered triple labels at most one entire tableau. This gives **113,724 ordered tableaux globally**. The same cap applies to real tableaux and any characteristic-zero subfield; none of the candidate counts proves a real tableau exists. The equations and all points being algebraic over ℚ, the count can be checked after passage to ℂ.

## Reproduction and proof boundary

With Python 3, python-flint 0.9.0 and the SymPy required by the linked siblings, from this directory run:

    python3 -Bu certify.py
    python3 -Bu direct.py
    python3 -Bu kernel.py
    python3 -Bu stock.py /absolute/path/to/lean /tmp/isolated-global-stock

The primary builds the original integer equations, both full sets of ordered field factors, and all seven exact convex hulls. Its checked-in vertex lists are hints only: every listed vertex must belong to the support or the actual Minkowski sum; every supporting plane is discovered by integer triple determinants; every input point is tested in every bounding half-space. Two exact tetrahedral/signed boundary-volume calculations agree for every hull. No floating-point hull or SciPy call is used for verification. The direct route reads literal signed rooted-tree factorial coefficients, reconstructs the true fourth taps by three Cramer equations, obtains the same three primitive integers, then evaluates the full projective pencils by a different projection in σ. Each Python computation generally takes under a minute on one core. The stock Lean module checks two entire degree-540 Bézout identities and the count arithmetic, not the RK-to-polynomial bridge, the geometry or Bernstein's theorem. Source and derived output manifests are separated.
