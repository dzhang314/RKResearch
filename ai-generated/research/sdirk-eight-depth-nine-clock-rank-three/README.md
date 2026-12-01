# The true fourth-clock pencil has rank three at every strict width-ten candidate

Over any characteristic-zero field, a lower triangular tableau of ordinary order ≥8, width ≤10 and common nonzero diagonal γ has **rank three in the original fourth-clock matrix J**. Together with the [independent universal rank-three theorem for the quartic matrix Q](../sdirk-eight-depth-nine-quartic-rank-three/README.md), this makes the entire ordered tableau unique for each ordered triple (γ,u,v). There are at most **540 ordered tableaux per fixed diagonal**, not 540 known solutions. The existence of a ten-stage real candidate, and the real minimum 10–11, remain open.

The [depth theorem](../sdirk-eight-width-ten-full-active-chain/README.md) forces a ten-stage full chain. [Rank ≤1 is already impossible](../sdirk-eight-depth-nine-clock-rank-at-least-two/README.md), so suppose J has rank two. With σ=u+v and π=uv, the [single-sheet theorem](../sdirk-eight-depth-nine-clock-rank-two-single-sheet/README.md) places (γ,σ) on its specific plane M of bidegree (173,42), including any intersections with other projected curves. Retain the original four symmetric clock cofactors H₀,…,H₃ and the genuine symmetric Legendre Segre G as in the [three vertical curves](../sdirk-eight-depth-nine-rank-loss-three-vertical-curves/README.md). Every one vanishes at the actual finite (γ,σ,π). No generic fourth-clock coefficient has been inverted.

## The original principal diagonal polynomial

Put R₀=primitive Resπ(H₀,G) and R₁=Resπ(H₁,G), keeping the latter raw. Their σ-degrees are 135 and 180. For i=0,1 put Aᵢ=Resσ(M,Rᵢ). A true finite root makes each fixed-degree Sylvester determinant zero even if a leading coefficient vanishes *at that point*. The separate question of computing these same determinant polynomials modulo proof primes is addressed below.

To recover the actual integer M, reconstruct the first two complete original Resπ(H₀,H₁), Resπ(H₀,H₂). Their primitive gcd has bidegree (235,60) and division by the already paid γ⁴⁴ C₀³ C₁² C₂ gives precisely the M from the single-sheet theorem. For each inner resultant with input π-degrees m,n the nominal γ-degree is n·degγ(f)+m·degγ(h); its σ-degree is bounded by n·t(f)+m·t(h)−mn, where t is total degree in σ,π. The latter follows from the π-weight mn of the determinant under π→zπ. The absolute value of each integer coefficient is at most the product of the complete row coefficient ℓ₁ norms (expand the determinant before taking absolute values). All sampled global π-degrees survive. The resulting exact centered reconstructions are:

| inner | γ,σ caps | actual bidegree | coefficient bound exponent | distinct 31-bit primes | modulus bits |
|---|---:|---:|---:|---:|---:|
| H₀,H₁ | 408,108 | 350,108 | 1320 | 43 | 1333 |
| H₀,H₂ | 383,99 | 334,99 | 1240 | 41 | 1271 |
| H₀,G | 368,135 | 368,135 | 1282 | 42 | 1302 |

Each modulus exceeds twice 2 to its listed bound exponent. Numerical primitivization is only after the full integer computation. No candidate ratio-pair divisor is removed from R₀ or R₁. For raw R₁ the original bidegree bounds are (528,180), attained at both proof places. The transcribed full finite outer polynomials are reductions of the original padded determinants, up to the explicitly checked nonzero integer numerical normalization of R₀.

The **original** order of A₀ at γ=0 is 676; its **original** degree is 38,269. For either t=γ or t=1/γ and σ-valuation s take the minimum t-order of all monomials of M and R₀ after σ=tˢY. The order of the resultant is 135 times the order of the σ-leading coefficient of M plus the sum of R₀-orders at **all 42** roots of M over an algebraic closure of the local Laurent field. Initial forms count roots with multiplicity; a nonzero common initial root needs further translation before its order can be claimed.

At zero all 42 roots have s=0 and the baseline is 504. The following are all the common initial factors over ℚ; each row gives translated slope, number of roots per residue conjugate, and *additional* R₀-order per root:

| common initial factor | translated (slope, count, extra) |
|---|---|
| Y−4 | (2,4,12) |
| 2Y²−10Y+11 | (1/2,4,3) |
| Y−2 | (1/2,4,2), (1,1,4) |
| 2Y²−14Y+23 | (1,5,2) |
| Y−3 | (1/2,10,5), (1,3,6) |

Work for each factor h in the actual field ℚ[α]/h, using σ=tˢ(α+w) in both inputs. At every listed positive slope the two translated initial polynomials have gcd one there. The counts total each h multiplicity; multiplying by deg h gives the correct total addition 172. At infinity M has 24 roots of slope 0 and 18 of slope 1 (no pole branch is evaluated as a finite physical input). Including the leading coefficient, the baseline is −38271. The sole common initial factor is Y−2 at slope zero, with one translated slope-one root and extra order two. Thus the total is −38269. These are rational local calculations, independently checked by formal derivative jets, not degrees guessed from a finite reduction.

## Both complete places, then the actual fourth test

Divide the original A₀ by γ⁶⁷⁶, using strict γ≠0. This gives a nonzero integer polynomial of degree 37,593. At each of 65,537 and 786,433 the first strict polynomial preserves that full degree and its constant term. The complete raw degrees are 38,269 and 52,593. We use the strict first and the **undivided** second; their full gcd has degree **3,050**, squarefree at both places. These counts alone are not an exclusion.

A true γ is algebraic by the nonzero first projection. The leading unit makes γ integral over the chosen local base, and the unit constant makes γ⁻¹ integral there. Extend the place to the actual field by lying over or extending its valuation. At every one of the following irreducible factors, with all embeddings treated in its full finite field K, the σ-degrees of M,R₀,R₁ are exactly 42,135,180. The first σ-leading coefficient is therefore a unit *before adjoining σ*, so actual σ is integral after monic normalization. The common σ-gcd is linear and gives the only possible residue. At it H₀,…,H₃,G retain π-degrees 9,12,11,12,14, with common gcd linear. Thus π is integral as well and its only possible residue is tested. Both ordered lifts are integral roots of X²−σX+π. The computations work in the **whole** algebra K[X]/(X²−σX+π) (split or irreducible); the discriminant is a unit at every factor.

| prime | degrees of all irreducible diagonal factors |
|---|---|
| 65,537 | 3,86,191,443,2327 |
| 786,433 | 1,3,11,14,97,285,840,1799 |

In this ordered algebra put g=γ, s=u for the forward prefix. The [true quartic fit](../sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/README.md) has original homogeneous cofactor vector q and actual B_f=q₂/q₁ after the stated individual prefix scalings. At each factor γ, u−v, all u,v versions of s,s−1,s−2,β=1+2s−s²,k=4s−β(2−s),j=4s³−12s²+3s+2 are units. Both q₀ and q₁ are units in the full ordered algebra at both places; hence that true B_f has integral specialization without ever solving for a fourth clock. No comparison of raw weights at different stages occurs.

Write X for the dimensionless forward fourth clock, a=γX, and d for the opposite physical fourth clock in its own local time. At the prior three forward sites 1,1+s,1+2s let D interpolate the actual individual normalized defects and P interpolate L₄(γX) divided by these defects. The [pole-free fourth-cubic theorem](../sdirk-eight-depth-nine-finitely-many-tableaux/README.md#once-the-ratios-are-fixed-there-are-at-most-three-ordered-fourth-clock-pairs) supplies V,U,κ with U−DV=κΦ, Φ the monic three-site polynomial, E=(L₄(γX)−DP)/Φ. Its physical fourth is distinct from those three sites in characteristic zero and satisfies the degree-at-most-three polynomial
```
K_f(X)=E V²−κ P V−κ B_f U.
```
Its polynomial coefficients are integral at the extended place by the unit checks above. For any two rows r,s of the **original** clock J, define the at-most-quadratic wedge
```
T_rs(X)=(r₀+γXr₁)(s₂+γXs₃)−(s₀+γXs₁)(r₂+γXr₃).
```
The actual finite (1,a,d,ad) annihilates both rows, so T_rs(X)=0 without any derivative, clock determinant, or d-denominator. If a true common root X existed, the fixed-degree (3,2) Sylvester resultant of K_f,T_rs would be zero over the original field. The coefficients, not the fourth root itself, are what must specialize integrally; a nonintegral X or a reduced degree drop cannot evade this necessary determinant.

At **each** of the full degree-3,050 residue sets, all three row-pair determinants are units in the ordered quadratic algebra. The finite-field norm of the first pair is already a unit at every irreducible diagonal factor. [Portable Lean](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineClockRankThree.lean) verifies both complete degree-3,050 diagonal Bézout identities for these norms, not the entire source-level theorem in native HasOrder form. This proves that the alleged rank-two true tableau cannot exist.

The separate direct path rebuilds H and G from rooted-word and literal Legendre sources, then interpolates each full integer planar resultant on all 409,384,369 required positive γ sections. On every selected place it checks both whole outer determinants through their full nominal degree by independent equispaced evaluation with correct Sylvester padding. It reconstructs B_f independently by Cramer's rule in the six physical end sites. For seven values of X it formally solves the **actual three fourth-row equations by adjugates**, retaining det times the prospective fourth defect without dividing by any fourth tap. The resulting degree-at-most-six cleared Legendre residual divided by the actual three-site Φ gives an independent cubic. In detail, if h=X−1, the first-three shifts are yᵢ and strict reads Yᵢ, and zᵢ are their normalized double-defects, the literal fourth rows have coefficients 1, 2yᵢ²−Yᵢ−hyᵢ, hyᵢ−βzᵢ/2 and right sides h,0,−h(1+2h−h²)/2. The two nonconstant rows have opposite slope multiples of the *same row y*, so their 3-by-3 determinant has degree at most one in h. For the contraction y·adj(matrix)·rhs, each coefficient of a right-hand entry is a determinant with the corresponding row replaced by y. Subtract multiples of this border row from each other row: that coefficient is independent of h. The right-hand entries have degree at most three, and (1+2h−h²) times the degree-at-most-one determinant also has degree at most three. Thus det times the normalized fourth defect has degree at most three. The complete cleared expression is of degree at most six, so seven probes suffice. After removing Φ in the original fourth law, the directly computed first clock wedge has a unit quadratic coefficient on both ordered roots of every field. Its ordinary division into the adjugate cubic leaves a linear remainder with unit quadratic norm, proving the same impossibility independently. This finite-place division is a control, not a global assumption on the original time pencil.

Finally, both original matrices now have rank three. The ordered γ,u,v fix the true fourth clocks (first cofactor of J) and the local-to-ordinary scale and quartic coefficients (first cofactor of Q). The [seven-pair and middle chronology proof](../sdirk-eight-width-ten-ordered-tableau-cap-1620/README.md) recovers at most one entire ordered tableau, even at repeated middle clocks. The previously proved bound of 540 ordered ratio pairs per fixed diagonal therefore gives at most 540 tableaux. There is no further restriction on the genuinely regular (rank-three/rank-three) locus in this packet.

## Reproduce

With the sibling research packets available, python-flint 0.9, SymPy, and a C compiler: `python3 -Bu certify.py`, `python3 -Bu direct.py`, `python3 -Bu kernel.py`. Compare with full-exact.txt, direct-literal.txt, kernel-exact.txt. The first performs the three bounded CRTs and both full fibre runs (allow several minutes); the second rebuilds the three integer polynomials with no CRT and checks the complete ordinary-point grids. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` compiles and imports the portable module; tested on stock 4.34.1, 4.35.0, 4.36.0, 4.37.0-rc1.
