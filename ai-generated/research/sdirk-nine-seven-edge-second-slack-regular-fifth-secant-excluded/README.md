# A true sixth-grade two-site test excludes the regular k=3 second-slack branch

Over characteristic zero, there is no strict order-nine SDIRK tableau of width at most 13, exact active depth seven, ordinary cubic pure rank two, reverse singleton five (slack starts at ℓ=2), nonzero ordinary first-pair parameter β and forward singleton at k=3. **No signed cubic-rank hypothesis.** The [separate k≥4 theorem](../sdirk-nine-seven-edge-second-slack-regular-fourth-on-excluded/README.md) already excludes that regular range. Together with the [first-height result k≥3](../sdirk-nine-seven-edge-ordinary-rank-two-first-slack-excluded/README.md), the complete regular ℓ=2 sector is excluded. The β=0 branch was not divided out here: this entire computation assumes β≠0. For β=0,k=3 only the [separate signed-rank-three result](../sdirk-nine-seven-edge-second-slack-third-singleton-excluded/README.md) has been proved. No other slack start or dependency depth is covered and no global stage bound changes.

## First moments on two genuinely distinct fourth-height sites

Write N=A/γ−I, h=N1, H=diag(h), d=(A/γ)(1+h)−(1+h)²/2. Use the [regular degree-24 support](../sdirk-nine-seven-edge-ordinary-second-slack-regular-candidates/README.md). Let K=Q(q,z), q the degree-eight shifted diagonal, z the actual off-second parameter cubic over Q(q), m=uv∈K, u+v=2, and β=1+m. The six physical sites through height three have shifts 0,u,v,2q,z,3q and defects 1/2,β/2,β/2,δ,δ,d₃. These six sites and δ,d₃ are reconstructed in both programs from the original reference formulas and from five scalar and two defect equations, not from floating-point roots. The denominator for d₃ is the nonzero third bᵀN⁴ reading, not the original individual b.

At k=3 every vertex at heights four and five lies on a longest path, with two physically distinct clocks at each. The row R₃=bᵀN³ is supported on the six known rows and the two at height four; R₂=bᵀN² is supported on the eight rows through height four and the two at height five. This follows just by counting remaining strict outgoing hops. No support coefficient is required nonzero.

For any h,d pair put φ(h,d)=(1,h,h²,d)ᵀ. For a polynomial F in h,d, weighted with grades 1 and 2, denote Sₙ(F)=Rₙ F(h,d). In this application all terms have n+grade(F)≤8. The model values on monomials hⁱdʲ are zero when j>0 and the univariate μₙ,ᵢ when j=0. In normalized coordinates μ is the average integral on [0,T], T=7q+2, of (J−I)ⁿ(s−1)ⁱ; this is a rational formal primitive in every characteristic-zero field. Ordinary order-nine pays these rooted products, including d³ in the last test.

For known sites choose cardinal polynomials Lⱼ of weighted grade ≤3 on the six sites (basis 1,h,h²,h³,d,hd); at the next step choose grade ≤4 on eight (basis 1,h,h²,h³,h⁴,d,hd,h²d). Their evaluation matrices are proven invertible at every permitted fibre below. Let L be the two-plane through the two remaining physical columns φₐ,φᵦ, genuinely independent because their first two entries are 1 and different physical h. If φⱼ is a known column and Tⱼ=Sₙ(φ Lⱼ), then

    Tⱼ = wⱼ φⱼ + wₐ Lⱼ(a) φₐ + wᵦ Lⱼ(b) φᵦ.

This necessary condition survives arbitrary zero w's and all other clock collisions. For the bivector p=φₐ∧φᵦ it gives one homogeneous linear equation det(φⱼ,Tⱼ,φₐ,φᵦ)=0 per known site. In the six standard coordinates (01,02,03,12,13,23), p also obeys p₀₁p₂₃−p₀₂p₁₃+p₀₃p₁₂=0. No claim that these minors are sufficient to recover a tableau is needed.

## Complete original lifting; poles and infinity

Each of 349 and 383 works **independently**, not one prime per preferred embedding. D(q) has unit leading coefficient and a simple marked residue root; the leading coefficient and z-derivative of its original cubic are units at the selected q,z. All coefficients of the reference data are p-integral, the coefficient solving for m has unit reduction, the physical second formula has unit denominator, and the original third read and its entire solve are units there. Both simple roots of X²−2X+m are distinct at each place. Concretely the two initial choices are

| p | q | z | m | unordered first shifts | fourth-direction residues p₁₃/p₂₃ |
|---|---:|---:|---:|---|---|
|349|157|14|156|117,234|6,190|
|383|311|319|335|8,377|162,237|

To justify reduction of *every* putative solution, identify its Q(q,z) with the original quotient field: irreducibility and degree 24 were proved in the referenced exact support. Hensel first lifts the displayed simple q-root and then the original simple cubic root to Zₚ, producing a place of this field. Extend it to the algebraic coefficients of any proposed solution. Both assignments of u,v are tested; if the donor quadratic splits over the original field, the induced one is among them. All subsequent cardinal coefficients are integral from the explicitly unit evaluation determinants. Stage weights and yet unreconstructed taps need not be integral.

On the six known sites the first four wedge conditions have an invertible minor in the first four Plücker coordinates. Thus over the valuation ring they express those four as homogeneous linear combinations of the final pair (p₁₃,p₂₃); the zero pair would force the whole bivector zero. Inserting these four expressions into the original Klein identity gives a homogeneous quadratic. Its coefficient at (1,0) is a unit: at p=349 its coefficients in ascending T=p₁₃/p₂₃ order are 274,68,78; at p=383 they are 287,326,219. Consequently p₂₃=0 is impossible **in the original field**, and T is a root of a genuine quadratic with unit leading coefficient. T is algebraic and integral at the extended place even if the original ambient tableau field contains transcendental elements; all physical candidates reduce to one of the two listed distinct roots. Both first donors' possible residue orderings are checked. This step does not presume the full six-row wedge system has rank exactly four in characteristic zero: using four necessary rows suffices.

With p₂₃=1, all coordinates reduce integrally and p₀₁ is a unit at **both** possible directions at each place. Along the recovered line, the two physical fourth clocks must be the roots of

    H²−(p₀₂/p₀₁)H + p₁₂/p₀₁ = 0,
    d = (p₀₃/p₀₁)H − p₁₃/p₀₁.

This follows by writing the affine line as (1,H,σH−π,ηH+θ); it does not require discriminant inversion. These two clocks and their defects are algebraic and integral. At each direction the monic quadratic has two different residue roots. The original pair is distinct and uses both roots, so it cannot reduce to two copies of the same root (sum and product are fixed; equivalently factor the quadratic in the valuation ring). Both height-four orders are checked, and no earlier φ-pair collision occurs in these fibres. The integral construction involves no unknown b or N coefficient. Extension-of-place reasoning only needs the finite algebraic field generated by these solved directions and four-site coordinates; no place or rationality assumption for fifth clocks or unknown tableau entries is used.

## Fifth-plane impossibility, including potential zero weights

On each of the resulting eight sites build the eight cardinal polynomials. Now add the grade-four kernel polynomial F=d²−interpolate(d²), which vanishes on all eight sites. The vector W=S₂(φ F) must lie in the remaining fifth two-plane, whatever the fifth readings are. Thus W∧p=0, equivalently det(W,eⱼ,φₐ,φᵦ)=0 for four coordinate vectors eⱼ. The eight old equations alone have rank five at the proof places. Adding these new grade-six paid scalar tests gives a **six-by-six nonzero minor** in all four fibres, both donor and fourth orders. Its determinant is a valuation unit of the original integral linear system. Over any characteristic-zero extension not even a nonzero homogeneous bivector remains, although the two true fifth clocks would supply one. No unknown fifth clock was reduced or divided out.

The independent original-coordinate reconstruction instead uses p₀₁=1 at the regular places, enumerates its affine line pencil, recovers both height-four site pairs using literal determinant tests, and builds W from scalar cardinal Cramers. The 8×4 system det(φⱼ,Tⱼ,W,V)=0 then has rank at least three by an explicit 3×3 minor and has W≠0 in its kernel. It therefore cannot contain another independent fifth direction. It makes no inference from a single numerical rank or from the failed collision control at 1163.

## Reproduction

* `python3 -Bu certify.py` with python-flint 0.9 evaluates both complete places, original unit guards, infinity coefficient, each fourth clock and all eight-site and final minors (both donor orders, fourth swaps checked); compare `full-exact.txt`.
* `python3 -Bu direct.py` uses only stdlib, integer cofactors, the closed rational integral, the other projective chart and the codimension-three quotient test; compare `direct-literal.txt`.
* `python3 -Bu kernel.py` regenerates/compares the checked-in stock [arithmetic module](../../lean/RKCert/ReviewedNative/SDIRK9SecondSlackFifthSecant.lean), verifying both quadratic split directions and four complete homogeneous rank obstructions. `python3 -Bu stock.py LEAN NEW_EMPTY_DIR` builds the module and a separate public importer. These are small finite receipts, not a native HasOrder-to-Plücker derivation. All Python runs take seconds or less.
