# Both true fourth clocks avoid the five earlier nonsource shifts in the remaining third-singleton geometry

Under [the original finite collision-cover hypotheses](../sdirk-nine-seven-edge-third-free-fourth-match-cover/README.md), **neither fourth-stage shift belongs to {u,v,2q,z,3q}**. Thus the seven nonsource early stage shifts are distinct: u,v,2q,z,3q,r,s. The source may still share an abscissa (in particular z can be zero); both fourths are still free and distinct from 4q. No assertion about later-stage coincidences, existence, general rank-three or depth≥8, or the overall 13–14 interval is made here.

The cover already excluded two matches and paid an integral z and τ, the actual scaled fifth product, at each complete place. This packet excludes one match, reusing only the actual seven-site cardinal calibration and the same-point z,τ support, not a supposed fifth/old gap or a separation of the two individual weights at the repeated shift. The two independent complete places are (p,q,u)=(233,85,86),(1009,277,440).

## One unknown split, two original equations

Use h for the repeated old/fourth clock; write O for its older row, R for the new matching fourth and s for the other fourth. Write w=R₃, S(X)=DX²−YX+τ, and B(X)=ρ+θ(X−4q) for the paid affine tilt. For q,z,τ fixed the ordinary R₃ cardinal moment of the six distinct labels recovers all pooled R₃ masses; denote the mass at h by m. Write f₀=F₃,O, equal to F_c if h=c=3q and zero otherwise. Let p_F be the **pooled R₃-weighted F₃** there, κ=p_F−m f₀. These true products are determined by the quadratic F₃ test:
```
h≠c:    p_F=μ₃((X−c)(X−s)L₃)/[(h−c)(h−s)] ,
h=c:    p_F=[μ₃(XL₃)−sμ₃(L₃)]/(c−s).
```
Every healthy earlier F₃ is already known. The unpaired fourth has F₃,s=μ₃((X−c)(X−h)L₃)/[(s−c)(s−h)w_s]. Set x=1/w_R; it exists because the genuine four-two tap determinant made this **individual** R₃ nonzero, not from any cardinal division at the repeated shift. The raw split m−w_R,w_R is otherwise unrestricted, and
`F₃,R=f₀+κx`.
No κ≠0, β′≠0 or b≠0 is assumed.

Let Wᵢ=S(hᵢ)(R₂)ᵢ=B(hᵢ)wᵢ+δᵢ, with δ_R=0, δ_O the previously recovered old residual. For the pair at h, the three actual pooled products are exactly
```
P₀=ΣWᵢ        = B(h)m + δ_O ,
P₁=ΣWᵢ F₃,ᵢ   = B(h)p_F + δ_O f₀ ,
P₂=ΣWᵢ F₃,ᵢ²  = 2f₀P₁−f₀²P₀+B(h)κ² x .
```
At another label the three products are W,WF₃,WF₃². The two retained proof places check **every S(hᵢ) is a unit** in every marked quotient. Their current characteristic-zero preimage consequently also has these divisions defined; no generic early/fifth noncollision hypothesis is imposed. Remove these actual early contributions divided by S(hᵢ) from the six genuine ordinary moments
`μ₂(1), μ₂(X), μ₂(X²), μ₂(L₃), μ₂(XL₃), μ₂(L₃²)`.
The source R₂ read is zero. The remaining Gram matrix of 1,h,F₃ is supported on the two physical fifth rows, so has determinant zero, including with any opposing or identical F₃ readings. Its only dependence on x is through P₂, hence this gives G₀+G₁x=0. Importantly the last moment is the actual rooted product at grade 2+3+3=8, not the square of μ₂(L₃).

Independently apply the same physical four-column signed rank to the **individual** fourth R. Put l=I−h, L=L₂(l), Z=[2l−(l−4)L]B(h)+3LS(h), X₀=4lB(h), X₁=(l−4)B(h)−3S(h). Divide only this row by its genuine live w_R; its four entries now read
```
[ Z, lZ, (f₀−L₃(h)+κx)X₀, (f₀−L₃(h)+κx)X₁ ].
```
Together with three healthy signed rows this gives a different original linear equation Δ₀+Δ₁x=0. For the physical x both must hold, so
`Δ₁G₀−Δ₀G₁=0` **without division** by either original slope, Gram leading block, κ or x. This last determinant no longer involves x. We do not suppose x, w_R, the two split R₂ readings or any other tableau coefficient is integral at the chosen place.

## Full residue transfer and independent replay

For each of the five disjoint matched locations the [preceding original resultants and leading units](../sdirk-nine-seven-edge-third-free-fourth-match-cover/README.md#physical-rank-true-division-and-characteristic-zero-transfer) guarantee z and τ are algebraic/integral over either place, in any extension of the coefficient field; their joint residues have to appear in its same-point archive. `fibres.py` checks on every irreducible component the original partner denominator, all actual distinct-label gaps, sc,D, the sixth scalar nodal cardinal, the two-marker determinant (used by inversion) and all six S evaluations. These units justify reduction of the *split-independent* residual, not separate reductions of x or w_R. For each component it exhibits one three-healthy-row choice where Δ₁G₀−Δ₀G₁ is a unit in the full residue field; even rank/pivot drops were allowed until this direct residual was tested. Each place independently covers degrees 50,50,50,70,30 for the five original one-match placements. A residue-only S-collision at a different exploratory place is not used. Since the extension of either coefficient-field place would contradict that unit, all corresponding original-field tableaux are excluded. The count 250 is not a count of actual tableaux.

* `python3 -Bu fibres.py` (python-flint 0.9.0) reads the immutable cover archive, reconstructs the six distinct-label cardinal blocks, both genuine original equations and their Bézout unit, and byte-compares `square-data.json`. `--emit` regenerates it.
* `python3 -Bu direct.py` separately constructs the original eight-row strict head with x=1,2,3 over **every complete residue field**, using the preceding literal path and independently integrating the moments. It solves the original seven-feature cardinal matrix for all seven individual R₂S readings, computes F₃ and F₄ by actual matrix powers, and confirms the linear dependence on split x and the entire recorded nonzero eliminant field element, coefficient by coefficient. The sampler checks literal formulas whose degree-one x bounds were proved above; it does not select an original split mass.
* `python3 -Bu kernel.py` verifies the [module-first portable polynomial Bézout witnesses](../../lean/RKCert/ReviewedNative/SDIRK9ThirdFreeMatchFibres.lean). `python3 -Bu stock.py LEAN EMPTY_DIR` checks separate public imports. The physical source proof is not represented as a native HasOrder theorem.
