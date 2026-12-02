# Third singleton, free fourths: double clock matches are impossible; each single match has a finite original projection

Assume a genuine characteristic-zero strict SDIRK tableau of ordinary order nine, width ≤13, exact active depth seven, ordinary rank two, β=0, ℓ=2, k=3. The [source-only theorem](../sdirk-nine-seven-edge-second-slack-third-source-only-fifth-sum/README.md) gives the physical normalized shifts u,v=1±√2 (u+v=2), t=2q,z at height two, c=3q at height three, and two distinct fourths neither equal to a=4q. These five early nonsource labels u,v,t,z,c are pairwise distinct, but z need not avoid the silent source's clock 0. Rⱼ=bᵀNʲ, Fⱼ=Nʲ1, N=A/g−Id, H=diag(h), h=N1. Put I=7q, T=1/g=I+2, Lⱼ=(J−Id)ʲ1 in X=y−1 and μⱼ(f)=T⁻¹∫₀ᵀ (J−Id)ʲf(y−1)dy, J the primitive from 0. All R₃ and R₂ source readings are zero. The two individual fourth R₃ weights w are nonzero, as are F₄ on both. R₂ is supported only through the fifth pair and both fifth readings are nonzero.

**Conclusion.** Both fourths cannot belong to {u,v,t,z,c}. If exactly one fourth equals h in that ordered list, its partner s is determined by z, and there are, respectively, at most 50,50,50,70,30 original pairs (z,τ), τ=D(z) times the product of the two fifth shifts. These are bounds, not a list of surviving tableaux. No-match fourths, other profiles and the 13–14 stage interval are not resolved by this packet.

## Original fourth partner and corrected early masses

Write U=(X−u)(X−v)(X−t)(X−z), λ=μ₇(1), sc=μ₄(U)/λ, F_c=U(c)/sc. All these divisors are genuine nonzero. If both fourths match, R₃ has only the five nonsource scalar labels, so the true scalar degree-five nodal test on (X−z)V, V=(X−u)(X−v)(X−t)(X−c), forces z=μ₃(XV)/μ₃(V). The slope is a coefficient-field unit at both designated places. For chosen distinct r,s among the five labels, the true F₃ test on (X−r)(X−s) has at most the c contribution. If neither equals c, its individual R₃ is μ₃(U)/U(c); if c is matched, its entire term is zero, even when raw weights split there. Thus
`sc μ₃((X−r)(X−s)L₃)=(c−r)(c−s)μ₃(U)`.
All ten possibilities have nonzero residual at either place.

At a single match, scalar R₃ on the six distinct labels u,v,t,z,c,s gives their *pooled* degree-five cardinal weights. For c≠h, (c−s)U(c)w_c=μ₃((X−s)U); for h=c never identify the old or new individual c weight with this pooled read. In either case the actual F₃ test gives the undivided line
```
(c−h) μ₃((X−s)U) = sc μ₃((X−h)(X−s)L₃).
```
At h=c divide only by sc and obtain s=n₁/n₀ with nⱼ=μ₃(Xʲ(X−c)L₃). Otherwise write s=n(z)/d(z). The original coefficients for h=u,v,t,z,c have numerator/denominator degree 1/1,1/1,1/1,2/2,0/0 in the sense that the last is a quotient of **nonzero constants**. `original.py` verifies gcd(n,d)=1 over the original compositum, so simultaneous zero slope/constant is impossible and d cannot vanish in a solution. For a healthy old stage i (not h) its actual wᵢ is the six-label scalar cardinal. The lone new healthy stage s has
`w_s F₃,s=μ₃((X−c)(X−h)L₃)/[(s−c)(s−h)]`,
also when h=c. The earlier F₃ readings are zero except at c. No physical order between the two fourth stages is imposed by naming the matched one.

Let D(z),Y(z) be the [paid affine fifth calibrations](../sdirk-nine-seven-edge-second-slack-third-source-only-fifth-sum/README.md). Both actual fifth shifts annihilate S(X)=DX²−YX+τ, D≠0. Set
```
ρ=μ₂(SL₄)/λ,
θ=[μ₂(S(X−c)L₃)−ρ n₀]/(n₁−a n₀),
B(X)=ρ+θ(X−a),     Ψ(f)=μ₂(Sf)−μ₃(Bf).
```
Here B is an affine polynomial, not the diagonal matrix of individual output weights. On the two fourths the actual ratios S(hᵢ)(R₂)ᵢ/wᵢ interpolate some affine function (wᵢ live, clocks distinct). R₃F₄=λ and R₃HF₄=aλ on those two fix its value ρ at the nominal mean a; R₂S(H)(H−c)F₃ and its corresponding R₃ tests fix its slope θ, using the earlier n₁−a n₀≠0. Thus δᵢ=S(hᵢ)(R₂)ᵢ−B(hᵢ)wᵢ vanishes at *both* fourth rows, even the matched one. At c the remaining residual is δ_c=Ψ(L₃)/F_c, and at the first four it is
`δᵢ=[Ψ(Uᵢ)−δ_c Uᵢ(c)]/Uᵢ(hᵢ)`, Uᵢ=U/(X−hᵢ). Nothing requires a fifth clock to avoid an earlier shift.

## Physical rank, true division and characteristic-zero transfer

For any actual stage put l=I−h, G=F₃−L₃(h), W=S(h)R₂, w=R₃ there. By the [signed free-parameter eliminator](../sdirk-nine-seven-edge-second-slack-fifth-singleton-excluded/README.md#the-unknown-b-can-be-eliminated-without-dividing-by-it) and the [second-slack rank transport](../sdirk-nine-seven-edge-second-slack-sixth-singleton-excluded/transport.md) the four columns
```
A=[2l−(l−4)L₂(l)]W + 3L₂(l)S(h)w,
(A, lA, 4lWG, ((l−4)W−3S(h)w)G)
```
have rank at most three. The physical coefficient of the third column is one, also at signed β′=0. No signed scale, individual b or individual clean R₂ is divided. Retain the five **unmatched** rows (four old and s) to form five genuine four-row minors. All entries are affine in τ.

`pencil.py` clears the literal cardinal denominators. For an old i<c set Pᵢ=∏_{old j≠i}(X−hⱼ); scale w and W by U(c)Pᵢ(hᵢ)(d hᵢ−n). At c use (d c−n)U(c) and clear F_c with sc. At s divide the row by its live w_s, clear d powers and its nonzero scalar numerator μ₃(∏_{old j}(X−hⱼ)); if h=c retain one extra n−cd. After this derivation the script exactly divides each old first-four row by z−c and the old third-height row by sc. Each four-row determinant is then divided only by the nonconstant **numerators of its six true pairwise clock differences**, hⱼ−hᵢ or n−d hᵢ. These are individually nonzero at the original solution. All divisions are checked with zero remainder on every coefficient in the original number field, not performed on a modular gcd.

Write a minor as ∑ mᵢ(z)τⁱ. The exact five degrees are d₀,d₀−1,…,d₀−4. The displayed constant degrees are 13,14,13,14,14 for h=u,v,t, then 16,18,18,18,18 for h=z, and 9,8,9,9,9 for h=c. A quartic/quartic Sylvester term takes four coefficients from each polynomial and its eight selected τ indices sum to 16 (the determinant's column weights minus its row shifts). Therefore its z degree is at most 4(d₀+e₀)−16. The pair (0,1) attains its corresponding exact bound 92,120 or 52 at both places, so its original leading coefficient is a unit and it has no lost z-at-infinity solutions. The original polynomial in (z,τ) uses τ **before** taking resultants; substituting τ=Dπ into two quartics would insert a spurious factor D¹⁶.

`field.py` computes the norm for α=q+u from the irreducible diagonal D₈ and u²−2u−1, checks irreducible degree 16 over ℚ and recovers the two original generators. Hence all characteristic-zero embeddings and either donor labeling are covered by the abstract field. There are full-degree simple α places (p,q,u)=(233,85,86) and (1009,277,440). `original.py` reduces *each rational coefficient* of every original divided minor at both, verifying all denominators and the coefficient-field norm's simple root. The chosen complete place extends over any putative coefficient field: z first is algebraic and integral since a necessary resultant has unit leading coefficient; in its residue field z must annul all ten pair resultants. Their squarefree gcd has the tabulated degrees. For every irreducible residue factor, a necessary original minor retains full τ degree four with nonzero leading coefficient evaluated at that same z. Thus τ too is algebraic/integral, and the five complete reduced minors have **linear common gcd** there, no independent choices at different places. Neither assertion assumes other tableau entries integral. Moreover an original monic common z-divisor stays integral and preserves degree because it divides a unit-leading integral polynomial; similarly in τ over each K(z). Thus at most one τ per permitted original z. Neither a repeated root, a ramified extension nor an abstract embedding is silently lost.

## Replay

* `python3 -Bu project.py` (python-flint 0.9.0) rebuilds the original pencil in ℚ(α)[z,τ], both quotient-place projections and every finite same-point input, and byte-compares `fibre-data.json`. `--emit` deterministically regenerates that archive. No native compiler or precomputed high-degree rational expression is used.
* `python3 -Bu direct.py` integrates actual formal primitives and checks the ten two-match augmented moment ranks independently at each place. On 20 arbitrary regular literal eight-row prefixes per single-match position and place, it reconstructs actual taps, F₃,F₄ and the seven-feature R₂S cardinals; six fifth-parameter probes verify all five quartics up to their legitimate stage-scaling constants. None of the fixture prefixes is claimed to be a tableau.
* `python3 -Bu kernel.py` checks the 12 [portable finite endpoints](../../lean/RKCert/ReviewedNative/SDIRK9ThirdFreeMatchCover.lean). `python3 -Bu stock.py LEAN EMPTY_DIR` checks their source and fresh import. The physical transport is a source proof, not a native HasOrder theorem.
