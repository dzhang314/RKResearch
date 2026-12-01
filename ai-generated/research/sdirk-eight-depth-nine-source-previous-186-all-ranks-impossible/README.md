# At depth nine with a clean first shift, all 186 previously enumerated diagonals fail at every calibration rank

Let an ordinary order-≥8 lower triangular tableau over a characteristic-zero field have at most ten stages, common nonzero diagonal g and an actual nine-edge active path. Let β(u)=1+2u−u²=0 at the ordinary end. Then **no root of any of the six irreducibles in the [186-real-diagonal list](../sdirk-eight-depth-nine-source-rank-loss-candidate-diagonals/README.md) is possible**, independently of the rank of the physical fourth-clock calibration. This removes all 186 real roots and all the other embeddings of the squarefree degree-462 polynomial, not just occurrences with rank loss. Other g on the clean source axis and other stage/defect arrangements remain open. The strict real width interval is still 10–11.

The [preceding exclusion](../sdirk-eight-depth-nine-source-rank-loss-impossible/README.md) permits us to use rank three in the remaining case as an *original-field* fact. It does not guarantee rank three after reduction, which is why all singular residues below are kept.

## Undivided four-row incidence for every regular original point

Label the actual ordinary path 0 through 9. Use X=C/g, n=N/g, and use the same original coordinate ordering for the signed reverse Y=(I−C)/g, n′=Nᵀ/g, initial vector b and terminal ones. Let z=2δ/g², z′=2δ′/g² for the actual ordinary and signed quadratic defects. The [characteristic-zero zero count](../sdirk-eight-eight-zero-char-zero/README.md) together with the [earlier count exclusions](../sdirk-eight-seven-zero-char-zero/README.md#combined-physical-count) gives z=e₀ since β(u)=0 kills the first nonsource defect but not the source. In particular b₀=0 by its true zeroth defect reading. The [two-clean-ends exclusion](../sdirk-eight-depth-nine-both-first-defects-clean-impossible/README.md) gives β(v)≠0 at the signed end.

The [weighted inclusion for singular or nonsingular b](../sdirk-eight-depth-seven-double-one-two-detected-square/README.md) sends every ordinary grade-three pure column into the signed grade-three zero space under diag(b). By the [actual signed first two pivots](../sdirk-eight-saturated-signed-reverse-heights/README.md) this space is spanned by z′ and n′z′, with β(v)n′z′=(Y−I)z′. Applied to the true n e₀, this gives one affine polynomial L satisfying at *every* ordinary site
```
bᵢ nᵢ₀ = L(Yᵢ) z′ᵢ.
```
No weight has been divided out.

Write s=3v−2, k=4v−β(v)(2−v), and put
```
T(Y)=2s(Y−1−v)(Y−1)+k[1+2(Y−1)−(Y−1)²]=t₀+t₁Y+t₂Y²,
P=JT−T,     D=k(Y−1)/β(v)−t₁/2−t₂[1+Y+(Y−1)/β(v)]/3,
```
where J integrates from 0. The signed accelerator E=H′/g² and O=n′E satisfy the actual linear column identities E=T(Y)b−kz′ and O=P(Y)b−D(Y)z′. For the first, use the definition of the accelerator and 2n′²b=z′−[1+2(Y−1)−(Y−1)²]b. The second follows by applying n′, using (I+n′)b=Yb, (I+n′)Yb=(Y²b+z′)/2 and 3(I+n′)Y²b=Y³b+(I+n′+Y)z′ (the parameter-free signed cubic). This proof does not divide by k or any individual b. Eliminating b and z′ gives the necessary unnormalized incidence
```
nᵢ₀ [k Oᵢ−D(Yᵢ)Eᵢ] = L(Yᵢ)[T(Yᵢ)Oᵢ−P(Yᵢ)Eᵢ].
```
It also applies when T D−kP vanishes.

On the ordinary end let T₊(X)=(X−1−u)(X−1−2u)/(2u²) and P₊=JT₊−T₊, ε=1−[X²]T₊/3≠0. Indeed ε=0 would give u²=1/6 and u=−5/12, inconsistent. The forward accelerator H/g²=k₊(T₊(X)−e₀), k₊=4u≠0. From the same cubic relation, for any nonsource site
```
(n H/g²)ᵢ = k₊[P₊(Xᵢ)−ε nᵢ₀].
```
The first three nonsource positions 1,2,3 have nH zero since H starts at height 3. Hence εnᵢ₀=P₊(Xᵢ) there. On site 4 the [genuine fifth read](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md) is (X₄−a/g) H₄=ρ(nH)₄, ρ=T₁₂/T₁₁. It gives **without dividing ρ**
```
ρε n₄₀ = ρP₊(X₄)−(X₄−a/g)T₊(X₄).
```

E and O are supported on sites ≤6 and ≤5 respectively. Both vanish at original site 0 since their opposite grades 2 and 3 annihilate e₀. For i among 1,…,4 let Pᵢ(t)=∏_{1≤j≤5, j≠i}(t−cⱼ) and Δᵢ=∏_{1≤j≤6, j≠i}(cᵢ−cⱼ). With the original physical scalar profile φᵥ and ⟨f⟩=∫₀¹ φᵥ(1−t) f(t)dt,
```
g² Δᵢ Eᵢ = ⟨(t−c₆)Pᵢ⟩,       g³ Δᵢ Oᵢ = (cᵢ−c₆)⟨(J−gI)Pᵢ⟩.
```
The required moments have total grade ≤7. These are multiplication identities: at each of the other eligible sites a factor vanishes. A collision with *any* other clock in this six-site array makes both nodal expressions zero, not an illegal weight or clock division. Thus colliding sites can remove predictive rows; likewise a zero ρ may kill the fourth row. No individual minor is asserted to be nonzero then. The four complete polynomial tests below retain all such losses.

For each i=1,2,3 make a row whose entries are P₊(Xᵢ) times the left bracket, ε times the right bracket, and Yᵢ times the second entry, all multiplied by Δᵢ. For i=4 use the displayed ρ-multiplied expression instead of P₊ and use ρε on the right. All four three-by-three minors vanish, since their first column is the same linear combination of the other two. In `incidence.py` the original regular maps give each physical cⱼ as (Nⱼ,Dⱼ), for j=3,6 using (q₁,q₀),(q₀−q₂,q₀) and for j=4,5 using the **unreduced** ordered middle clock numerator and denominator as in the preceding calibration. The local fourths a,d need not be equal and central clocks may coincide. All original named denominators are physically nonzero by the regular calibration and the two-site restrictions. Multiply the nodal products, cubic profiles and signed denominators through these original forms; the code neither removes a factor from raw clock pairs at a residue nor cancels a nodal derivative. The resulting four cleared polynomial equations are necessary even if an original unit reduces to zero at the chosen place.

## Exact singular lifts and all residue orientations

Use F=ℚ[u]/(u²−2u−1) and the full primitive degree-18 equation S(g,u,v) from the [physical Segre calibration](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md). At the twelve places in [controls.json](controls.json), each defining G retains full leading degree and a simple root for g, both u residues are distinct, and S retains full v-degree 18 on **both**. For any embedding of an actual characteristic-zero g into a containing field, localize ℚ[g]'s integer order at that stated simple prime as in the [rank-loss covering proof](../sdirk-eight-depth-nine-source-rank-loss-impossible/README.md). Adjoin integral u; after localizing over it S is monic up to a unit and actual v is integral there. Lying over makes the reductions of the genuine polynomial incidences necessary at *every* possible lift. We do not suppose any fourth clock integral merely because its original cofactor is nonzero.

For each factor, one u orientation gives gcd 1 for S and all four minors, hence no lift. The other leaves just the following sole common residue factor, with its exact multiplicity in the reduced S:

| original G (prior ordering) | first and second (prime, g) | surviving exceptional residue |
|---|---|---|
| 6, multiplicity 1 | (1009,86),(1033,55) | v=2 simple |
| 14 | (1009,688),(1033,999) | v=u double |
| 84 | (1009,940),(1033,1026) | one W root, double in S |
| 346 | (1009,644),(1033,970) | v=832,526 respectively, double in S |
| 6, multiplicity 2 | (1009,400),(1033,777) | v=1 simple |
| 6, multiplicity 3 | (1009,861),(1153,1117) | v=0 simple |

For the four 0,1,2,u rows use the exact rational u*(g) over K=ℚ[g]/G from the previous packet, whose denominators are units here. This time the *original S itself*, not just the old calibration cofactors, has an exact root at that prescribed v with multiplicity **1,1,1,2**, respectively, as verified by every successive derivative in K. These multiplicities exhaust the corresponding reduced S root. A further actual v different from the prescribed original value cannot reduce there: adjoining it and dividing the monic original equation by its known root(s) leaves a unit at that residue. The exact 0,1,2 or equal clean ratio is already impossible. This argument makes no assertion from a residue equality alone.

For G₈₄ let W(g,u,v)=8! H* N³H, the [genuinely nonzero two-head coupling](../sdirk-eight-depth-nine-both-heads-live/README.md), not an assumed residue unit. In F[g] compute the four padded resultants Resᵥ(W,S+t∂ᵥS), t=0,1,2,3. Both quadratic coordinate degrees at these t are 222,228,228,228. Indeed degᵥ W≤3, degᵥ S≤18, so the g bound is 3·42+18·7=252. After reducing the coefficients to A+Bu their interpolation degree in the auxiliary base variable is ≤21. Accordingly the original computation uses the entire 253-by-22 grid with padded Sylvester values at degree drops, as in the cover packet, not a characteristic-p count. In K=ℚ[g]/G₈₄ there is an explicit u*(g), with β(u*)=0, such that **all four** resultants vanish exactly at u=u*; both denominators and its orientation are checked at the two primes. W has full v-degree three even there. Each resultant therefore supplies an actual finite common root. A cubic W has at most three distinct roots, whereas a root not common to S and ∂ᵥS can solve S+t∂ᵥS=0 for at most one t. Thus W has a true root v* at which S vanishes at least twice in the original field extension. W's leading coefficient is a unit at both checked places, so v* is integral. The full reduced W and S have exactly one common root; it has **exactly two** copies in S. After adjoining both v* and any proposed actual v at this place, no additional distinct v can reduce there without producing a third copy of the reduced S root. Hence actual v would equal v* and force W=0, a contradiction. The other quadratic orientation had no common residue to start with.

For G₃₄₆ the two outcomes v=832 or 526 are *not* presumed exact lifts. Return to the three unsolved **physical** fourth-clock bilinears. Some quadratic in a from their elimination of d retains full degree with unit leading coefficient, and at each whole fourth factor some original d slope is a unit, as in the [physical source-square proof](../sdirk-eight-depth-nine-source-rank-loss-impossible/README.md#every-actual-fourth-on-the-large-factor); those steps do not require loss of three-by-four rank in characteristic zero. At each present place the full a gcd is a squarefree irreducible quadratic. On each entire quadratic field the original distinct-clock and individual-weight reconstruction has every successive pivot a unit, including the true signed fourth weight before local normalization. The two actual necessary squares ΣbᵢNᵢ₀² and ΣcᵢbᵢNᵢ₀² are nonzero at both complete fields. Thus this last possible residue cannot lift either. All values and local fields are explicit in the receipt.

## Replays

Use python-flint 0.9.0: `python3 -Bu certify.py`, `python3 -Bu kernel.py`, separately `python3 -Bu direct.py`, and `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` for the [public Init module](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineSource186AllRanks.lean) and importing consumer. Each of the four original cleared determinants has v-degree at most 351 on a fixed g,u slice. Indeed the six physical clock-pair degree bounds are 0,0,12,18,18,12; the two homogenized nodal integrals have degree ≤63 after the degree-three signed profile. The four affine rows then have degree ≤68,68,116,167 under the displayed formulas, giving 351. The literal verifier tests at 352 distinct v per orientation using original rooted words, actual forward third- and fourth-row solves and point cardinals, applying the known common row scale. This verifies the complete polynomial identity even at the omitted singular diagnostic sample values; they are *not* omitted from the full v gcd. It separately reconstructs the individual inputs in both quadratic fourth fields. The Lean module verifies the 24 complete reduced common gcds with explicit no-carry coefficient products and Bézout witness; neither the full characteristic-zero lifting nor the tableau implication is claimed end-to-end in Lean.
