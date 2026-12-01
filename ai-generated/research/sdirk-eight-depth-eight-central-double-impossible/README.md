# At width ten and depth eight, the central double is impossible

Over any characteristic-zero field, an ordinary order-at-least-eight lower triangular RK tableau with common nonzero diagonal γ and at most ten physical stages **cannot have exact active dependency depth eight with its doubled true forward height at 4**. The [source-only case](../sdirk-eight-depth-eight-central-clean-source-impossible/README.md) and [equal end ratios](../sdirk-eight-depth-eight-central-equal-end-ratios-impossible/README.md) had independent exclusions. Here we exclude the remaining all-dirty, unequal-end case, without prescribing the two central clocks, assuming a calibration rank, or identifying different stages' weights. Together with the [other height restrictions](../sdirk-eight-depth-eight-double-three-five-impossible/README.md), a depth-eight candidate can now double only **1, 6 or 7**. Those geometries and a full depth-nine chain are not excluded here. The real strict SDIRK8 stage interval remains 10–11.

## Three original equations on the same two end ratios

The active vertices are all ancestors of nonzero individual output weights. Trimming and the nonsingular order-eight floor leave ten active vertices. In increasing forward height the labels are 0,1,2,3,4a,4b,5,6,7,8. In the signed experiment take the complements of these fixed forward heights, the transposed strict operator, original starting column of weights and clock I−C. This does not identify the complements with all true reverse heights.

The ordinary quadratic defect is δ=Ac−c²/2 (powers of clocks on stages are pointwise). The [zero-count dispatch](../sdirk-eight-seven-zero-char-zero/README.md#combined-physical-count) and [count-eight exclusion](../sdirk-eight-eight-zero-char-zero/README.md) allow only zero or nine zero individual coordinates. The source has δ₀=γ²/2. If nine vanished, the second would be clean, already [impossible here](../sdirk-eight-depth-eight-central-clean-source-impossible/README.md). Thus all δᵢ are nonzero. The [simple Legendre intersection and weight formula](../clock-localized-tail/tied-stage-floor/SIMPLE-LEGENDRE-COMPLETE-INTERSECTION-AND-WEIGHTS.md), with rational Hilbert nondegeneracy as in the [characteristic-zero signed flag](../sdirk-eight-saturated-signed-reverse-heights/README.md), give **all individual bᵢ nonzero** and, with zᵢ=2δᵢ/γ²,
```
L(cᵢ) = zᵢ[A(cᵢ)+B zᵢ],    L(t)=70t⁴−140t³+90t²−20t+1,    deg A≤2, B≠0.
```
Here A(t) is a scalar polynomial, not the tableau matrix. The [actual weighted defect transport](../sdirk-eight-depth-seven-double-one-two-detected-square/README.md) gives diag(b)δ=λδ′ for the unnormalized signed defect, with λ≠0 since the left column is nonzero. At a given reverse site its locally normalized defect is 2δ′ᵢ/(γ² bᵢ). Hence zᵢ is λ times that reading on the **same physical stage**. We never compare raw weights of different stages.

Let u,v be the forward and signed-reverse local first shifts divided by γ. They are [unequal](../sdirk-eight-depth-eight-central-equal-end-ratios-impossible/README.md). The [three physical singleton inputs on either side](../sdirk-eight-depth-eight-two-ended-accelerated-quadratics/README.md) have respective local clocks γ,γ(1+s),γ(1+2s) and locally normalized defects 1,β,τ, with
```
β(s)=1+2s−s²,   k(s)=4s−β(s)(2−s),   j(s)=4s³−12s²+3s+2,   τ(s)=−β(s)j(s)/k(s).
```
Indeed the normalized strict feed from the preceding singleton into local height 2 solves tap·k=2γs(3s−2); k=0 would force s=2/3, where k=4/27. Each s is nonzero from the first live edge, β and τ are nonzero on both sides from the physical defect comparison, and 1,2 are excluded by the [central noncancellation and vertical guard](../sdirk-eight-depth-eight-central-noncancellation/README.md). The reverse triple's forward clocks are 1−γ(1+i v), i=0,1,2. The three clocks *within each triple* are distinct; the two different triples need not be disjoint.

In the forward clock variable t interpolate D_f through the forward normalized defects and P_f through L(t) divided by those defects. Define D_r,P_r using the reverse local normalized defects at their actual forward clocks. Three original nodes prove the degree-two identities P_f=A+B D_f and P_r=λA+λ²B D_r. Thus the matrix with columns the coefficient vectors of (P_r,−P_f,D_f,−D_r) kills (1,λ,λB,λ²B). For its signed maximal minors c₀,…,c₃ the Segre equation c₀c₃−c₁c₂=0 also holds at rank ≤2: all minors are then zero. For the cleared polynomial use the [six-site integer identity](../sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/README.md#a-second-original-segre-equation-before-either-fourth-clock-is-known). That calculation uses only the two singleton triples above, the quartic and the same-stage scale, **not** any full-chain middle identities. With the two true interpolant denominators e(s)=2(γs)² k(s)β(s)[k(s)τ(s)] paid, its raw cleared polynomial equals
```
1024 γ⁶ (u−v) D(u)D(v) G(γ,u,v),    D(s)=s⁸β(s)⁶k(s)²j(s)².
```
The identity is recomputed over the integers. Every divided scalar is a physical unit here. G is symmetric of tridegree (16,15,15) with 4,199 nonzero coefficients; G=0, even if all rank-three minors vanish.

Independently, between the delayed [local heads](../sdirk-eight-depth-eight-central-noncancellation/README.md) write W(w)=8! HᵣᵀwH_f with input-to-output letters. M=W(NNN)=0. The two actual singleton marks on heights 3 and 5, with a strict hop at height 4, give K₀₂=0 even for unequal central clocks. The [twelve original divided differences](../sdirk-eight-depth-eight-central-strict-pair-cubic/README.md) give a symmetric bicubic J; at no point is a rank on the central two stages presumed. Thus M=J=G=0 in the same physical γ,u,v. The fourth clocks needed later are also original:
```
D=W(INN)≠0,       a=W(CNN)/D at forward height 3,       d=W(NNC)/D at forward height 5.
```
The local reverse fourth clock is 1−d. These are not inferred from a possibly zero Legendre cofactor.

## The first *integer* projection earns the necessary integral cover

Put σ=u+v and π=uv. Passing to σ,π uses t₀=2,t₁=σ,tₙ=σtₙ₋₁−πtₙ₋₂ for uⁿ+vⁿ, and removes only numerical content. The actual (γ,σ,π) degrees of M,J,G are (7,3,3),(17,3,3),(16,15,14); their total degrees in (σ,π) are respectively 3,3,15. Define
```
C = primitive Resπ(M,J) / γ¹⁴,    I = primitive Resπ(M,G),
V = Resπ(J,G),                    F = primitive Resσ(C,I).
```
All resultants here are padded to the full indicated **original** eliminated degrees. A common finite root kills each Sylvester determinant even at a special point where one or both top coefficients vanish: the shifted rows annihilate its homogeneous monomial vector. The γ¹⁴ division is exact in the original ring and γ≠0. No σ- or π-leading coefficient has been inverted to derive the projections.

The original bidegrees in (γ,σ) of C,I are (42,9),(146,45), with I still containing its genuine γ⁴ content. The bounds for Resπ(M,G) are 7·14+16·3=146 and 3·14+15·3−3·14=45. The second uses the total (σ,π) grades: each term of the Sylvester determinant consumes π-weight 3·14. For V these caps are (286,45) and both are attained modulo both proof primes, hence in characteristic zero. The original degree cap on F is 42·45+146·9=3204. The checker uses that many plus one consecutive integer γ sections, with full nominal σ-degrees 9 and 45 and exact divided-difference interpolation. For each specialization that loses degree it inserts the appropriate leading-coefficient power and sign, or zero if both drop. It likewise interpolates each inner determinant on a complete integer rectangle using its proved caps. The result is **degree 3,164**, order at γ=0 **50**, largest coefficient **8,623 bits**. In particular F is a nonzero integer polynomial and the true strict γ satisfies F/γ⁵⁰=0, of degree 3,114. Fingerprints in [projection.json](projection.json) are for comparison, not evidence for the degree or valuation.

At each of the two primes, the nominal degrees in all elimination steps above are preserved; in particular the raw inner determinants are nonzero modulo p, so any numerical contents removed in their primitive forms were p-units. The first outer polynomial reduces, up to a tested nonzero numerical scalar, to its directly computed finite-field determinant. Its **leading and strict constant** coefficients are both units. The companion Resσ(C,V) is kept raw: its reduction has degree 4,424, and reduction commutes with its nominal Sylvester determinant without needing its exact original γ degree. The complete common gcd of that reduction with (F/γ⁵⁰) mod p is squarefree of degree 726, with every factor included:
| p | irreducible γ-factor degrees |
|---:|:---|
| 1009 | 2, 2, 4, 6, 11, 20, 26, 36, 62, 186, 371 |
| 1013 | 8, 44, 46, 213, 415 |

These are **complete residues**, not a claim of 726 characteristic-zero candidates.

Here is why every original solution would be seen at **each** complete place. Work over the integers localized at p. Since its strict first polynomial has unit leading coefficient and constant, both the actual γ and γ⁻¹ are integral (use the reversed polynomial for the latter). Extend the maximal ideal to the domain generated by these quantities by lying over, and localize; its residue γ must belong to one of the displayed absolute factors by both original padded equations. At *every* such γ the reduced C has full degree 9 in σ. Its leading coefficient is a unit in this local ring, so the original σ is integral after monic normalization of C. Extend the place again. The three univariate reductions C,I,V have a monic linear common gcd, so there is just one possible σ in this γ residue field. At that σ the original equations M,J,G have respective full π degrees 3,3,14; in particular the π-leading coefficient of M is a unit. This now makes π integral. After extending once more the three equations have monic linear common gcd in π, so π too has its displayed unique residue. Finally u and v are integral from the **monic** T²−σT+π=0 and v=σ−u. None of these integral assertions is deduced just from a finite affine census. They are successive monic equations for the true variables in the same compatible place, valid for all characteristic-zero embeddings. The ordered quadratic is squarefree everywhere, sometimes split and sometimes irreducible. We use its *whole* two-root algebra, not a single chosen residue root.

## The actual fourth clock contradicts the six-site Legendre fit

Here is a no-pivot physical fourth constraint. In either local orientation on its singleton prefix use normalized clocks X=c_local/γ, normalized matrix A₁=A_local/γ and normalized local defects z. On the reverse side A_local is conjugated only by its own nonzero starting coordinates so it starts at ones. The two genuine grade-three identities and the row sum give
```
A₁ z = [1+(X−1)/β] z,       A₁ X=X²/2+z/2,
A₁ X²=X³/3+[1+X+(X−1)/β] z/3,       A₁1=X.
```
The third follows by substituting the second and first into 2A₁X²=A₁²X+X·A₁X. Let T(X)=t₀+t₁X+t₂X² interpolate the first three z's in the local X coordinate. Then z−T(X) vanishes through the first three rows. On the fourth row A₁(z−T)=z−T because the common scaled diagonal is one and there is no other predecessor in this prefix. Write J₀ for integration in X from zero. Substituting the three identities gives
```
z V₄=U₄,     U₄=(J₀T)(X)−T(X),
V₄=(X−1)/β−t₁/2−t₂[1+X+(X−1)/β]/3.
```
This is a genuine homogeneous row reading, including V₄=0 and including a repeated fourth clock. At a putative actual fourth let t be its forward clock (a on the ordinary side, d on the other) and X its local scaled clock (a/γ or (1−d)/γ). For the appropriate local interpolants on the *forward* t coordinate set
```
n = L(t)V₄²−U₄V₄P_side(t),       h = U₄[U₄−V₄D_side(t)].
```
The physical quartic gives B h_f=n_f and λ²B h_r=n_r. With c₀,…,c₃ now the cofactors of the **unscaled** three-by-four coefficient matrix, every original solution satisfies
```
−n_f c₁+h_f c₂=0,        −n_r c₀+h_r c₃=0.
```
At rank three the cofactor vector is proportional to (1,λ,λB,λ²B); at smaller ranks each cofactor is zero. Neither a cofactor nor a fourth-stage residual was cancelled. Matrix coefficients, physical clocks and polynomial tests can be reduced in the place already constructed: γ and all three-point Lagrange denominators, all within-triple differences, each local β,k,τ, the true two-hop D and the integer divisors 2,3 are units on every complete ordered fiber. In the literal comparison all Cramer pivots and the reconstructed scale and its reciprocal are checked before dividing; the main homogeneous residuals do not need them. No actual unbounded tableau tap, weight or unknown quartic coefficient was reduced.

On **each entire** quadratic algebra over each indicated γ factor both displayed residuals are units. For e=e₀+e₁T their norm is e₀²+σ e₀e₁+πe₁², a nonzero element of that finite field; this works in the split product and in the quadratic field. Coprimality with the monic quadratic is checked independently. Thus no compatible extension of the place can satisfy even the ordinary fourth equation. The opposite equation independently fails as well. This contradicts an actual characteristic-zero solution at either prime, including all possible lost calibration pivots or terminal coincidences, without making any assumption about either central eigenvalue.

## Reproduce

From this directory, with the public sibling packets present, Python 3 and python-flint 0.9.0:
```sh
python3 -Bu projection.py | cmp - projection-exact.txt
python3 -Bu fibres.py     | cmp - fibres-exact.txt
python3 -Bu direct.py     | cmp - direct-literal.txt
python3 -Bu kernel.py     | cmp - kernel-exact.txt
python3 -Bu stock.py /absolute/path/to/lean /empty/stock-workspace
```
In a shell script use `set -eo pipefail`. Measured cold times were **2m22s** for the original integer projection, **6.4s** for the complete symmetric fibers, **9.6s** for the independent ordered calculation and **0.1s** for the kernel transport; allow about three minutes together, plus the four short stock compilations. Each of the four stock checks independently compiles the [module](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightCentralImpossible.lean) and a public import consumer. The 32 separately packed Bézout identities for the two full-field norm classes on all 16 factors are axiom-free in stock Init. This certifies the finite polynomial arithmetic, not an end-to-end native HasOrder theorem.

The independent literal run reconstructs the two marked tensors from original rooted factorial readings, applies Hermite jets at the vertical boundaries in reverse order and obtains the original six-site quartic polynomial independently from 17 whole characteristic-zero γ slices (degree bound 16). It then eliminates **ordered** u,v: at each prime the two complete γ projections have degrees 5,972 and 8,672; their *whole* gcd is γ⁵¹² times the square of the tabulated degree-726 polynomial. Over each γ factor it independently recovers T²−σT+π as the exact degree-two ordered-axis gcd. It derives each local height-2 and height-3 row by the three original tap equations evaluated at zero and at unit taps, solves the six-site interpolation in the original clock coordinate for λ,λB,λ²B, checks their scaling identity, and tests both literal fourth defects directly in the full quadratic. It does not call the primary U₄,V₄ calculation or fit just one eigenvalue.
