# An ordinary order-eight strict SDIRK tableau of width at most ten has active depth at least eight

Over **any characteristic-zero field**, take a lower triangular tableau of ordinary order ≥8 with a common nonzero diagonal g and at most ten stages. There is a directed path of **at least eight nonzero strict taps ending at an individually nonzero output weight**, or equivalently the output-ancestor graph has active dependency depth at least eight. This is a depth lower bound, **not** a stage lower bound of eleven. Width ten with exact depth eight or nine is not ruled out; the unrestricted real stage interval remains 10–11. The extra step from depth seven to eight is a source proof with exact characteristic-zero polynomial arithmetic, not an end-to-end native HasOrder theorem.

## All graph depths below eight, and the final case

The previous [end-to-end native floor](../sdirk-eight-native-active-depth-endpoint/README.md) excludes active depth ≤6. At exact depth seven the [two distinct interior doubletons](../sdirk-eight-depth-seven-two-distinct-interior-doubletons/README.md), [singleton and signed head restrictions](../sdirk-eight-depth-seven-single-first-level/README.md), and [full {1,2} exclusion](../sdirk-eight-depth-seven-double-one-two-impossible/README.md) are assembled by the [bilateral thirteen-diagonal theorem](../sdirk-eight-depth-seven-bilateral-thirteen-diagonals/README.md): only the original true doubled-height sets {1,5},{1,6} remain, and each admits a strictly rising fixed cover doubled at 1 and 6. True heights in the other orientation are not blindly identified with complements. The four middle clocks in actual forward order are x,(3x−g)/2,(3y+g−1)/2,y. In K=ℚ[g]/d only the irreducibles d7,d28 remain, with an explicit monic G(x) of degree 2 or 1 respectively and y reconstructed regularly. Work in the entire algebra E=K[x]/G; a unit assertion below means its original inverse is checked on the whole algebra, including when G might split. Every finite genuine tuple is covered.

The [detected double-ends exclusion](../sdirk-eight-depth-seven-detected-double-ends-impossible/README.md) rules out Bd≠0, using B=diag(b) and the original ordinary d=Ac−c²/2. We now assume **Bd=0**, not that any signed square is available. The [five-live-clock theorem](../sdirk-eight-at-least-five-active-clocks/README.md) implies that if the ordinary double-first parameter β≠0, the normalized true height-two shift X_f=x/g−1 obeys X_f³−6X_f²+3X_f+4=0. This rational cubic is irreducible by the rational root test. But x lies in an extension of K of degree dividing 2 (respectively 1), so [ℚ(g,x):ℚ] divides 14 (respectively 28), incompatible with a cubic subfield. Thus β=0. The ordinary first donor shifts are the two roots of h²−2h−1; neither vanishes. Write h=c/g−1. The universal h d=β n d=0 makes d zero wherever h≠0. The four middle clocks and sink all differ from g by unit tests in E. The two reverse first neighbors are both individually b-live by true signed D₁; if either has h=0 then still d=0 there by Bd=0. Consequently the full physical vector is exactly
```
d=(g²/2)e_source,     b_source=0.
```
In particular every signed grade-≤5 word at the ordinary source is zero, by pairing the genuine zero-profile ordinary grade-two d with that row. We only need this for the signed grade-two defect d′. This is not a reflection of Bd=0 into an unproved signed zero.

**Separate original signed-zero lemma.** In this source-only sector, β′=0 is independently impossible. The signed h′d′=β′n′d′=0 and 1ᵀd′=0 would require another zero shift besides the signed source (original sink), where d′=g²b_sink/2≠0. The two signed first donors have nonzero shifts, the four original middle clocks are not 1−g by unit checks in E, and the ordinary source is not 1−g since g≠1/2. Either ordinary first donor meeting 1−g would force 1/g=3±√2, impossible for g of degree 7 or 28. No such clock exists. The regular and singular square proof below does not require cancellation of β′ and is also valid before using this extra lemma.

## True ordinary delayed column; compare two original mass systems

Use the reflected coordinate s in the scalar model and the forward normalized clock h=(1−s)/g−1, signed clock j=s/g−1. Let X=(1−y)/g−1 and Z=3X/2 be the signed singleton shifts. The five late sites, in original reverse order, have j-coordinates
```
ξ=(0,t,2−t,X,Z).
```
Here t is an unknown actual signed first-donor shift, not a modular root or prescribed real ordering. For physical T, a polynomial in clocks acts diagonally on original stages. Let r be the actual **ordinary** grade-three delayed column from the bilateral proof, V=(C−x)N²1−aN³1 calibrated by a=(bᵀN⁴(C−x)N²1)/(bᵀN⁷1). It vanishes on every early site. Write r(s) for its ordinary scalar profile reflected into s; I denotes continuous integration on [0,1]. We will use **ordinary** squares r² and jr², of grades 6 and 7 with the original b weights. They do not require any division by a silent weight.

Let h_x=x/g−1, h_z=3h_x/2, and define U(h)=(h²−2h−1)(h−h_x)(h−h_z). This quartic vanishes on the four early nonsource sites; the fifth is the original silent source. On the late sites set U_i=U(1/g−2−ξ_i), μ_i=b_i r_i and m_i=b_i U_i. True finite ordinary requirements and the support of the columns give
```
∑ μ_i ξ_i^k = I(r j^k)       (0≤k≤4),
∑ m_i ξ_i^k = I(U j^k)       (0≤k≤3),
∑ b_i r_i² ξ_i^k = I(r² j^k) = K_k    (k=0,1).
```
Define Y=(Nᵀ/g)² b in signed ordering; on these five sites it is zero before X. The two true reads of r against Y and jY recover nonzero ρ_X=r_XY_X and ρ_Z=r_ZY_Z from their Vandermonde separation (Z−X is a unit). These are the original products, not normalized by b_X or b_Z. The signed defect divided by g² equals k(j)b/2+Y, where k(j)=1+2j−j². Pair with ordinary U(h), grade 4. The scalar product vanishes since the signed defect has zero profile. On the ordinary source its coordinate vanishes by the source-only pairing proved above, and on the other early sites U vanishes. Thus, with ε_i=U_iY_i for i=X,Z,
```
ε_X+ε_Z=C₀=−I(U k(j))/2,     μ_i ε_i = ρ_i m_i     (i=X,Z).
```
The latter identities are literal products, even if both sides vanish. All asserted order reads have total grade ≤7.

## Original collision guards, the regular mass case, and one genuine singular family

Let Λ_i(z)=∏_{l≠i}(z−ξ_l), D_i=Λ_i(ξ_i), M_i=I(r Λ_i(j)), V_i=I(U Λ_i(j)), considered as polynomials in t over E. Evaluating the first two mass systems gives
```
μ_i D_i=M_i,   m_i D_i=V_i+λ,
λ=∑m_i ξ_i⁴−I(U j⁴).
```
The degree-eight integral in this definition is an arbitrary reference value for the free fourth moment, **not** an imposed order-nine quadrature. No D_i was divided. The signed first donors are genuinely distinct and nonzero. X,Z are nonzero and distinct. If a donor equals X or Z, its singleton D_i would be zero, while the original M_X(X),M_X(2−X),M_Z(Z),M_Z(2−Z) are all invertible in E. Thus all late nodes are physically distinct. This is an original-field proof, not simple reduction of physical differences.

Eliminating the two ε's by only multiplying the displayed original equations gives
```
Δ λ = H,
Δ = ρ_Z M_X + ρ_X M_Z,
H = C₀ M_X M_Z −ρ_X M_Z V_X −ρ_Z M_X V_Z.
```
Exact arithmetic in E[t] gives Δ of degree two with unit leading coefficient and **exact** H=Δ·λ₀(t), deg λ₀≤2. The equation does not force λ=λ₀ when Δ=0; keep both cases.

* **Δ≠0 in the original field.** Set E_i=V_i+λ₀. For i=0,X,Z, exact divisions in E[t] give E_i=k_i M_i with k_i a unit constant. Hence b_i U_i=k_i b_i r_i, and **b_i r_i²=μ_i U_i/k_i even at b_i=0, r_i=0 or U_i=0**. Do not remove zero M_i. For donor sites use only E_i D_i(b_i r_i²)=U_i M_i², without dividing by E_i. Multiply the two genuine square moments by E_1E_2 and the nonzero Vandermonde V=∏_{i<l}(ξ_l−ξ_i). The numerator at position i is V/D_i times ξ_i^k times either M_i U_i E_1E_2/k_i (i=0,X,Z), or M_i² U_i E_other (donors). Subtract their sum from K_k V E_1E_2. Each resulting polynomial is **exactly divisible by V in E[t]**. At a physical t, V≠0 by the preceding original collision check. The two resulting true necessary quartics have original degrees 4,4. Full Euclid in E[t] returns 1, using only leading coefficients whose inverses in E were proved. Thus no regular solution, without any denominator assumption on a donor mass.
* **Δ=0 in the original field.** Work in the *whole* exceptional quadratic algebra E[t]/Δ; D_i is proved invertible there by exact Euclid for every site. The free λ remains unrelated to λ₀. Put A_i=λ+V_i. The pole-free equations in λ are
```
K_k ∏ A_i − ∑ ξ_i^k U_i M_i² D_i⁻¹ ∏_{l≠i} A_l = 0,   k=0,1.
```
These are obtained by multiplying the raw square readings; no A_i, m_i or b_i is divided. Their coefficients are all **exactly constant in t** after reduction modulo Δ (interchanging the two donors reflects t↦2−t). The calculation checks this coefficient by coefficient, including the zero coefficients, rather than assuming any simple roots or invertibility of a determinant in this algebra. Both original polynomials have degree five in the still-free mass. Their complete original E[λ] Euclid is 1. This excludes every possible exceptional donor and λ, including collisions in reductions and special source/donor/singleton mass zeros.

The dichotomy Δ≠0/Δ=0 is exhaustive at each physical tuple, and the original-field Bézout implications commute with every embedding into every characteristic-zero field. No physical tableau is ever specialized in either exclusion. Combining with the detected branch and the full depth≤6 and depth-seven coverage in the opening paragraph proves the stated active path bound.

## Independent receipts

1. `python3 -Bu certify.py` (python-flint 0.9.0) reconstructs the known bilateral fields, all original collision/degree/unit guards, regular and exceptional source polynomials, both full original Euclidean exclusions, and finite control coefficient arrays. On constrained machines the degree-28 original Euclid may take tens of seconds. No generated number-field library, guessed common factor or floating-point tolerance is used.
2. For independent controls the complete d7 place (193,76) has (x,y)=(145,31),(163,49); d28 at (103,84) has (55,49). Original d has full degree and a simple root, monic G splits at full degree, and each quadratic Δ has two distinct roots. Both quartic and both quintic leading coefficients remain nonzero at every required control. `python3 -Bu direct.py` (stdlib) starts with literal tree factorials, calibrated forward delayed words, and finite rational integration. At each of the three clock phases it recovers the two quartics by independent Vandermonde stage masses and seven row equations. On all six singular donor lifts it leaves the fourth mass free and interpolates the two actual **six-by-six mass determinants**. It tests every one of the 193 or 103 possible mass values, including five values per lift with a zero mass. All coefficients agree with the original-field outputs.
3. `python3 -Bu kernel.py` checks lossless coefficient transport into the [portable arithmetic module](../../lean/RKCert/ReviewedNative/SDIRK8DepthSevenSourceOnly.lean). `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` checks the nine complete coefficientwise Bézout unit identities and a distinct public import consumer. The stock gate is arithmetic only; the stronger original characteristic-zero result does not rely on those finite zeros or on a native tableau adapter.
