# The last arithmetic rear in the eight-distinct reverse-silent one-literal affine-coprime chart

At ten-stage strict SDIRK8 in characteristic zero, take the [one-literal affine-coprime chart](../sdirk-eight-one-front-coprime-full-clock-finite/README.md): the only nonzero quadratic defect is at the ordinary-weight-zero first, eight actual nonzero individual weights have distinct clocks, the additional silent row has zero reverse read, one of stages two and three is ordinary, and the nonconstant affine denominator q is coprime to the shifted fourth Legendre polynomial L. Here the physical opening and the rear are **both arithmetic**. Both choices of the ordinary literal are excluded, without ordering the coefficient field and without assuming equal ordinary weights. The earlier [arithmetic-head/star-rear](../sdirk-eight-one-front-coprime-arithmetic-head-star-rear-excluded/README.md) and [complete star head](../sdirk-eight-one-front-coprime-linear-fifth-arithmetic-rear-excluded/README.md) close the complementary cases. This is not an unconditional stage bound: strict real SDIRK8 remains **10–11**.

## Same physical fifth and same physical rear gap

Write g=γ≠0, A=2+2v, B=3+4v with 2v²=1, a=A or B the ordinary literal, s=c₄/g, and y=c₅/g. In particular A,B are chronological, not interchangeable by reflection. The [true calibration](../sdirk-eight-one-front-coprime-full-clock-finite/README.md) supplies D(g,s)=0 of grades (12,7) and three genuine necessary y-cubics Eτ,EA,K on the same fifth (Eτ,EA are the actual pure-four calibrations; K is the two-amplitude tap cross-product). The nonzero actual fourth amplitude is H(s); s differs from both literal clocks. The ordinary affine denominator q=q₀+q₁X satisfies q₁≠0, U=q₁⁴L(−q₀/q₁)≠0 and L(ga)L(gs)≠0. At each ordinary site q is nonzero, h is proportional to L/q. The fifth is not assigned the silent literal’s amplitude. Its clock can equal that silent clock.

Set x=1−g, c=x−gu, d=x−2gu with physical u≠0, k=1+2u−u², H₃=−2+u+4u²−u³, J=4u³−12u²+3u+2. The actual affine reverse read and arithmetic geometry give the necessary polynomial
```
T = [H₃ L(d)q(c)q(x) + 2J L(c)q(d)q(x) − kJ L(x)q(c)q(d)]/u² .
```
The division is exact and its divisor physically nonzero. The normalized affine reverse line may be taken as ρ(X)=(X−c)kL(x)q(c)+(x−X)L(c)q(x). The six known ordinary pegs ga,gs,gy,x,c,d have product G of their monic linear factors. Modulo monic ℓ=L/70, let W(X)=I((ℓ(X)−ℓ(Y))/(X−Y)); W is invertible there. In ℓ’s four-dimensional quotient the three columns G,XG,X²G and ρq²/W are linearly dependent, by the [true eight-site ordinary nodal identity](../sdirk-eight-one-front-coprime-linear-fifth-arithmetic-rear-excluded/README.md). No Gauss value of G is inverted. Their determinant, divided exactly by uL(x), gives F(u,g,s,y), a necessary fourth y-cubic at the same actual u as T. The [separate Gaussian-terminal exclusion](../sdirk-eight-silent-one-eight-coprime-one-front-terminal/README.md) pays L(x)≠0 here; earlier rear sites may be Gauss.

The four cubic coefficient rows Eτ,EA,K,F annihilate (1,y,y²,y³). Their determinant N therefore vanishes without any rank hypothesis on a three-row submatrix. Its (u,g,s)-grades are (9,42,22). Over Q(v) the exact factors (s−a)² H(s)L(ga)L(gs) divide N, with original-field multiplication-back checked. Call the remaining polynomial N₁; its grades are (9,34,13), while those of T are (5,14,6). Both vanish at the physical u; at a leading drop their padded common-root resultant still vanishes.

## Nested original-field resultants, including the global saturation

Over Z[ξ], ξ=2v, up to nonzero constant scalings put
```
R = Res_u(T,N₁),        R = g¹⁹ U³ q(x)² R₁,
P = Res_s(D,R₁),        J₀ = Res_s(D,U).
```
The actual grades of R and R₁ are (296,119) and (207,77). The first is not guessed from the reductions: degree arithmetic gives 9·14+5·34=296, 9·6+5·13=119. The exact simultaneous two-coordinate reconstruction fills this whole box, then divides by **the original U three times**, not just a mod-p factor of the pole; all divisions multiply back. The last projection P attains 7·207+12·77=2373; J₀ has actual degree 284. The coordinate CRT bounds are obtained by clearing denominators and bounding the Sylvester determinant via
`2^floor((m+n)/2)(m+n)!‖A‖₁ⁿ‖B‖₁ᵐ`. Both split embeddings are reconstructed and every eliminated degree is independently preserved at each prime; the joint prime product exceeds twice the bound. Signed coefficients and all exact divisor identities are checked before the proof-place census.

| ordinary literal | inner R: primes (bits needed/product) | P: primes (bits) | J₀: primes (bits) |
|:---|:---|:---|:---|
| physical 2 | 19 (1040/1084) | 168 (9582/9583) | 22 (1208/1255) |
| physical 3 | 20 (1112/1141) | 176 (10037/10040) | 23 (1286/1312) |

The rational squarefree parts of the conjugate norms of P,J₀ have degrees 3562 and 520; their union V has degree 3962 in each slot. At both primes 20353 and 28921 the full degree is preserved and V is coprime to its derivative. The proof verifies the bivariate R₁ coefficientwise up to a nonzero scalar, not just the projected degrees, and separately identifies both exact projected polynomials at each proof embedding.

## Every reduction is paid

A true g is algebraic and integral at the chosen place since P has unit leading coefficient there. The degree-seven D lead at each possible g residue makes s integral too. The full D and R₁ have respective grades 7 and 77 at every residue. Their gcd in s is either linear or a square of one linear factor; *every* available fourth residue is kept. At nonpole points the actual Eτ lead has grade three, so y is integral. The u-leading coefficient of T has grade five there, so u is integral even at a double-fifth residue. These monic integrality steps exclude no possible characteristic-zero behavior at infinity.

Each proof place, both embeddings and both physical literal slots give the following counts of **geometric diagonal residues** (not tableaux):

| diagonal multiplicity in P | number | actual obstruction |
|:---|---:|:---|
| 5 | 60 | True affine pole, with a separate characteristic-zero lift below. |
| 5 | 16 | Unique fourth and common fifth; T and F in u are coprime. |
| 10 | 32 | Unique repeated fourth, two distinct fifth candidates; **both** fail the arithmetic rear. |
| 1 | 1,673 | Unique fourth, fifth and rear gap; the actual sixth quintic is coprime to the signed missing-pair quadratic. |

Thus there are 1,781 distinct g residues and full degree 2373, not 1,781 simple roots. In the 32 repeated-fourth fibers the three genuine fifth cubics have squarefree quadratic gcd Y₂. As a polynomial in y, Resᵤ(T,F(y)) has degree ≤5·3=15; coefficient-scale-correct interpolation at 16 values gives its full degree 15, coprime to Y₂. At sample values where degᵤ F drops, the actual resultant is multiplied by lc(T)^(9−deg F), or zero if F vanishes. We do not select just one of the fifths or infer a rear from the cubic coefficient determinant.

For the 60 putative pole values, J₀ has unit lead and vanishes at the particular residue; some characteristic-zero J₀-root therefore lies above that residue. It and the physical P-root belong to V, whose distinct roots have distinct reductions, hence they coincide. At that g the resultant J₀ forces a common finite D,U root: D has unit leading coefficient, ruling out a common root at infinity. Its reduction and the physical fourth are the *same* root, since gcd(D,U)=gcd(D,R₁) is linear there. D′ is nonzero at this residue, so at the same characteristic-zero g the two roots of D are identical. Thus the physical U itself vanishes, a contradiction. Merely seeing a modular pole factor would not prove this.

For the 1,673 regular values, all stage gaps and denominators used are units, including q at each of the six ordinary pegs. Apply the [actual signed inverse moments for the two unidentified sites](../sdirk-eight-one-front-coprime-full-clock-finite/README.md#the-two-missing-sites-and-the-true-ordinary-weights). If mⱼ=∑bᵢcᵢʲG(cᵢ)/q(cᵢ)², j≤3, the physical c₆/g is a root of
```
(m₀m₂−m₁²)g²Z²+(m₁m₂−m₀m₃)gZ +m₁m₃−m₂² .
```
The true [four-predecessor, five-read sixth-stage equation](../sdirk-eight-one-front-coprime-arithmetic-head-star-rear-excluded/README.md) gives a quintic at this same physical sixth. The quadratic retains its leading coefficient (so the actual sixth is again integral), the quintic has degree five, and their gcd is one, including the chronological sites padded in the quintic. No original terminal weights were equated or replaced by reverse ratios.

## Scope and reproducers

Run `python -Bu certify.py` and independently `python -Bu direct.py` with python-flint 0.9.0 and SymPy. The second script builds the three literal fifth-tap polynomials independently, uses four Gaussian evaluations for the nodal determinant and the tilted fourth coordinate s+5g, then recovers the missing quadratic by four Gaussian Cramer rows. It compares against the actual five-by-five sixth determinant. At 30119,30137, both embeddings in both slots, all 1,673 regular sections are retained, including 876 with a known Gauss contact and 797 without. The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8OneFrontCoprimeArithmeticHeadsArithmeticRear.lean) checks prime/height bounds and arithmetic Bézout identities; invoke `python -Bu stock.py LEAN EMPTY_DIRECTORY` for its public importer. The tableau-level implications and CRT/fiber reconstruction are source proofs, not end-to-end Lean theorems.

The earlier [constant one-front](../sdirk-eight-silent-one-eight-constant-one-front/README.md) and [shared-Gauss one-front](../sdirk-eight-silent-one-eight-shared-gauss-one-front/README.md) cases exhaust the other possible nonzero denominators of degree ≤1. With both ordinary literals the [arithmetic and linked star/constant/shared exclusions](../sdirk-eight-silent-one-eight-coprime-arithmetic/README.md) already cover all cases. Eight nonzero weights leave only one silent row besides the first, so both literal rows cannot be silent. Consequently **eight distinct ordinary-active sites and zero actual reverse read at the extra silent stage are impossible in the strict, ten-stage, single-dirty-first chart**. Repeated ordinary sites, nonzero extra reverse read, nine active weights and multiple dirty rows are not covered by this join.
