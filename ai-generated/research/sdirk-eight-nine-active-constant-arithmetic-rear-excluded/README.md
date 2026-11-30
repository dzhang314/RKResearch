# The arithmetic rear, and hence every constant reverse numerator with nine distinct ordinary weights, is impossible

Consider a strict ten-stage order-eight SDIRK tableau over a characteristic-zero field. Suppose its only nonzero quadratic defect is the first physical row, with zero individual ordinary weight, and the nine remaining weights are individually nonzero at nine pairwise distinct nonfirst clocks. The [nine-site reverse numerator](../sdirk-eight-silent-one-nine-site-pade/README.md), defined by T(cᵢ)=D′(cᵢ)wᵢ, **cannot be constant**. T is nonzero by the terminal identity. The [other rear geometry](../sdirk-eight-nine-active-constant-star-rear-excluded/README.md) was excluded separately. This packet proves the missing arithmetic rear at both literal heads and both head orientations. It does not exclude a nonconstant T, repeated nonfirst clocks, a different defect/support pattern, or a ten-stage method in general. The unconditional real interval remains 10–11.

## Physical chart and a degree-four interpolation at the rear

The [finite-diagonal theorem](../sdirk-eight-nine-active-constant-reverse-diagonal-finite/README.md) reduces the remaining shape to a coprime mixed quintic, with non-Gaussian literal clocks gA,gB and known normalized amplitudes a,b. Here g=γ, s=c₄/g and the true fourth amplitude is H₄(s). The [free-fourth packet](../sdirk-eight-nine-active-constant-free-fourth-excluded/README.md) separately excludes D₀=N=0. We only use the regular shape: D_g=D₀/g² and the true quintic slope σ₀ are nonzero. Set f(X)=d_h h(X/g), where h is the actual normalized quintic and d_h is its common denominator, after removing the nonzero gL(gA)L(gB) common content. Let L=70ℓ₄. The same source gives two genuine fifth cubics Z_τ,Z_α in y=c₅/g (four independent columns using h,Ch,L and τ or Ah), and their paid degree-(30,11) projection E(g,s).

On the arithmetic rear write x=1−g, c=x−gu, d=x−2gu, k=1+2u−u², H₃=−2+u+4u²−u³, J=2+3u−12u²+4u³. The [actual reverse-to-ordinary ratios](../sdirk-eight-nine-active-constant-nonunit-quintic-excluded/README.md#the-rear-fixes-the-diagonal-before-the-literal-head-is-used) at x,c,d divided by the terminal ratio are 1,k,−kJ/H₃. These ratios and all physical tail gaps are nonzero. The corresponding affine collinearity gives the polynomial U=[H₃f(d)+2Jf(c)−kJf(x)]/u². The exact division uses only the forbidden u=0. In (u,g,s) the grades of U are (6,11,3).

For the monic quartic in the corrected nodal identity, use the unique quadratic V₂ taking the values L(x), L(c)/k, −H₃L(d)/(kJ) at the three tail clocks. Let ρ interpolate f(x),f(c)/k there; it gives the actual third value whenever U=0. At scale K=2(gu)²kJ, compute without evaluating any inverse at a candidate:
```
V=K V₂=kJ L(x)(X−c)(X−d)−2J L(c)(X−x)(X−d)−H₃ L(d)(X−x)(X−c),
P=K ρ=2guJ[(X−c)k f(x)+(x−X)f(c)].
```
Write G₃=(X−x)(X−c)(X−d). The monic original quartic must be G₃(X)(X+η)+λV₂(X). At a true gap, fV−LP is zero at all three pegs. Its polynomial quotient by monic G₃, J₄, is therefore a genuine degree-at-most-four direction there. The algorithm takes the quotient even before U=0; no claim is made that the unspecialized remainder is identically zero. The nodal identity then forces f(z)(z+η)+λ′J₄(z)=0 at **every** early ordinary clock z, with a common scalar.

Take the three-row determinant in f,J₄,Xf at gA,gB,X; divide its two guaranteed factors (X−gA)(X−gB). Call the result F₄(X), in the literal-amplitude normalization of `arith_source.py`. The actual fourth requires F₄(gs)=0 even if its own amplitude vanishes. Exact original division by g u²D_g gives F(u,g,s), of grade (9,14,5). This division does not discard a free solution because that branch was separately closed. The polynomial [F₄(gY)−F₄(gs)]/(gY−gs) also contains the missing fifth on the physical fourth; the executable checks its smaller common u² scale, but the proved generic-fiber contradiction below uses direct seven-peg rows instead.

## Two complete exact projection recoveries

Any finite common u implies R(g,s)=Resᵤ(U,F) vanishes, whether or not a leading coefficient drops at a particular g,s. The raw bidegree ceilings are (183,57); the whole original calculation gives (183,52). Its actual factor g³⁴σ₀⁵ multiplies back in Q(v)[g,s], 2v²=1. Neither is zero in the regular chart. The remaining fourth polynomial S has original degree (119,42). Every actual g is therefore a zero of the padded Γ=Resₛ(S,E), whose original degree is exactly 2,569, at its ceiling 119·11+30·42.

Both calculations reconstruct **all** coefficients, not their degrees from one prime. Clear the rational scalar from each input and express it in the basis 1,√2. The sum over its coefficients of |a|+2|b| is submultiplicative. For original eliminant inputs P,Q of degrees m,n, (m+n)!‖P‖ⁿ‖Q‖ᵐ bounds the coefficient sum of the padded determinant, with a further 2⁹ safety factor in the script. At each Proth-certified prime k·2⁴⁰+1 the two √2 conjugates recover both integral coordinates of every output coefficient by CRT. Stop only after the product exceeds twice the rigorous coefficient bound. Primitive coefficient normalizations do not change zeros.

| head | R: primes / modulus bits / bound bits | Γ: primes / modulus bits / bound bits |
|:---|---:|---:|
| star | 11 / 628 / 623 | 139 / 7928 / 7900 |
| arithmetic | 14 / 799 / 745 | 211 / 12038 / 12008 |

Write Q₂₁ and Q₄ for the original singular-shape diagonal and bL(gA)−aL(gB), respectively. The cubic I₃ is the same degree-three leading-in-s common factor from the [star packet](../sdirk-eight-nine-active-constant-star-rear-excluded/README.md#recover-the-entire-first-projection-not-a-squarefree-modular-guess); the star opening also has I₄=g⁴−g³/2+3g²/28−g/84+1/1680 in gcd(lcₛS,lcₛE). The following **original** powers divide Γ by exact multiplication-back. They are **retained cases**, not zeros discarded because some modular projection became singular:

| head | original exceptional product | remaining H_* degree |
|:---|:---|---:|
| star | g²³² Q₂₁²⁰ Q₄⁴⁸ I₃⁶ I₄³ | 1695 |
| arithmetic | g¹⁷² Q₂₁²⁰ Q₄⁴⁸ I₃³ | 1776 |

## Finite fourths on the exceptional diagonal fields

Strictness excludes g=0. The other displayed polynomials are irreducible over Q(v), checked over the original exact quadratic domain. On each field the two genuine specialized s-degrees and the degree of the exact common finite fourth are as follows. The reported upper degrees are verified by a place preserving **the specialized degrees**, not by presuming the ambient 42 and 11 persist.

| diagonal | star head: degrees S,E; gcd | arithmetic head: degrees S,E; gcd | reason no physical fourth survives |
|:---|:---|:---|:---|
| Q₂₁ | 42,11; 2 | 42,11; 2 | double singular base |
| Q₄ | 37,11; 4 | 37,11; 4 | square of a quadratic dividing σ₀ |
| I₃ | 40,8; 1 | 40,10; 1 | common linear factor divides σ₀ |
| I₄ | 41,8; 0 | not present | no finite common fourth |

For Q₂₁, gcd(D_g,N) is originally monic linear. S,E and their s-derivatives vanish at this root by direct original-field evaluation. For Q₄ the exact degree-two gcd of σ₀,E is squared, and that square divides **both** S,E over the original field. On I₃ the linear common factor is computed with σ₀,S,E, so genuine slope loss is proved, not inferred from its residue. Hensel places at the simple Q-roots above 30119 retain the precise s-degrees and bound the whole gcd by the respective values in the table. On the arithmetic head the mixed-base relation A(g)+vB(g)=0 reconstructs v=−A/B in its exact absolute norm field as in the prior packet. This deals separately with a physical finite fourth and a contact at infinity. The diagonal Q₂₁ is handled even though its earlier exclusion concerned only a *singular fourth*, not other regular fourths at the same g.

## Every root of the remaining original diagonal is tested in order

At both 30119 and 30137, for both v embeddings and each head, the original H_* retains its full degree and is squarefree. Its coefficients, and all exact input coefficients used after the primitive divisions, are integral at these places with nonzero reduction. `direct_projection` also recomputes the entire two-step modular projection and confirms that its remaining monic core is the reduction of the **original** H_*. Any characteristic-zero root g is thus integral by its monic normalization, and belongs to a tested residue. All irreducible base factors are included; Frobenius supplies their other roots.

1. Over each diagonal residue, S and E have their full grades 42 and 11 and the common s-polynomial is exactly linear. At least one monic polynomial, and indeed both, therefore makes every true fourth integral. The literal amplitude solve in M(gY),L(gY),Y L(gY) at A,B,s has an invertible pivot; it gives the actual quintic integrally, with nonzero slope and the three required predecessor gaps intact.
2. Form both true physical fifth equations from the three distinct strict taps and four-row determinants in [h,Yh,L,τ] and [h,Yh,L,Ah]. Remove only the actual chronological factors (Y−A)(Y−B)(Y−s); the direct monic quotients are integral. At least one cubic keeps its leading coefficient and their common polynomial is exactly linear. All fifths are integral and covered. This is unrelated to a hypothetical equality between stage weights.
3. With that s and y, the actual rear collinearity polynomial U has original grade six and retains full grade, so u is integral too. Form two independent six-row coefficient determinants for the monic quartic and its scale: first use front pegs A,B,s and x,c,d; then A,B,y and x,c,d. In both, the three physical rear ratios, including −kJ/H₃ at eight, are those stated above. These are required determinants without division at y or by a Gauss value. The first shares exactly one gap with U; the second has nonzero resultant with that common linear gap. Thus no residue and hence no characteristic-zero lift survives.

Per embedding every one of 1,695 (star opening) or 1,776 (arithmetic opening) generic diagonals has one fourth, one fifth and no final gap. The proof ledger records, on each irreducible diagonal component, a product of leading coefficients, the literal Cramer determinant and quintic slope, and Bézout/resultant witnesses for the strict fourth, fifth and rear gcds. Its nonzero field norm goes into the [public stock Init receipts](../../lean/RKCert/ReviewedNative/SDIRK8NineActiveConstantArithmeticRear.lean). To keep those receipts small, their coordinate variable labels the **irreducible components**, not all 1,695 or 1,776 roots: each nonzero norm certifies the entire component's conjugates. The stock module checks the eight component-ledger Bézout identities; the norm computations, polynomial reconstruction and physical bridges are source mathematics.

Run `python -Bu certify.py` and `python -Bu direct.py` with python-flint 0.9.0 and SymPy; keep its earlier sibling dependencies. The independent gap-first control at 20113,20129 obtains each u before the physical fifth, builds Q₄ by three-tail interpolation plus two literal front equations, checks the third front, and reconstructs the entire original degree-nine nodal polynomial. In every one of the 1,695/1,776 sections, the cubic of the missing three clocks is a unit against the independent degree-six determinant [h,Yh,τ,Ah] of the literal fifth. This does not reuse the main proof’s two six-row minors for the final obstruction. `python -Bu stock.py LEAN EMPTY_DIRECTORY` checks the eight public imports.
