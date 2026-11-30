# Generic mixed quintic with nine active rows: neither literal front can be a Gauss clock

Consider strict ten-stage SDIRK8 over a characteristic-zero field, with the only nonzero quadratic defect at the weight-zero first and nine individually nonzero remaining weights at nine pairwise distinct clocks. Let T be the nonzero constant in the [nine-site interpolation](../sdirk-eight-silent-one-nine-site-pade/README.md); assume the actual S is quintic and coprime to its divided-difference polynomial W_S. If either physical stage **two or three** is a root of the fourth shifted Legendre polynomial, the tableau is impossible. Both actual head and rear geometries are covered, and no hypothesis concerning the other seven clocks being non-Gaussian or having nonzero cubic amplitudes is required. The [nonunit quintic](../sdirk-eight-nine-active-constant-nonunit-quintic-excluded/README.md), [degree-at-most-four](../sdirk-eight-nine-active-constant-quartic-excluded/README.md), and [pure quintic](../sdirk-eight-nine-active-constant-pure-quintic-excluded/README.md) have their own exclusions. The no-Gauss-literal generic mixed case, nonconstant T, and unconditional real 10–11 interval are not settled here.

## A division-free scalar reduction that also fixes every rear row

With monic shifted Legendre ℓⱼ, normalize S to H=(X−r)ℓ₄+dℓ₃; d≠0 by the [exact adjacent identity](../sdirk-eight-nine-active-constant-nonunit-quintic-excluded/README.md#classify-the-exceptional-family-as-polynomials-not-by-a-sampled-root) H W₄−ℓ₄ W_H=d/2800. For D the monic nine-node polynomial, the actual nine-site cardinal identity H(W_D+δ)−DW_H proportional to nonzero affine P₁ gives, by reduction modulo H,
```
D=H Q₄ + ℓ₄ P,     Q₄ monic quartic, P a constant multiple of P₁.
```
No W_H division is needed: the adjacent identity supplies its inverse. The full identity then gives W_D+δ=Q₄W_H+P W₄ and
```
ℓ₄(W_D+δ)−D W₄ = −(d/2800) Q₄ .
```
In particular Q₄(cᵢ) is a constant multiple of ℓ₄(cᵢ)bᵢ/wᵢ at **every** ordinary site since wᵢD′(cᵢ)=T≠0. This remains true even if H or P₁ vanishes there. A physical Gauss site ξ forces Q₄(ξ)=0. Put L=70ℓ₄, l(X)=L(X)/(X−ξ), Q₄=(X−ξ)Q₃, with Q₃ monic cubic. The nine-site corrected moment δ is not inferred from an unpaid equality.

## The actual front determines the profile from its fourth clock

Use normalized clocks A,B and amplitudes a,b at the literal fronts as in the [earlier nine-active front proof](../sdirk-eight-nine-active-constant-quartic-excluded/README.md#which-existing-physical-facts-carry-to-nine-active-rows). Write z for the normalized Gauss literal and t for the other, g=ξ/z. The original coefficient field Q(v,ξ) has degree eight, 2v²=1 and L(ξ)=0. We use the primitive element θ=ξ+v; `original.py` proves its polynomial irreducible and reconstructs both generators. L(gt) is a unit in this original field, so the other literal cannot simultaneously be Gauss.

Write M for the third shifted Legendre polynomial, h for the actual normalized amplitude and H₄(s) for the true [fourth three-tap cubic](../sdirk-eight-nine-active-constant-quartic-excluded/README.md#a-true-degree-five-gate-at-physical-five), s=c₄/g. With h_z,h_t the true literal values set e=h_z/M(ξ), b₀=(h_t−eM(gt))/L(gt). The generic mixed profile must have
```
h(Y)=e M(gY) + [b₀ + (Y−t) N(s)/D₀(s)] L(gY),
D₀(s)=L(gs)/(s−z),
N(s)=[H₄(s)−eM(gs)−b₀L(gs)]/[(s−t)(s−z)].
```
The padded quotients are exact over the original field; s differs from both literals. D₀,N have degrees 3,2. They reduce with these same degrees and are coprime at each proof place. If stage four were another Gauss node its original fourth equation would require D₀=N=0, impossible. Thus the displayed divisions lose no true fourth. Its quintic leading coefficient is nonzero, forcing N≠0. In the formulas below h denotes the actual profile (or, for polynomial computation, h times its common denominator D₀).

## Two actual affine-line anchors pay the false collisions

Use physical x=1−g, c=x−gu, d=x−g(2−u) or x−2gu, k=1+2u−u². Set (R,S)=(k,1) at the star rear and (−kJ,H₃) at arithmetic, where H₃=−2+u+4u²−u³ and J=2+3u−12u²+4u³. The [actual eighth and ninth ratio proof](../sdirk-eight-nine-active-constant-nonunit-quintic-excluded/README.md#the-rear-fixes-the-diagonal-before-the-literal-head-is-used) shows (wᵢ/bᵢ)/(w₁₀/b₁₀)=1,k,R/S on x,c,d. All these ratios are nonzero here because T is constant and all nine bᵢ are nonzero. Thus k,R,S are units. The true affine line P₁, normalized by a constant, interpolates h(x/g), h(c/g)/k, S h(d/g)/R at those three physical clocks. Its collinearity is the stage-accurate rear gap polynomial T₀, after division by the nonzero u(u−1)(u−2) at star or u² at arithmetic.

Let p_c(X),p_d(X) be the same normalized affine line computed from x,c or x,d respectively. Each satisfies the three rear values at a true solution; multiply away the known scale/gap denominators in the coefficient code. On the five other known sites gt,gs,x,c,d the unknown monic Q₃ and common scale λ satisfy
```
h(t)Q₃(gt) = λ l(gt) p(gt),       H₄(s)Q₃(gs) = λ l(gs) p(gs),
Q₃(x) = λ l(x),     kQ₃(c) = λ l(c),     RQ₃(d)=λ S l(d).
```
The last three are from Q₄(cᵢ) proportional to ℓ₄(cᵢ)bᵢ/wᵢ, not divisions by hᵢ. The common λ normalization follows also if one tail hᵢ vanishes: at most one root of the nonzero affine can occur and the other ratios fix it. In each calibration the five coefficient rows for (1,X,X²,X³ and the scale column) have determinant zero. Let F_c,F_d be the resulting **separately cleared and physically saturated** polynomials. Genuine factors for both include k³D₀(s)(s−t)(x−gs). The other factors, up to nonzero field constants, are:

| case | additional factors removed |
|:---|:---|
| star, c anchor | u³(c−gt)(c−gs)(d−x)(d−c) |
| star, d anchor | u(d−gt)(d−gs)(d−x)³(d−c) |
| arithmetic, c anchor | u⁵(c−gt)(c−gs) |
| arithmetic, d anchor | u⁵J²(d−gt)(d−gs) |

All divisions multiply back **in Q(θ)[u,s]**. These are true nonzero gaps or diagnosed nonzero ratios. It is crucial to retain both saturations: a base point of the c-projection can otherwise acquire an artificial d=gs or d=gt solution. We did not infer any characteristic-zero collision from a repeated residue.

## Original fourth projection; no uncounted infinity roots

In both chronological placements and both heads, the (u,s)-grades of T₀,F_c,F_d are (2,3),(4,6),(4,6) at star and (6,3),(7,6),(7,6) at arithmetic. Set Π=Resᵤ(T₀,F_c). A finite common u implies this padded determinant vanishes, including any leading drop. Its formal s cap is 24 or 57. Over Q(θ), `original.py` interpolates the entire determinant at cap+1 rational s-values; when either u grade drops it uses the correct padded leading multiplier and sign, and sets the padded determinant to zero if both grades drop. Thus the true degree is **24 or 55**, not merely the best observed at split primes. In arithmetic Π has the genuine degree-two factor N(s), checked by whole polynomial division and multiplication-back in Q(θ)[s]. The true N is nonzero so its removal costs no physical solution. The paid fourth equation has exact degree **24 or 53**.

At 30119 and 30137, with each of two v and four ξ embeddings, the original T₀,F_c,F_d,D₀,N and the entire fourth projection specialize coefficientwise up to units to the independent finite calculation; all stated degrees are retained. Thus each true s is integral and has been considered, not just the s-values visible in an unconstrained modular search. The strict-normalized quintic slope and D₀ are units on the remaining fourths, and the actual T₀ always retains its full u grade (2 or 6), proving u integral. The gcd of **all three** u equations is computed, retaining both gap roots when present.

| rear | good fourths | no common u | surviving fourths, gap count | true fifth |
|:---|---:|---:|---:|:---|
| star | 16 distinct, degree 24 | 8 | 8 fourths with two gaps each | all 16 fail |
| arithmetic | 53 distinct, degree 53 | 11 | 42 with a unique gap | all 42 fail |

For each surviving pair four of the five linear rows give an invertible cubic Cramer system; the fifth is checked directly. Substituting into D/(X−ξ), dividing by the five verified factors, and retaining the genuine degree-three leading coefficient gives the cubic of the three missing clocks. Hence the true fifth is integral and must annul this cubic. The [rank-three actual fifth](../sdirk-eight-nine-active-constant-quartic-excluded/README.md#a-true-degree-five-gate-at-physical-five), evaluated with the genuine *quintic* profile and its actual three predecessor taps, gives a degree-six equation at the same clock. The gcd is one in every fiber. No signs or unearned clock/weight equalities are used.

Run `python -Bu certify.py` with python-flint 0.9.0 and SymPy. The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8NineActiveConstantMixedLiteralGauss.lean) checks 128 proof-section Bézout receipts; `python -Bu stock.py LEAN EMPTY_DIRECTORY` verifies their public imports. Independently at 20297,20887, two v and four Gauss embeddings, `python -Bu direct.py` calibrates the known cubic directly by three-rear-point interpolation, uses the c,d line, projects **onto u first** (degrees 18 and 48), recovers the mixed profile at each fourth by an actual three-by-three solve, and compares the direct four-by-four fifth determinant to the missing cubic. All projections, lifting, and tableau-level implications remain source mathematics.
