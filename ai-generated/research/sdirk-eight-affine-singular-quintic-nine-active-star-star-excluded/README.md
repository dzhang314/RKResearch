# Nine active weights: a singular coprime affine quintic cannot have two star ends

Characteristic zero; ten strict SDIRK stages of order at least eight, the first quadratic defect alone nonzero, and nine pairwise distinct nonfirst physical clocks, **all with individually nonzero ordinary weights**. Let deg T=1, deg S=5 for the original nine-site interpolants. In the singular quintic case gcd(S,W(S))≠1 with T,S coprime, **a star front together with an ordinary star rear is impossible**. The proof works in the original rational fields, not only over the reals or residue fields. It does not assume b₉=b₁₀, compare raw reverse endpoint reads, or identify this singularity with gcd(T,S)≠1. Other front/rear combinations and generic coprime quintics remain outside this result. The unrestricted real minimum interval stays **10–11**.

## Disjoint sites and the individual ratio

Write L=70ℓ₄=70X⁴−140X³+90X²−20X+1. The [singular-quintic identity](../sdirk-eight-affine-quintic-smooth-profile-excluded/README.md#singular-quintic-consequences-separately-by-support) gives S=P L for a genuine affine P, and ρ proportional to P. The [corrected cardinal identity](../sdirk-eight-silent-one-nine-site-pade/README.md) gives L R−D W(L)=κT² with κ≠0, where D is the actual monic degree-nine physical product. Indeed W(P L)=P W(L) by I(L)=0; P∣ρT² and coprimality force ρ proportional to P. No nonzero scalar evaluation was used in canceling the polynomial P. T is nonzero at every nonfirst site because S(cᵢ)=T(cᵢ)hᵢ there and S,T are coprime. It is nonzero at every Gaussian root of L for the same coprimality reason. At such a Gaussian root, D W(L)=−κT²≠0: no nonfirst clock is Gaussian. This also follows from the [earlier disjointness argument](../sdirk-eight-affine-quintic-shared-gauss-excluded/README.md).

Now, and only now, evaluate at each physical clock: its ordinary cardinal is R(cᵢ)=bᵢD′(cᵢ), while T(cᵢ) is its true reverse cardinal up to a common scalar. Thus the normalized **individual ratio** ωᵢ/bᵢ is proportional to L(cᵢ)/T(cᵢ); this remains valid at a root of P, where hᵢ may vanish. The forward amplitude is proportional to P(cᵢ)L(cᵢ)/T(cᵢ). Normalize the denominator line T₀ so the terminal ratio is 1 and scale the affine P accordingly. Every L(cᵢ),T₀(cᵢ) is nonzero; neither the forward P(cᵢ) values nor the original output weights have been canceled here.

## Centered star rear: the unordered pair and affine denominator are rational

Set g=γ≠0, x=c₁₀=1−g, z=x−g, c=c₉=z−gu, d=c₈=z+gu. The true relative ratios at x,c,d are 1,k,k with k=2−u²≠0; both orientations of u are possible. Distinctness of the actual three clocks gives u(1−u²)≠0. For an affine T₀, its three values L(x), L(c)/k, L(d)/k imply
```
(1−u)L(c)−(1+u)L(d)+2ukL(x) = 2u(1−u²)(t_d u²−t_n),
t_d=70g⁴,         t_n=gL′(z)+L(z)−2L(x).
```
Hence q=u²=t_n/t_d without dividing by a signed ratio or taking a square root. The pair is the **whole** monic B(X)=(X−z)²−g²q. Put kₙ=2t_d−t_n=t_d k≠0 and Λ=t_d L′(z)+g²t_n L‴(z)/6. Then
```
T̂(X)=kₙ L(x)+Λ(X−x)=kₙ T₀(X).
```
This is the true secant: its slope divided by kₙ equals [L(d)−L(c)]/[k(d−c)], and the terminal fixes its offset. Both distinct signs of the pair obey the two original readings, as checked by polynomial multiplication modulo t_d u²−t_n; all subsequent conditions use B or the common value k, never the chronological order between c and d. Λ≠0 because T is genuinely affine. No equality of ordinary or raw reverse values at c,d is inferred.

## True fourth and fifth calibrations

Let normalized head clocks A,B₀=2±√2, their h readings (A−1)/2,(B₀−1)/2, and E₂(Y)=Y²−4Y+2. The genuine cubic fourth reading is H₄(Y)=(6−18Y+9Y²−Y³)/8. Fit an affine numerator p(Y) via
```
p(Y)L(gY) ≡ (Y−1) T̂(gY)/2  (mod E₂).
```
The multiplier matrix determinant Δ=L(gA)L(gB₀) is nonzero by physical Gaussian disjointness. Using its two Cramer numerators write Pₐ=p₀+p₁Y and Tₐ(Y)=Δ T̂(gY). Then h(Y)=Pₐ(Y)L(gY)/Tₐ(Y) at every actual clean row, in the chosen normalization. The genuine-degree assumptions force p₁≠0: the physical numerator P has degree one because S has degree five, and neither g nor Δ vanishes. Define
```
Q(Y)=[Pₐ(Y)L(gY)−Tₐ(Y)H₄(Y)]/E₂(Y)=q₀+q₁Y+q₂Y²+q₃Y³.
```
The removed quadratic is the two earlier calibrated sites, distinct from the physical fourth and fifth. Q is a true cubic, q₃=70g⁴p₁≠0, and Q(s)=0 at s=c₄/g. The [universal clean-row rank bound and literal fifth gates](../sdirk-eight-clean-front-universal-fifth-clock/README.md) apply to nine individually clean rows.

There is no lost physical fourth-L pivot: let ℓ₁(Y) interpolate L(gY)/h at the two literal rows; D₄(Y)=[L(gY)−ℓ₁(Y)H₄(Y)]/E₂(Y)=d₂Y²+d₁Y+d₀. If D₄(s)=0, the other fourth residuals are not both zero, and the rank-three bound forces L(cᵢ)=ℓ₁(cᵢ/g)hᵢ on **all nine** clean sites. Since L(cᵢ)≠0 there, these give Tₐ(Y)=ℓ₁(Y)Pₐ(Y) at nine distinct Y. Their difference has degree at most two, hence it vanishes as a polynomial. A zero ℓ₁ cannot equal nonzero Tₐ. A nonconstant ℓ₁ gives degree two on the right (Pₐ genuinely affine); a nonzero constant makes Tₐ proportional to Pₐ, contradicting coprimality. A constant Pₐ is not a missing component because it would give S degree at most four. Thus D₄(s)≠0 without a positivity premise.

1. **Cubic fifth h₅=H₄(y)**, y=c₅/g: then Q(y)=0. The pure-four graph and the literal two-tap fifth give D₄(y)=D₄(s). Indeed the genuine fifth moment cancels its tap at the true fourth because (s−A)(s−B₀)≠0; the remaining two donors give the same constant fourth A h residual. Thus s+y=−d₁/d₂. The coprime original d₁,d₂ and y≠s guarantee d₂≠0 in this branch. See the [existing pure head derivation](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole6-star-cubic-closed/README.md#true-early-reconstruction), using only its first-five equations, not a marked sixth. The third root of Q is Z=−q₂/q₃+d₁/d₂, and Q(Z)=0. This includes the overlap with the affine fifth clock law whenever its amplitude is in fact cubic. Homogenize Q(Z) by its nonzero true denominator q₃d₂.
2. **Noncubic fifth:** the literal rank gate gives y=(3s−1)/2. Put η=(h₅−H₄(y))/[E₂(y)(y−s)]; all three actual gaps are nonzero. The genuine [fifth tap moment and pure-four comparison](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole6-star-zero-pivot-closed/README.md) give η U=V, with U=ℓ₁(y)+4D₄(s)(5−s)/3 and V=d₂(s+y)+d₁. This identity requires no sixth hypothesis; here D₄(s) was paid separately above. Substituting the true rational reading and Q(s)=0 gives
```
U [q₁+q₂(s+y)+q₃(s²+sy+y²)] − V Tₐ(y)=0.
```
Never divide by U, V or h₅. The displayed polynomial and the full cubic Q(s) must have a common finite s, so their padded resultant vanishes even on leading-coefficient drops.

The two original g projections have degrees 76 and 140. For each remove only gcds with actual nonzero scalars, with every original polynomial quotient multiplied back. On the cubic branch the contributions from g,kₙ,p₁ are 11,4,36 degrees; on the second branch 9,8,36. In particular a factor of p₁ can be excluded only because p₁ is the genuine complete numerator slope and Δ≠0. The retained diagonals are irreducible over ℚ of degrees **25 and 87**. No factor was discarded on the evidence of one modular reduction.

## Original-field test at all four Gaussian nodes

Form N₄ from the true sites 2–5. In the cubic-fifth field the two missing early sites are the complete pair with sum −d₁/d₂ and product q₁/q₃−Z(s+y) in Y units. Multiplying by the nonzero denominators gives their homogeneous physical quadratic without choosing an orientation. In the other field fraction-free Euclid of Q and the true fifth equation gives an exact **linear** common fourth equation; its nonzero leading is a unit in the irreducible degree-87 original field. The homogeneous fourth/fifth pair keeps its denominator; physical seventh is not inferred from these earlier equations.

Let G₇=N₄(X)(X−x)B(X) up to the known nonzero scalar. D=G₇H₂ with H₂ a rescaled quadratic on the remaining true sixth and seventh. Modulo L the corrected identity requires G₇ W(L) H₂ proportional to T̂². Thus the four vectors
```
G₇W(L),  XG₇W(L),  X²G₇W(L),  T̂²    (all reduced modulo L)
```
must be linearly dependent. [nodal.py](nodal.py) takes their determinant over each **original** number field: the remainders have degrees **24,86**, respectively, with gcd one against their defining degree-25 and 87 polynomials. This excludes all characteristic-zero embeddings, hence all real ones. No inversion of G₇, W(L), an individual Gaussian value, a chosen seventh clock or a sampled rank minor is needed.

The [independent solver](direct.py) uses the original degree-25/87 head diagonals at 20353 and 28921, retaining every residual field and both chronological orientations of the early pair. It reconstructs T₀ from L mod the rear quadratic and k; fits P at the two numerical early evaluations; and recomputes the true fourth. On the cubic branch it intersects Q(Y) and Q(s+y−Y) to keep the full symmetric physical pair. On the affine fifth branch it solves the three strict fifth moments afresh, evaluating both τ and A h, and intersects all three rank minors for the actual fourth rather than using η U=V. It tests the physical degree-seven quotient instead of the four Gaussian coordinates: put V=−T₀²/W(L) mod L, using the checked unit W(L). Then the coefficient columns L Xʲ mod G₇ (j=0,…,5) and V mod G₇ have rank seven; this contradicts any actual monic degree-nine D=L·(monic quintic)+κV containing G₇. All inverted denominators are explicitly checked in their respective field or full quotient. Per place there are 50 cubic and 174 other signed-head sections. These controls are not the basis of the original-field exclusion.

Run `python -Bu certify.py` and `python -Bu direct.py` with python-flint 0.9.0, then `python -Bu stock.py LEAN EMPTY_DIRECTORY`. The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8AffineSingularQuinticNineActiveStarStar.lean) checks four complete packed Bézout receipts of the two original determinants and diagonals. The RK extraction and exact rational computations are source proofs, not an end-to-end Lean tableau theorem.
