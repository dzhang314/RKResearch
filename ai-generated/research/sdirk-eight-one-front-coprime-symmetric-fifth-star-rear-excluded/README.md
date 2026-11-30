# The symmetric quadratic fifth closes the star head / star rear of the one-front affine-coprime chart

In the characteristic-zero [eight-distinct, reverse-silent, one-active-front chart](../sdirk-eight-one-front-coprime-full-clock-finite/README.md), the remaining **quadratic fifth component is impossible when both the opening and the rear are stars**. Joined with the [separate linear-fifth exclusion](../sdirk-eight-one-front-coprime-linear-fifth-star-rear-excluded/README.md), this excludes the entire star-head/star-rear sector. Either of the two physical literal stages can be the ordinary one: in the star there is no strict tap between them, so they commute. There is no sign or reality hypothesis.

The hypotheses include strict SDIRK order at least eight at width ten, a sole nonzero quadratic defect at the ordinarily silent first stage, exactly eight nonzero ordinary weights at eight distinct clocks, zero reverse read at the additional silent stage, exactly one ordinary stage among physical 2,3, and a nonconstant affine ordinary multiplier coprime to the shifted quartic Legendre polynomial L. An arithmetic head or an arithmetic rear remains outside this join, as do the other defect/support charts. The unrestricted real stage interval remains 10–11.

## Why the two middle stages really commute on this component

Write g for the nonzero strict diagonal and use normalized forward clocks. The one ordinary literal is at a=2+2v, the other at b=2−2v, with 2v²=1. Their actual amplitudes are (a−1)/2,(b−1)/2. Let s,y denote the ordinarily active fourth and fifth. The original fourth is at none of a,b and has nonzero amplitude H(s), where

    H(z)=−(z³−9z²+18z−6)/8.

This contains the literal reads too: H(a)=(a−1)/2 and H(b)=(b−1)/2. The exact [two fifth calibrations](../sdirk-eight-one-front-coprime-full-clock-finite/README.md#the-fourth-and-fifth-have-no-vertical-exceptional-fiber) are T₀+T₁h₅ and A₀+A₁h₅. Their cross-product gives (2y−3s+1)K₂(s,y)=0. On K₂=0, both calibrations already vanish at H(y): the two exact numerators are divisible by K₂ in Q(v)[s,y]. This would not determine h₅ if both slopes vanished. Put U=T₁/(s−a) and V=A₁/(s−a), both affine in y, and N=U₀V₁−V₀U₁. If both vanish then N(s)=Res_y(K₂,U)(s)=0; a common finite root always makes this padded resultant zero, even on a leading drop. The original polynomials have respective degrees 7,9 and gcd one over Q(√2), verified by fifth.py. Thus h₅=H(y).

For strict moments M₀=y−1−2h₅, M₁=y²/2−y−2h₅, M₂=y³/3−y²−4h₅/3, the actual tap from the fifth to the fourth, multiplied by (s−a)(s−b), equals M₂−(a+b)M₁+abM₀=0. Both gaps are nonzero, hence the tap is zero. Stages four and five can now be exchanged together with their later columns, preserving the triangular method and order. Applying the same true fourth result after this permutation gives H(y)≠0 and y≠a,b. The two ordinary clocks are distinct. This is why the silent b collision is impossible on **this** quadratic phase; the linear fifth proof did not exclude it by assumption.

## A one-parameter symmetric description in the original field

For S=s+y, J=sy, the exact relation is

    32K₂=J(S−a−5)−b(S−3)(S−6)+6.

At S=a+5 the numerator for J is 4(1−b)≠0. Thus J=[b(S−3)(S−6)−6]/(S−a−5). Work over symbolic S,J modulo z²−Sz+J. For H=h₀+h₁z and L(gz)=l₀+l₁z in that quotient, set

    δ=H(s)H(y)=h₀²+S h₀h₁+J h₁²,
    q₀=(h₀+S h₁)l₀+J h₁l₁,    q₁=h₀l₁−h₁l₀.

Then (q₀+q₁z)H(z)=δ L(gz) at s,y. Here L(X)=1−20X+90X²−140X³+70X⁴. Similarly interpolate the actual direct fourth τ₄(z) and Ah(z), divided by H, on the same two sites. Each stage has direct taps to a,b after the first feed: their zeroth and first clock moments determine those taps uniquely. Multiplication by δ gives two affine forms T=t₀+t₁z and V=u₀+u₁z. Both already match the actual literal a, as direct polynomial identities on this component. On every ordinary stage the actual reads are τ₄(z)=T(z)h(z)/δ and Ah(z)=V(z)h(z)/δ.

Unlike T and V, the required affine profile L/h at a gives a nontrivial condition. Multiply all seven interpolation coordinates by (S−a−5)³ to clear J. The literal defect H(a)(q₀+aq₁)−δL(ga) factors exactly as

    [(S−a−5)(a²−aS+J)] · (S³−18S²+99S−156) · [A(g)S−B(g)] / 16,
    A=1680g⁴−840g³+180g²−20g+1,   B=6720g⁴−4200g³+1080g²−140g+8.

The first bracket equals (S−a−5)(a−s)(a−y) and is nonzero. The next cubic divides the cleared δ, so it cannot vanish at an actual pair either. Finally gcd(A,B)=1 in Q[g]. Therefore **every** physical g satisfies A(g)≠0 and S=B/A, including leading-drop cases from earlier presentations. Substitute into the seven coordinates homogeneously to common S-grade six, then divide their common rational coefficient polynomial of degree 12. This division is legal because the evaluated δ is nonzero. All remaining interpolation data and the early monic quadratic are rational functions of g and v. Both orders of s,y were kept.

## Physical diagonal cut, with exact saturation before finite-field reduction

Use q(X)=gq₀+q₁X in physical time, so h(z)=δ L(gz)/(q₀+q₁z) in normalized time. Up to one nonzero scaling, ordinary amplitudes are L/q; the formula is not imposed on the silent literal b to derive a nodal value. For x=1−g, t=1−2g and the rear pair t±√ω, take the actual star-rear law

    (2−u)(L/q)(x−gu)−u(L/q)(x−g(2−u))+2(u−1)(1+2u−u²)(L/q)(x)=0,
    ω=g²(u−1)².

After its three actual q-denominators and the nonzero gap factors u(u−1)(u−2) are cleared, it is affine in (u−1)² with nonzero slope at physical data by the [rear-pole proof](../sdirk-eight-one-front-coprime-full-clock-finite/README.md#no-identically-zero-rear-law). Evaluating the cleared law at 3,4 gives p₃,p₄. Put f₂=(p₄−p₃)/5, n=4f₂−p₃, d=f₂/g²; the latter is an original polynomial and d≠0. Then ω=n/d, with original n,d grades 38,36 in g. Retain both choices of the square root and hence both rear orders.

As in the [linear fifth determinant](../sdirk-eight-one-front-coprime-linear-fifth-star-rear-excluded/README.md#two-coordinate-model-with-all-scale-and-gap-choices-specified), let G be the six-peg polynomial, up to its paid denominator, with factors at ga,gs,gy,x,t±√ω. Here the middle pair is supplied by X²−gSX+g²J, so G does not depend on their ordering. Let k=2−ω/g² and m be the mean of L/q at the two rear pegs. The affine reverse multiplier ρ is proportional to (X−t)k(L/q)(x)+(x−X)m; this uses the actual rear ratios and never equates two ordinary weights. Its source clears only g², d, q(x), and q(t−√ω)q(t+√ω), all nonzero. For Lₘ=L/70 let W=I_Y[(Lₘ(X)−Lₘ(Y))/(X−Y)], with I(Yʲ)=1/(j+1). W is invertible modulo Lₘ. The determinant of G,XG,X²G,ρq²/W in the four-dimensional Lₘ quotient must vanish by the original eight-ordinary-site nodal identity. Its computed univariate f(g) has degree 297 over Q(v), and norm degree 594.

There is an **original-field factorization**, not just a modular census. Write U=q₁⁴L(−gq₀/q₁) for the degree-68 pole guard and V=q(x) of degree 17. Coprimality and the actual ordinary terminal give gUV≠0. The script saturation.py divides primitive(f) by primitive(g³ U²V) to degree 141; primitive normalizations are by nonzero rational constants. The gcd of the quotient and U in Q(v)[g] is a degree-44 Hₚ. Both original-field exact products are checked:

    primitive(f) = primitive(g³ U² V) Hₚ R,      U=Hₚ C,      deg C=24,  deg R=97.

Thus R(g)=0 at every physical point. The division algorithm uses the conjugate of the **divisor** to implement Euclidean polynomial division, asserts the remainder degree at every step and multiplies both final identities back in the original quadratic field. It never removes a norm just because the opposite embedding has a pole there. The rational squarefree union of the conjugate norms of f,g,U,V independently has degree 328 and retains all 328 simple geometric points at each proof prime. This is a secondary audit, not needed to justify the exact divisions.

## None of the 97 regular diagonals permits an actual sixth stage

At primes 20353 and 28921, both embeddings of Q(v) preserve degree 97 and squarefreeness of R. Every normalization coefficient is integral there and the leading coefficient is a unit. Hence any original root g is integral over a chosen extending valuation and specializes to a root of that very R. The 183 geometric residues of the raw determinant per embedding split as 1 diagonal, 68 pole, 17 remaining q(x) and 97 regular values. Every remaining residue has units for all denominators, normalized gaps, and every ordinary-peg q in the forward and rear computations. In particular both denominators for S,J, the rear slope d, δ, q₁, the affine pole guard and the terminal q are units. Thus these data, and the two pairs as roots of monic quadratics, are integral. This argument does not assume integrality of the original tableau or its individual weights.

As in the [masked moment proof](../sdirk-eight-one-front-coprime-full-clock-finite/README.md#the-two-missing-sites-and-the-true-ordinary-weights), construct the signed quadratic U₂ in normalized time from the six-peg-masked inverse-square ordinary moments at the affine pole. Its roots are the physical sixth and seventh in either order. Its leading coefficient is a unit on every one of the 97 residues; a hypothetical actual sixth is therefore integral. Write Q(z)=q₀+q₁z and C(z)=δL(gz). After multiplying the true strict reads by δQ(z), the four clock moments are

    M₀=δ[Q(z)(z−1)−2C],     M₁=δ[Q(z)(z²/2−z)−2C],
    M₂=δ[Q(z)(z³/3−z²)−4C/3],
    M₃=δQ(z)(z⁴/4−z³)+(T(z)−2δ)C.

The required amplitude read from the four literal nonfirst donors is (V(z)−δ)C. All four actual donors a,b,s,y have H as their amplitude, so their cubic reads enforce the true equation

    Γ(z)=(V(z)−δ)C−(6M₀−18M₁+9M₂−M₃)/8=0.

At each of the 97 residues Γ has degree five and has the three padded roots a,s,y; its **whole unreduced polynomial** is coprime to U₂. Thus even a colliding reduction of the actual sixth cannot give simultaneous vanishing. Both primes and both head embeddings reproduce this independently; no inversion of an unknown sixth gap is required. This excludes the phase over every characteristic-zero field containing putative tableau coefficients.

## Reproduction and independent control

Run `python -Bu certify.py` and `python -Bu literal.py` in this directory with python-flint 0.9.0 and SymPy. The exact program regenerates the Q(v) source coordinates, exact divisions and guards, and tests every irreducible factor of the residual polynomial at each proof embedding. The literal program does not import the primary construction. It works directly in F_p(g), uses predecessor solves in the two-dimensional algebra of each unordered pair, performs the trace test from the four separate Legendre roots instead of the coefficient-basis determinant, reconstructs the missing quadratic using four Cramer equations instead of inverse moments, and interpolates the literal five-by-five determinant on the four actual donor taps, with held-out sixth pegs. The primes 20297,20887 at both embeddings give 97 excluded regular points.

The [stock Lean module](../../lean/RKCert/ReviewedNative/SDIRK8OneFrontCoprimeSymmetricStarSlice.lean) checks ten carry-bounded coefficient Bézout receipts: two absolute radical separability checks, four nonvanishing-slope resultants and four complete 97-point unit gates including the unreduced sixth resultant, the missing-quadratic lead and all listed guards. To build and consume its public declarations, run `python -Bu stock.py LEAN EMPTY_DIRECTORY`. The number-field saturation, nodal bridge and characteristic-zero transfer are mathematical and executable proofs, not an end-to-end Lean tableau theorem.
