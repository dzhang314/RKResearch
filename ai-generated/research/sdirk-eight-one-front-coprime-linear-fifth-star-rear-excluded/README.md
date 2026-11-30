# Excluding the star opening, linear fifth phase, and star rear in the detected one-front chart

Over a characteristic-zero field take the [eight-distinct, one-active-front, reverse-silent affine-coprime chart](../sdirk-eight-one-front-coprime-full-clock-finite/README.md): strict ten-stage order at least eight, sole quadratic defect at ordinarily silent first, eight individually nonzero ordinary weights on eight distinct sites, additional silent stage with zero reverse read, one active literal front, affine nonconstant nodal multiplier q coprime to the shifted quartic Legendre polynomial L. Under a star head and star rear the actual normalized fourth and fifth **cannot satisfy `2y=3s−1`**. There is no reality or sign restriction. The complementary quadratic fifth or an arithmetic rear, the arithmetic head, and other defect/support charts are not excluded by this packet. The unrestricted real stage interval is still 10–11.

In a star head there is no strict tap between stages 2 and 3: both receive only from first. Exchanging these two stages preserves triangularity, order, and all later reads after permuting their columns. We may therefore put the ordinary one at physical second, `a=2+2v`, the silent one at `b=2−2v`, `2v²=1`, keeping both field embeddings. This is a genuine stage permutation on this star only.

## Two-coordinate model, with all scale and gap choices specified

Let `g=γ≠0, s=c₄/g, y=(3s−1)/2`, let H(s) be the actual fourth cubic, and put `L=1−20X+90X²−140X³+70X⁴` in physical time. The two genuine calibrated fifth equations in the [previous finite-diagonal calculation](../sdirk-eight-silent-one-eight-coprime-one-front-finite/README.md) have first been divided by `(y−a)(y−s)` at the ordinarily distinct fifth. At our linear y their remaining numerators coincide. Dividing once by the nonzero s−a gives the necessary single E(s,g), of (s,g) bidegree (5,4). This is not an assumption that fifth equals the silent clock or that it does not; y=b is retained. Normalize the affine profile denominator in physical coordinates by

    q₀=g [s H(s)L(ga)−a hₐ L(gs)]/(s−a),
    q₁=[hₐ L(gs)−H(s)L(ga)]/(s−a),      q(X)=q₀+q₁X,   hₐ=(a−1)/2.

Here q₁≠0 by the nonconstant chart, and q is nonzero at every ordinary site by the coprime chart. `h(z)=L(z)/q(z)` differs from the actual uniformly normalized ordinary amplitude by a single nonzero scale. The fourth is not at a root of H or L, and the known two active anchors fix that scale. The source never assigns this formula to the silent literal.

Put x=1−g, t=1−2g and write the two earlier terminal sites as t±g(u−1); `u=(c₁₀−c₉)/g, k=1+2u−u²`. All three sites are distinct and k≠0 by the [reverse-silent eight-active reduction](../sdirk-eight-silent-one-eight-reverse-vanish/README.md). In the undivided field the rear law is

    (2−u)h(x−gu)−u h(x−g(2−u))+2(u−1)k h(x)=0.

Clear its q denominators. Divide only by the distinct terminal gaps u(u−1)(u−2); the result is affine in (u−1)². By the [two original pole resultants](../sdirk-eight-one-front-coprime-full-clock-finite/README.md#no-identically-zero-rear-law) it is never identically zero at a genuine point. Hence its slope is nonzero there. Write the resulting exact equation as `d·ω=n` for `ω=g²(u−1)²`. In `geometry.py:raw`, with the prior denominator before stripping s−a, the coefficients f₀,f₁,f₂ obey f₁=−2f₂; the physically permitted polynomials are `d=f₂/[g²(s−a)²], n=(f₂−f₀)/(s−a)²`. Thus d≠0. Neither chronological order of the two rear sites is removed. Also `ω≠0, ω≠g²` at distinct terminal sites.

The six ordinary pegs ga,gs,gy,x,t±√ω have common polynomial, up to its nonzero clearing scale,

    G(X)=(X−ga)(X−gs)(X−gy)(X−x)[d(X−t)²−n].

For the affine shape ρ of the reverse multiplier, put
`m=(h(t+√ω)+h(t−√ω))/2`, so ρ may be scaled to `(X−t)k h(x)+(x−X)m`. Indeed the original active ratio at each of the earlier two terminals is the same k, while its value at x uses the individual ratio one; averaging an affine function at the symmetric pair gives its midpoint. This does **not** compare endpoint b weights. Write qₜ=q(t). The denominator of the middle read is `qₜ²−q₁²ω=q(c₈)q(c₉)≠0`. Its numerator is `qₜ[L(t)+L″(t)ω/2+70ω²]−q₁ω[L′(t)+L‴(t)ω/6]`. The source forms the polynomial ρ by multiplying the displayed affine shape by `g²d q(x)·[d qₜ²−q₁²n]`. These factors never vanish at a genuine point. The scaled ρ is nonzero: otherwise the physical affine multiplier vanishes both at x and its separate midpoint t, contradicting detection. No division by a Legendre value at a terminal peg is used here.

For monic quartic `Lₘ=L/70` put `W(X)=I_Y[(Lₘ(X)−Lₘ(Y))/(X−Y)]`, I(Yʲ)=1/(j+1). It is invertible modulo Lₘ over Q, verified in both independent sources. The existing [eight-site nodal identity](../sdirk-eight-silent-one-eight-reverse-vanish/README.md) forces, in the four-dimensional quotient modulo Lₘ, a dependence between the three multiples of G by 1,X,X² and `V=ρ q² W⁻¹`: the actual nodal polynomial is the six-peg polynomial times the missing monic quadratic, proportional to V in that quotient. Its determinant, f, must vanish.

## Reconstruct, rather than guess, every characteristic-zero projection

Take the scalar tilt T=s+3g. After replacing s=T−3g, the g-grade of E is exactly nine with nonzero constant leading coefficient in Q(v); make E monic. In the monic E quotient compute f and take `F(T)=Res_g(E,f)`. Every physical T zeros F by its actual finite g, independently of any specialized determinant degree. Also form the three *original* norms `J_z(T)=Res_g(E,z)` for

    z=g;        z=q(x);        z=q₁⁴ L(−q₀/q₁).

Each z is prohibited from vanishing physically. This does not imply its norm is nonzero at the T of a physical point: unrelated g's could have the same T. No division of F by these norms is made over the original field.

`original.py` retains the complete polynomials E(T,g), f(T,g), and guards over the original quadratic field; the first two grades are (5,9) and (105,8). Each scalar resultant is reconstructed **coefficientwise** in both integer coordinates. Write δ=2v, δ²=2; clear the actual constant denominators of the two inputs to give A,B∈Z[δ][T,g], with g-grades m,n. For either integer coordinate of their determinant the coefficient-sum bound is

    M=2^floor((m+n)/2) (m+n)! ||A||₁ⁿ ||B||₁ᵐ,

where the norm sums all absolute integer coordinates of all coefficients. This follows from the m+n term products in the Sylvester determinant and δ²=2. For distinct Proth primes `p=k2⁴⁰+1`, k odd and 0<k<2⁴⁰, a recorded witness has `a^((p−1)/2)=−1 mod p`: every prime divisor r has 2⁴⁰ dividing r−1, hence r>√p. The displayed root of 2 comes from an eighth root of unity; its negative is used separately. Both input denominators are units and the original g-grades m,n survive at both embeddings of every selected prime. The two signed residues recover both integer coordinates modulo p. The product exceeds 2M, so signed CRT recovers the true coefficients at **every** position up to the naive T degree, including genuine top cancellations. Only a common integer content is removed and it is tested as a unit at the proof places.

| scalar | naive cap | exact degree | distinct primes | sufficient bits / product bits |
|:---|---:|---:|---:|---:|
| J for g | 5 | 5 | 1 | 57 / 58 |
| J for q(x) | 67 | 37 | 9 | 472 / 514 |
| J for the affine pole | 220 | 148 | 40 | 2255 / 2281 |
| F | 985 | 717 | 206 | 11740 / 11752 |

The exact integer primitive coefficients are regenerated by `certify.py`; stable coordinate hashes are listed in `projection-digests.json`. Taking both conjugates and the squarefree union of **all four reconstructed scalars** gives a rational polynomial R of degree 966. The conjugate norm of F alone has degree 1434 and squarefree degree 966. R stays separable of degree 966 at **each** proof place 20353 and 28921. Every original input agrees coefficientwise with its separate finite constructor there, including both denominator multipliers, and every scalar is of its exact degree with unit leading coefficient at both embeddings.

## Why the 190 forbidden residues really are forbidden

Suppose a solution exists over an arbitrary characteristic-zero field. The unit leading coefficient of F first makes T algebraic and integral at a valuation over the chosen good place; the monic E makes g integral. Their reductions are a common root of the original E,f. No integrality of auxiliary tableau entries is assumed. There are 483 geometric T values at each embedding, including 293 regular and 190 more; the repeated norm factors were all retained. At each such residue the common g of E,f is a unique simple *linear gcd*. The following extra check is essential on the last 190.

At a residue reached by any of the 5 diagonal, 37 terminal-denominator or 148 pole cases, take z from the three forbidden quantities above. The original J_z is degree preserving with unit leading coefficient, so there is a characteristic-zero root T′ of J_z specializing to this **very same** T residue. Both T′ and the putative T are roots of the same rational R. The squarefree, degree-preserving reduction of R means distinct characteristic-zero roots cannot have equal residues: factor the monic polynomial in a splitting valued field. Hence T′=T. At that actual T, monic E and J_z(T)=0 give an integral g′ with E(T,g′)=z(T,g′)=0. The finite `gcd_g(E,z)` is exactly the same one linear factor as that of E,f there, and `∂E/∂g` is nonzero at its root. The reductions of g′ and the hypothesized g therefore coincide at a *simple* root of E(T,·); they coincide in characteristic zero as well. This forces the original forbidden z(T,g) to vanish. This proof resolves the possible different-g-at-one-T phenomenon, rather than deleting a modular guard.

## All 293 other values fail the actual sixth row

All normalization factors are checked to be units on these reductions: g, d, q₁, the affine pole, H(s), s−a,s−b,y−a,y−s, the physical q values at ga,gs,gy,x and their product at the other rear pair, k, all rear and six named ordinary gaps. There is no condition y−b≠0. Let r=−q₀/q₁ and now use the monic affine factor X−r. For the rationally signed moments `mⱼ=∑bᵢ cᵢʲ/(cᵢ−r)²`, ordinary accuracy and the two paid cubic defect moments give

    η=∑bᵢ/(cᵢ−r)=−W(r)/Lₘ(r),
    m₀=(W Lₘ′−W′Lₘ)(r)/Lₘ(r)²,    m₁=η+r m₀,
    mⱼ₊₂=1/(j+1)+2r mⱼ₊₁−r² mⱼ,     0≤j≤7.

Equivalently the ordinary rational Cauchy transform and its first derivative agree at r with W/Lₘ, by the original eight-site identity whose residual is a multiple of (X−r)². Masking these moments at the six named ordinary sites leaves the scaled quadratic U from the [finite-data proof](../sdirk-eight-one-front-coprime-full-clock-finite/README.md#the-two-missing-sites-and-the-true-ordinary-weights). Its normalized roots are the sixth and seventh in either physical order. Its leading coefficient is a unit throughout these 293 fibers.

On the actual four earlier nonfirst donors A=a,B=b,s,y define F₃=(X−a)(X−b)(X−s) and `H₂=H−lc(H)F₃`. Use the true candidate sixth clock z, its physical profile `h_z=hₐ q(ga)L(gz)/[L(ga)q(gz)]`, and the two required affine τ₄/h,Ah/h readings fixed by a and s. After the known first feed, the four required strict polynomial moments are `z−1−2h_z, z²/2−z−2h_z, z³/3−z²−4h_z/3, z⁴/4−z³+τ₄(z)−2h_z`. Write M for those reads, and A_req for the strict Ah read with its diagonal h_z removed. Then the one tap toward y has to satisfy both M(F₃) and A_req−M(H₂). This gives the necessary polynomial after clearing the actual affine profile denominators,

    F₃(y) [A_req−M(H₂)] + [H₂(y)−h_y] M(F₃)=0.

There is **no** division by F₃(y). The cleared polynomial has grade five on every regular residue. Monic division by the three padded roots a,s,y has zero remainder there; the residual quadratic has unit resultant with the whole missing-clock quadratic. The checker **also** verifies U(a),U(s),U(y) are units and the whole unreduced fifth-degree equation is coprime to U on every regular fiber. Thus the contradiction does not assume a true sixth remains distinct under specialization: the actual sixth is integral from the unit quadratic lead, while even the undivided true equation cannot vanish at either reduced missing site. This exhausts both missing chronology assignments, including any shared **silent** clock.

## Reproduction

Run `python -Bu certify.py` (python-flint 0.9.0, SymPy). For a direct second computation run `python -Bu literal.py`. It uses distinct primes 20297,20887 at both head embeddings, and a different tilt T=s+5g. The original fifth is interpolated from actual three-tap solves at test amplitudes zero and one with held-out γ,s checks. The radial equation is built from raw reverse reads at u=3,4. In place of the quotient-basis determinant it uses the four separate Gauss roots of Lₘ and the trace `∑V(ℓ)∏_{j≠ℓ}G(j)/Lₘ′(ℓ)` (a polynomial identity, valid even if a Gauss site is a peg). At each regular fiber the six-peg congruence reconstructs the two missing sites by four linear Cramer equations, rather than the inverse-moment recurrence. Finally it fits a five-by-five augmented determinant of the literal four-tap system with two held-out sixth-clock trials. It independently reproduces the 293 failed sixth reads and the 190 forbidden simple fibers; its alternate tilt is a control, not the source of the original 966-degree separability result.

The [public stock module](../../lean/RKCert/ReviewedNative/SDIRK8OneFrontCoprimeLinearStarSlice.lean) checks four exact Proth-product height bounds and ten carry-bounded finite Bézout identities: both rational radical derivative checks, four complete 293-point descendant resultants and four 190-point simple forbidden lifts (including coprimality after dividing the common linear root). Run `python -Bu stock.py LEAN EMPTY_DIRECTORY`. Characteristic-zero coefficient reconstruction, the simple-root lifting argument and the transfer from the RK tableau are accompanied by source proofs and executable checks; the stock receipts are not an end-to-end Lean RK theorem.
