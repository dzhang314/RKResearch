# Original real DIRK14 matching-affine one-shared endpoint: fixed proper moments close the polar residual

**Exact scope.** In the original real width-19, C(2), full-E11 order-14, M6 double-gain, (1,1) nonzero-pool, local matching-affine chart take the class-algebra cleanless one-shared endpoint residual. Use the actual polar pure sixth and weighted seventh from the [genuine diagonal/recurrence reduction](../dirk14-m6-one-one-matching-affine-one-shared-polar-sixth-reduction/README.md). The remaining live-index-zero case is impossible, both if the true seventh is the first mark and if it is regular. This is not by itself the nonendpoint chronology join, another marked count, the three-row nonalgebra chart, or a stage interval change.

## 1. Move the already paid old moments to the five actual missing fixed roots

Let u be the single proper fixed marked clock in the chosen actual polar orientation, and let D₀=D/[429(x−u)] if D is written with leading coefficient 429; equivalently take the **monic** quintic of the other five fixed proper Lobatto roots. Write D₀(x)=Σ_(j=0)^5 d_j x^j. The actual fixed roots lie in (0,1) and are distinct. The five genuine earlier weighted clocks t_i are regular and distinct nonzero, and none is a root of D₀. The [actual doubled-class theorem](../dirk14-m6-one-one-matching-affine-cleanless-shared-structure/README.md) gives a genuine high ratio 1/ρ(t)=γ P₀(t)/D₀(t) on those regulars, for a common nonzero normalization γ and deg P₀≤2. Let h₅ be their true monic hull. The earlier packet gives the paid moments

    M_j=Σ_i t_i^j/[ρ(t_i) h₅′(t_i)],   M₀,…,M₆ nonzero,
    (j+1−λ) M_j=v(j+1) M_(j−1),   j=1,…,6,

where v is the actual nonzero weighted seventh and λ is real outside {−1,0,1,2,3,4,5,6,7}. Its true pure-sixth diagonal was retained. There is no restriction on the sign of λ or the regular candidate v beyond their earlier guards.

For any polynomial p of degree≤6, the true old moment functional M(p) is exactly

    Σ_(h₅(t)=0) γ p(t)P₀(t)/[D₀(t) h₅′(t)]
       = −Σ_(D₀(d)=0) γ p(d)P₀(d)/[h₅(d) D₀′(d)].

This is the fundamental leading Lagrange sum on the **simple** combined hull h₅ D₀ of degree ten: its numerator degree is at most 6+2=8, below nine. No real sign, ordering of movable clocks, or polynomial division at a physical weight is used. These fixed roots are not pretend physical rows; this is only an exact identity of the already paid moments. In particular M(D₀)=M(xD₀)=0. This holds whether the proposed weighted seventh is regular or is the first mark u; it imposes no regular profile on that marked amplitude.

## 2. Exact two normalizations and the marked branch

Set A_j=(j+1)! and B_j=(j+2)!/2. From the **actual** recurrence, normalizing independently by M₀ and by M₁ (both nonzero), respectively, gives the necessary equations

    F₀(λ,v)=Σ_(j=0)^5 d_j v^j A_j ∏_(s=j+2)^6 (s−λ)=0,
    F₁(λ,v)=Σ_(j=0)^5 d_j v^j B_j ∏_(s=j+3)^7 (s−λ)=0.

The first is M(D₀)/M₀ times ∏_(s=2)^6(s−λ), the second is M(xD₀)/M₁ times ∏_(s=3)^7(s−λ). All canceled factors are actually nonzero by the earlier live-index guard. Both polynomials have total degree at most five, and their top v⁵ coefficients are nonzero constants. Fixing v=u for the actual first marked head, they are two quintics in λ with true leading coefficient a nonzero scalar times d₀. Their fixed (5,5) Sylvester determinant is nonzero at all six u choices at each checked complete prime. An actual λ creating a common root would make the identical characteristic-zero determinant vanish. No reduction or regular-ratio assumption at that marked new head is needed.

## 3. In the genuinely regular seventh, the first v-polynomial must have a multiple root

Now suppose the weighted seventh v is regular. Its high ratio then obeys the same actual γ P₀/D₀ rule. The genuine six-weighted functional N of the endpoint reduction has the same fixed-root representation as M, with h₆=(x−v)h₅ replacing h₅, for every degree≤6 polynomial: combined simple degree eleven and numerator degree≤8 again ensure the required exact zero leading Lagrange coefficient. Thus N(xD₀)=0, without a supposition that the actual weighted v is one of the fixed missing nodes.

The earlier true high tap calculation gives N_j=(a_*+b_*(j+1))M_j for j=1,…,6 with b_*≠0. On anchored polynomials p of degree≤6 this is exactly

    N(p)=(a_*+b_*) M(p)+b_* M(x p′).

Take p=xD₀. Since M(p)=N(p)=0, this forces M(x² D₀′)=0. The already proved scalar recurrence on the same anchored p is

    M[(x−v)(x p)′/x − λ p]=0.

Here (x p)′/x is polynomial because p is anchored. For p=xD₀ the bracket includes (x−v)(2D₀+xD₀′). The known M(D₀)=M(xD₀)=M(x²D₀′)=0 reduce it to −vM(xD₀′)=0, whence M(xD₀′)=0 since v≠0. By the exact first normalization this is v times the partial v-derivative of F₀ after the same nonzero multiplier. It is not a derivative of stage coefficients or unknown weights with respect to a moving tableau. Consequently F₀(λ,v), F₁(λ,v), and ∂_vF₀(λ,v) all vanish at the actual regular candidate.

## 4. Exact padded bounds and guard divisor at the ratio heights

Let A(λ)=Res_v(F₀,F₁) and B(λ)=Res_v(F₀,∂_vF₀), with padded v-degrees (5,5) and (5,4). Their ratio degrees are at most 25 and 20, respectively. For A, each coefficient of v^j has λ-degree at most 5−j. In its ten Sylvester columns the shifts sum to 20, the row indices sum to 45, and ten caps of 5 give degree≤50−45+20=25. For B use four caps of 5 and five caps of 4, nine row indices summing to 36 and column shifts summing to 16, giving 20. These estimates hold before choosing a prime, and include all degree drops.

Over the original characteristic-zero fixed coefficient field, both A and B are exactly divisible by the following **degree-ten** guard product (additional factors are not removed):

    E(λ)=∏_(s=3)^6 (λ−s)^(s−2).

For each s, work in the normalized (λ−s)-valuation with all the fixed coefficients d_j constant. Write m=s−1. The coefficients of v^j of F₀ for j<m are all in (λ−s), and its v^m coefficient is a unit, because d_m≠0 (the five fixed roots are all positive). Thus exactly m of the five integral roots of F₀ reduce to zero, with multiplicity, in a splitting extension of this valuation. Integrality follows from the constant nonzero leading coefficient; higher roots or fractional valuations in that extension are not silently assumed to be base-field integral. If a root reducing to zero had 0<val(v)<1/m, its v^m term would be uniquely lowest: lower terms have coefficient valuation≥1 and higher degrees have larger valuation. This is impossible. Therefore all m such roots have val(v)≥1/m, allowing fractional value groups. Since F₁ coefficients below v^(m−1) vanish modulo λ−s, each such root contributes val(F₁)≥(m−1)/m; the same holds for ∂_vF₀, because its coefficients below v^(m−1) also vanish. The product formulas give at least m−1=s−2 in each resultant. Other roots contribute nonnegative valuation, and the leading coefficient factors are units. The four distinct exact factor powers follow, done prior to arithmetic reductions. No factor λ=0 or other monitored parameter is divided merely because it appeared in a residue.

Every original λ guard excludes these four exact factors, so a true regular solution would force one common finite root of the characteristic-zero pair A/E,B/E, of degrees at most 15,10. The finite check below certifies their genuine full degrees and nonzero padded determinant. This proof does not need to take a residue of v. Conjugate or nonintegral real λ possibilities are also not lost: the final determinant is forced zero over the fixed coefficient field before any proposed root is reduced. Its lead degrees are also units at the checked places.

## 5. Independent fixed arithmetic replay

At 202751 and 202987, D/429 has six simple distinct proper residues; its leading coefficient (and all factorial denominators) is a unit. At every place over either prime its integral roots have those distinct simple residues. All six possible u values are included, generating the **actual** D₀ by synthetic division, not a separate choice of five of the remaining nodes. Direct mode additionally scans the fixed field roots independently and rebuilds the other-five product. The two degree-five marked polynomials and degree-25,20 outer resultants have full leads in each of the six choices; division by the exact monic E preserves the originals with full degrees 15,10. All marked and regular determinants are nonzero. No branch of the earlier allowed λ set was pruned using modular sign or magnitude.

Standard mode evaluates the outer resultants symbolically in the weighted clock variable at ratio samples, then uses finite-difference interpolation under the precise degree bounds. Direct mode constructs the literal padded Sylvester matrices for every evaluation, independently interpolates the outer polynomial by a Vandermonde solve, separately reconstructs both normalized moment recurrences at genuine unit-denominator samples, and tests the final padded (5,5) and (15,10) determinants directly. Both modes match the complete coefficient-stream digest, not just a count.

This closes both roles of the actual weighted seventh in the already reduced endpoint polar live-index-zero alternative. The separate off-endpoint proof and its eventual j=1 join are not replaced or widened here.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Exact mathematical proof and two python-flint arithmetic routes. No native Lean theorem or unrestricted bound.
