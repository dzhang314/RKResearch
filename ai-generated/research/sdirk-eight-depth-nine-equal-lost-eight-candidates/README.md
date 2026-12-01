# Eight possible real diagonals on the equal-ratio lost carrier component

Keep the [depth-nine equal-ratio all-dirty hypotheses](../sdirk-eight-depth-nine-equal-ratios-finite-diagonals/README.md): characteristic zero, ordinary order ≥8, common nonzero diagonal g, width at most ten, a nine-edge physical output path, individually nonzero quadratic defects, and matching ordinary/reverse initial normalized shifts u. Additionally suppose the primitive **bidegree-(7,6)** factor D(g,u) of the diagonal carrier vanishes. This is exactly the repeated original component on which all four normalized three-by-four cofactors vanish. We include its intersections with the (28,24) factor and any further rank loss.

Every such diagonal is a root of the explicit squarefree integer polynomial
```
(4g−1)(6g−1)(12g−1)(210g³−1)(8g²−8g+1)(24g²−12g+1).
```
There are exactly **eight real roots**: 1/4, 1/6, 1/12, the real cube root of 1/210, (1±1/√2)/2, and 1/4±√3/12. This is a *covering list*: it does not claim any listed root supports a tableau or that this component can occur. It does not cover the separate (28,24) component away from D or change the full real 10–11 width interval.

## Two raw symmetric bilinears, no original cofactor pivot

Use dimensionless fourth clocks x=c₃/g and y=c′₃/g in the two **actual local** readings. On the equal-ratio slice the first two [carrier equations](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md), det(T) and the mixed B,T coefficient, are symmetric in x,y. This follows from the transpose/reflection symmetry of the two N and I scalar readings, and is verified coefficientwise in ℤ[g,u]. After dividing the rows by 128g² and 1792g², respectively, write them
```
a+b(x+y)+cxy=0,          d+e(x+y)+fxy=0.
```
First form (bf−ce, cd−af, ae−bd); divide all three by their actual common divisor g u³(u−1)²(u−2), up to the common sign, and call the result (J,S,T). The proved nonzero initial shifts and [no-vertical result](../sdirk-eight-depth-nine-no-vertical-ends/README.md) justify this division. Then **without dividing J** one has J(x+y)=S, Jxy=T. If J=0, both S and T must also be zero; this remains the full singular mask, not a rank-three reconstruction. Otherwise the two clocks are the roots of JX²−SX+T. There is no presumption that they are distinct, that either is rational over ℚ(g,u), or that both orientations have the same fourth coefficient.

## First three and the fourth incidence

For dimensionless clock X, put β=1+2u−u², k=4u−β(2−u), j=4u³−12u²+3u+2, τ=−βj/k. The early sites s₀,s₁,s₂=1,1+u,1+2u have normalized defects d₀,d₁,d₂=1,β,τ. Here g,u,β,k,j,u−1,u−2 are all genuinely nonzero, by the [full early-root argument](../sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/README.md). Put L(z)=70z⁴−140z³+90z²−20z+1. Let D̄/(2u²k) interpolate the dᵢ at sᵢ and P̄/(2u²βj) interpolate L(gsᵢ)/dᵢ; call their constant denominators h_d,h_p respectively (independent of X). The bars are integral quadratics; use d_l,p_l for their X-power coefficients below, not for the three original readings. Define their centered odd numerators and even determinant
```
d_o=g d₁+d₂,   p_o=g p₁+p₂,
d_c=4g²d₀+2gd₁+d₂,  p_c=4g²p₀+2gp₁+p₂,  E=p_c d₂−d_c p₂.
```
The quadratic coefficient d₂=2u²(u−2)(u−1)² is a physical unit. These are simply the even/odd coordinates about X=1/(2g).

Let λ≠0 be the original defect divided by the locally normalized reflected defect on the same stage, as in the [equal-ratio physical derivation](../sdirk-eight-depth-nine-equal-ratios-finite-diagonals/README.md#reflection-fixes-the-true-quartic-fit-not-the-tableau). The two parity equations there are (1−λ)(P_e+λB D_e)=0, (1+λ)(P_o−λB D_o)=0, using the unscaled interpolants.

* If λ=+1 and d_o≠0, use (ℓ,m)=(d_o,p_o). If d_o=0, p_o=0 is necessary; keep the full odd-lost mask.
* If λ=−1 then E=0 and use (ℓ,m)=(d₂,p₂); there is **no division by an unproved even-vector component** since d₂ is a unit.
* If λ differs from both ±1, then E=0 and K=p_o d₂+d_o p₂=0. These necessary equations require neither an odd denominator nor a nonzero even evaluation at the midpoint.

In the ±1 regular cases the true Legendre coefficients are B=h_d m/(h_pℓ) and A=(ℓP̄−mD̄)/(h_pℓ) in the local dimensionless clock. Both actual local fourth pairs satisfy L(gX)=z(A+Bz) with this same fit: the reflected B is λ²B=B, and the local three-clock interpolants at the same ratio are identical. This concerns normalized pairs in their own orientation, not equality of individual b.

The genuine fourth-row identity z V(X)=U(X) from the [paid ordinary/signed chronological derivation](../sdirk-eight-depth-nine-equal-ratios-finite-diagonals/README.md#the-paid-early-cubic-for-either-actual-fourth-clock) has integral coefficients
```
V=6h_d(X−1)−3βd₁−2d₂[β(1+X)+X−1],
U=β[6d₀X+3d₁X²+2d₂X³−6D̄(X)].
```
If either actual fourth equals a previous sᵢ in its own local chronology, V(sᵢ)=0 is necessary: otherwise its normalized defect is fixed to the same earlier value and the original simple physical (clock,defect) pairs would coincide. With J≠0 a hit also requires J sᵢ²−S sᵢ+T=0. We preserve these three masks explicitly. In particular a zero V(sᵢ) alone is **not** used to rule out a fourth at that clock.

If neither actual fourth is an occupied early clock, form the integer polynomial
```
F₆=h_pℓ L(gX)V²−(ℓP̄−mD̄)UV−h_d m U².
```
The monic product ∏(X−sᵢ) divides it exactly in ℤ[g,u][X], checked without specialization. The quotient has content 64u⁸(u−2)(u²−2u−1), times (u−1)² in the −1 phase, up to sign. These are physical units. Call the resulting cubic q₀+q₁X+q₂X²+q₃X³. It must vanish at both x,y even if its nominal leading coefficient drops. No division by V(x), V(y) or q₃ is used.

Modulo JX²−SX+T, the appropriately cleared constant and linear remainders are
```
R₀=q₀J²−q₂TJ−q₃ST,        R₁=q₁J²+q₂SJ+q₃(S²−TJ).
```
Their common content is 2u³(u−1)² in the +1 phase and 2u³ in the −1 phase, up to sign. Remove only this proved unit and use the same names. If x≠y both remainders vanish. If x=y, keep the separate discriminant and trace conditions S²−4TJ=0, 2R₀J+R₁S=0, without requiring that the cubic have a double root there. These are all necessary in the original field; a polynomial specialized to zero imposes no discarded leading or derivative hypothesis.

## Original elimination, not a modular candidate census

For each mask below take the gcd over ℤ[g] of the nominal original resultants, in u, of D(g,u) with each displayed condition. Since the same finite u is a root, the padded Sylvester matrix is singular even when a leading coefficient drops. No projection is reversed to infer existence. Write P₁=4g−1, P₂=6g−1, P₃=12g−1, P₄=210g³−1, P₅=8g²−8g+1, P₆=24g²−12g+1. Here are the **entire primitive gcds**, ignoring their overall sign only:

| Case | original conditions | gcd |
|---|---|---|
| Singular sum/product solve, any scale | J,S,T | g³⁶ P₂⁴P₄² |
| Occupied fourth at s₀ | V(s₀), Js₀²−Ss₀+T | g⁴P₂³P₅ |
| Occupied fourth at s₁ | V(s₁), Js₁²−Ss₁+T | gP₂²P₄P₆ |
| Occupied fourth at s₂ | V(s₂), Js₂²−Ss₂+T | P₂² |
| λ=+1, odd slope lost | d_o,p_o | g⁶P₁²P₂³P₃² |
| λ≠±1 | E,K | g¹²P₁⁴P₂⁴P₃⁴ |
| λ=+1, separate unoccupied fourths | R₀,R₁ | g⁸⁴P₂⁵P₄² |
| λ=+1, repeated unoccupied fourth | discriminant,trace | g⁷²P₁³P₂⁸P₃³P₄⁴P₅P₆² |
| λ=−1, separate unoccupied fourths | R₀,R₁,E | g¹²P₂⁴ |
| λ=−1, repeated unoccupied fourth | discriminant,trace,E | g¹²P₁³P₂⁴P₃³ |

In particular the two large +1 separate-fourth eliminants each have degree 416; their common factor is fully accounted for, without reading off g from numerical u approximations. Strict g≠0 removes only g. For exact real isolation, the sorted open intervals with endpoints divided by 1000 are (83,84), (105,106), (146,147), (166,167), (168,169), (249,251), (394,395), (853,854). Direct changes of sign and the elementary degree bounds for each quadratic, strict monotonicity of the cubic, and the three rational roots show these eight intervals contain all distinct real candidates. The admissibility of these diagonals has not been tested in this packet.

Use python-flint 0.9.0: run `python3 -Bu certify.py`, `python3 -Bu kernel.py`, and independently `python3 -Bu direct.py`. The original replay computes the primitive integer resultants and gcds, tests every divided content, and records all original resultant coefficient hashes, degrees and two full modular projections. The control re-evaluates each complete resultant at more distinct finite g than the degree bound 6·deg_g F+7·deg_u F, using true univariate resultants at full u degree; both primes preserve the degree of every projection and give exactly the certified gcds. It independently compares actual fourth-tap determinants and the two symmetric literal rooted bilinears at additional local controls. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` checks the [stock Init source](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineLostEightCandidates.lean) and a separate public consumer. The stock kernel verifies all ten primitive gcd coefficient factorizations after strict g-deflation and every rational isolating sign bracket, not an end-to-end HasOrder theorem.
