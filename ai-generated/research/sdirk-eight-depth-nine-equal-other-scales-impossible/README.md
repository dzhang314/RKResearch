# No other reflected-defect scale at equal ratios on all-dirty depth nine

Let a characteristic-zero, lower triangular RK tableau with common nonzero g have ordinary order ≥8, width at most ten, exact active depth nine and all individual original quadratic defects nonzero. Suppose its ordinary and signed-reverse initial normalized ratios both equal u, and let λ be the original-to-normalized-reverse defect scale. **Neither λ=−1 nor any λ outside {+1,−1} is possible.** Combined with the [separate λ=+1 structural proof](../sdirk-eight-depth-nine-equal-positive-scale-impossible/README.md), this excludes equal first ratios on the all-dirty depth-nine chart. The scale is never zero by [weighted defect transport](../sdirk-eight-depth-seven-double-one-two-detected-square/README.md). This does not cover a nine-clean tableau, unequal ratios or all depth-eight possibilities and does not improve the unrestricted real interval 10–11.

## The exact parity base is smaller than the carrier

The [equal-ratio slice](../sdirk-eight-depth-nine-equal-ratios-finite-diagonals/README.md) has a primitive repeated carrier factor D of bidegree (7,6) and an irreducible remaining factor G of bidegree (28,24). The [complete exceptional-fiber no-go](../sdirk-eight-depth-nine-equal-lost-impossible/README.md) excludes D=0 over every characteristic-zero field. Thus G=0, D≠0. This implication does **not** assume that no isolated carrier cofactor can fail when D≠0.

Use the notation, normalized physical clock variable X=c/g, polynomial coefficients p_l,d_l, centered numerators p_o,d_o and unordered fourth-clock minors J,S,T of the [ten true masks](../sdirk-eight-depth-nine-equal-lost-eight-candidates/README.md). Their construction and early rank laws do not require D=0; only the *previous elimination* used that component. In particular d₂=2u²(u−2)(u−1)²≠0. The three true radii 1,1+u,1+2u are distinct, and the input factors g,u,u−1,u−2,β,k,j removed there are all genuinely nonzero on all-dirty depth nine. The raw even determinant E_raw=p_c d₂−d_c p₂ has the exact factorization E_raw=16gu⁴ E, with E primitive of bidegree **(5,8)**. Every scale λ≠+1 requires E=0 by the even parts of the true reflected Legendre fits. No division by an unknown odd slope or individual Legendre coefficient is involved.

The symmetric first two raw carrier bilinears always give J(x+y)=S and Jxy=T for the actual two normalized fourth clocks. The exact original discriminant S²−4TJ equals 4g²u⁶(u−1)⁴(u−2)²G in our sign normalization. More directly, off D the [raw antisymmetric third bilinear](../sdirk-eight-depth-nine-equal-positive-scale-impossible/README.md#actual-clock-symmetry-does-not-require-a-3-by-4-cofactor) forces x=y, before dividing any 3-by-4 cofactor or J. When J≠0, x=(S/2)/J. The polynomial S is exactly divisible by the integer 2; gcd(S,2J)=2. If J=0, keep J=S=T=0 as a separate exact stratum.

## Original conditions in addition to E=G=0

If λ differs from both signs, elimination of Bλ between the even quadratic coefficient and odd slope demands K=p_o d₂+d_o p₂=0, without dividing a slope.

At λ=−1 the original quartic coefficient B is determined by the even quadratic coefficient comparison, not by the odd slope: take (ℓ,m)=(d₂,p₂) in the earlier explicit true quartic fit. For J≠0 use the genuine fourth-row input identity z V(X)=U(X), the first three sites sᵢ=1,1+u,1+2u, and the primitive fourth cubic q=q₀+q₁X+q₂X²+q₃X³ of the [original occupied-root derivation](../sdirk-eight-depth-nine-equal-lost-eight-candidates/README.md#first-three-and-the-fourth-incidence). This is in the **actual** fourth stage, not a transported assumed clock. If x=sᵢ, V(sᵢ)=0 is necessary to avoid duplicating an original complete-intersection pair and S/2−J sᵢ=0 follows from its actual clock. Otherwise q(x)=0; the only divided factors are the three truly unoccupied early differences and the unit content previously proved for λ=−1. Thus Q=Σqᵢ(S/2)ⁱ J^(3−i)=0, with no division by the leading cubic coefficient or V(x). Its bidegree is (52,65). We do not apply this formula on J=0.

For any condition F in the following table form the **original** N_F(g)=Res_u(E,F) over the integers. A true physical u gives a kernel vector of the padded Sylvester matrix, so N_F(g)=0 also when a specialized leading coefficient or whole polynomial vanishes. The common base N_G is a nonzero polynomial of degree **308**. Compute the complete primitive gcd of N_G with every companion in each row:

| Scale and physical stratum | F in addition to G | degrees of N_F | whole primitive gcd |
|---|---|---|---|
| λ≠±1 | K | 79 | g⁷ |
| λ=−1, J=0 | J,S,T | 189,189,189 | g¹⁶ |
| λ=−1, J≠0, x not occupied | Q | 648 | g²⁴ |
| λ=−1, x=s₀ | V(s₀), S/2−Js₀ | 31,184 | g³ |
| λ=−1, x=s₁ | V(s₁), S/2−Js₁ | 35,194 | 1 |
| λ=−1, x=s₂ | V(s₂), S/2−Js₂ | 36,194 | 1 |

All six masks contradict strict g≠0 in characteristic zero. These are exact original univariate gcds; the proof neither promotes an unrelated modular root to an actual exclusion nor leaves unresolved exceptional algebraic diagonals.

Run `python3 -Bu certify.py`, `python3 -Bu kernel.py`, and independently `python3 -Bu direct.py` with python-flint 0.9.0. The original run verifies the carrier factor identities, parity content, all original resultants and their complete gcds. The alternate route evaluates every univariate u-resultant at more g-values than the bound 8·deg_g F+5·deg_u F at both 1009 and 1013 (retaining full u-degrees for interpolation) and verifies the six gcds and literal early clock/tap controls separately. The two strict-deflated degree-preserving projections and the six-mask product admit the explicit Bézout inverses checked by [the stock Init kernel](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineEqualOtherScales.lean). `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds it and a separate consumer. The physical and original-elimination implications are source proofs, not an end-to-end native order theorem.
