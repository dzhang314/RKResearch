# An original projection of the clean-source full chain and a finite-place integrality guard

Let a characteristic-zero, ordinary order-≥8 lower triangular RK tableau have common nonzero diagonal γ, at most ten stages, and a nine-edge active path. Assume its ordinary first ratio u satisfies β(u)=1+2u−u²=0. The [whole-fibre fourth-clock cofactor](../sdirk-eight-depth-nine-source-whole-fibre-cofactor-unit/README.md) is a unit on the true opposite-ratio fibre. Use the [four undivided original affine incidence minors](../sdirk-eight-depth-nine-source-previous-186-all-ranks-impossible/README.md#undivided-four-row-incidence-for-every-regular-original-point) I₀,I₁,I₂,I₃, where Iⱼ omits zero-based row j, and the [opposite-ratio Segre polynomial](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md) S(γ,u,V).

**Conclusion.** Over F=ℚ[u]/(u²−2u−1), the four raw univariate projections Rⱼ=Resᵥ(S,Iⱼ) are nonzero, of exact respective degrees **23,272, 23,272, 20,068, 16,708** in γ. The selected place of F above 1009 sends u to 440. All four leading coefficients are units there. Every physical γ is a common zero of the projections, hence is integral at **every extension of this chosen place** of the abstract embedded source field. Their monic original gcd has degree **at most 13,938** over F (norm degree at most 27,876 over ℚ). This is not an exclusion of the entire clean-source chart, a list of actual real roots or a conclusion that true fourth clocks are integral. In particular a nonzero original cofactor can reduce to zero; no residue factor is removed from an original polynomial here. The unrestricted real width interval is still 10–11.

## Degree at infinity in the original field

The four affine rows have V-degree bounds 68,68,116,167 for fixed γ in F, as in the [physical incidence construction](../sdirk-eight-depth-nine-source-previous-186-all-ranks-impossible/README.md). Thus the minors have V-degrees at most 351,351,303,252. Each is attained already after reduction; S has bidegree (42,18). No ranks, nodal derivatives, clock denominators or common polynomial contents of these four determinants are divided out. We use the norm formula
`Resᵥ(S,I) = lcᵥ(S)^(degᵥ I) · ∏ I(γ,Vᵢ)`
with multiplicities, so a true finite common root gives zero even if the specialized degrees drop. The polynomials are integral at the stated place.

Set t=1/γ. The t-constant part of t⁴²S(1/t,V) is a nonzero F-multiple of V¹²(V−1)³(2V−1)³, including its V-leading coefficient. At V=c=0,1,1/2 use V=c+tY. Exact expansion of the original polynomial gives t-adic content m=12,3,3, respectively, and after division by this *common symbolic* tᵐ, the t-constant polynomial in Y has degree exactly m and is squarefree. Each simple root lifts uniquely in the formal completion; these 12+3+3 distinct lifts exhaust the 18 roots. No infinity point with V divergent is lost, since the V-leading coefficient of t⁴²S is a unit. The primitive element is θ=Y+hu for an explicitly checked h: take the norm in u and factor over ℚ. The coprime u-linear coefficient recovers both u and Y in ℚ[θ]/G on each factor. It is not a numerical Galois-orbit assignment.

In the table, d is degree over F. The four entries are t-orders of the uncancelled Iⱼ on each lifted branch. For a row with degree d each order contributes d times to the product. The conjugate embedding of u has the same counts.

| c | d | I₀ | I₁ | I₂ | I₃ |
|---|---:|---:|---:|---:|---:|
| 0 | 2 | −396 | −396 | −340 | −287 |
| 0 | 2 | −400 | −400 | −344 | −290 |
| 0 | 8 | −431 | −431 | −372 | −308 |
| 1 | 1 | −530 | −530 | −454 | −382 |
| 1 | 2 | −566 | −566 | −487 | −404 |
| 1/2 | 1 | −588 | −588 | −504 | −426 |
| 1/2 | 2 | −620 | −620 | −533 | −445 |

The verifier solves the formal coefficients successively from the unit derivative. It evaluates the complete homogeneous clock/weight equations over each of the seven **original** number fields, retaining an explicit first unknown Laurent order at every operation. Nine coefficient steps suffice to obtain a nonzero term strictly below that unknown order in all 28 cases. Consequently the displayed orders are equalities, not lower bounds inferred from a numerical pole. Since ordₜ(lcᵥ S)=−42, the degree of each R is 42 degᵥ(I) minus its weighted order sum.

## Specialization, independence and scope

For the primitive representative, calibrate all four cofactors by the same integer content, take primitive S, and scale every forward T row by the same 2u². These are numerical units at the place and do not change physical zeros. For each primitive θ-polynomial the reduction at 1009 is full-degree and squarefree. We test **all** its residue factors with u=440, checking the finite roots have the correct total extension degree d. The exact number-field leading coefficient is reduced (with unit denominator) and independently reconstructed in the finite-field local jet; all match and are nonzero. Taking their norms gives leading residues 602,197,135,944. The [separate direct elimination](direct.py) uses precisely the previously published unscaled clock pairs and minors in the full ring 𝔽₁₀₀₉[γ,V]. To check conventions, if the raw common cofactor multiplier is h, rows 1,2,3,4 scale by h to powers 4,4,8,10, respectively, and by (2u²)⁻¹ each. The raw S differs by its own fixed numerical content. After these scale factors, the leading residues are **653,269,980,235**; the direct bivariate resultants reproduce those values, not merely the degrees. The direct path independently checks complete polynomial slices at three γ by 352 literal physical-prefix/cardinal probes each.

After dividing by a unit leading coefficient, each R is monic over the localized integer ring of F. A common zero is therefore integral, without a preferred Archimedean embedding. Its monic gcd also has integral coefficients: its roots are among those of an integral monic polynomial, and the valuation ring is integrally closed in F. The monic divisor reduces with full degree; it divides the entire reduced four-way gcd, whose degree is 13,938. The root of the source polynomial is the abstract u: for either physical real orientation, the place carrying u to 440 is selected on its own copy of F, not by mapping a chosen real γ to a presumed residue. No quartic clocks or individual output weights are asserted to be integral at this stage.

With python-flint 0.9.0 run `python3 -Bu certify.py`, `python3 -Bu kernel.py`, and separately `python3 -Bu direct.py`. The direct four-resultant replay takes roughly 70–85 s. The [portable stock Init receipt](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineSourceAffineInfinity.lean) checks the finite norm units and the four leading degree/products and imports via `python3 -Bu stock.py LEAN EMPTY_DIRECTORY`. The formal characteristic-zero Hensel calculation and its RK implication are source-level, not claimed as an end-to-end HasOrder kernel theorem.
