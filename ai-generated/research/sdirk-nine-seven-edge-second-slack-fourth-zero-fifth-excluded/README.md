# Fourth singleton: neither fifth clock is zero, including the possible second dirty stage

Suppose an ordinary order-nine strict SDIRK tableau in characteristic zero has at most thirteen stages, exact active depth seven, ordinary cubic pure rank two, second slack start ℓ=2, ordinary first-pair parameter β=0 and forward singleton k=4. Neither of the two height-five shifts equals zero. In particular the **original source is now the only nonzero ordinary quadratic defect coordinate**, and R₂ as well as R₁ vanishes at the source. No individual weight or signed first-pair parameter β′ is assumed nonzero. The two free fifth shifts away from zero, and the k=3 singleton, are separate open cases in this argument. This is not an unrestricted stage bound.

Use the [seven-site distinctness, fifth-sum law and two marked projections](../sdirk-nine-seven-edge-second-slack-fourth-head-collisions-excluded/README.md), which are already proved for **all** fifth products. In its notation take the original product π=0 and S(X)=DX²−YX. Suppose one of the two fifth sites has shift zero, whether or not its defect is zero. The two sites vanish under S(H). **The source's R₂ reading need not vanish:** instead S(0)=0 annihilates it in every modified R₂ observation. Thus, stage by stage, on the original seven distinct old non-source rows the earlier homogeneous pencil formulas still represent S(h)(R₂)ᵢ together with (R₃)ᵢ. Even if any of those shifts is zero, the same multiplication, not division, is valid. The Möbius denominator D=μ₂(Xk_z) and μ₄(U)/λ's unique zero z_* have already been guarded; nothing requires Y≠0 here.

Use only six original rows in the order u,v,t,z,c,a. This discards the mobile x row only from the rank test, not from moment reconstruction. The genuine polynomial rank relation is
```
columns (V_h,(I−h)V_h,G_h T₀,h,G_h T₁,h):
   column₃ + β′·column₄ = αβ′·column₁ + η·column₂
```
as explained in the [signed elimination](../sdirk-nine-seven-edge-second-slack-fifth-singleton-excluded/README.md#the-unknown-b-can-be-eliminated-without-dividing-by-it) and the [correct ℓ=2 transport](../sdirk-nine-seven-edge-second-slack-sixth-singleton-excluded/transport.md). The fifth-singleton formula for the two fifth roots is **not** used: S is the k=4 polynomial above in the [original four-row implementation](../sdirk-nine-seven-edge-second-slack-fourth-head-collisions-excluded/pencil.py). All denominators in this argument are paid predecessor gaps, fixed coefficient-field units, or the already guarded D, not late taps, β′, or individual output weights. In particular all minors below are necessary even if the signed cubic rank calibration loses a coefficient, a stage's original b vanishes, or another stage has a zero shift.

In the exact rational algebra ℚ[q,u]/(D₈(q),u²−2u−1), v=2−u, form every four-row minor. Let Mⱼ be the quotient associated with a lexicographically ordered four-subset C of {0,…,5}, numbered from 0; h=(u,v,2q,z,3q,4q). Divide only by
```
(z−3q)^#{i∈C:i<4} · (z−z_*)^[4∈C] · ∏_{i∈C,i≠3}(z−hᵢ)^[3∈C].
```
All factors are nonzero in the characteristic-zero physical solution by the prior actual distinctness and μ₄(U)≠0. The program synthetic-divides every factor and multiplies back in the original coefficient algebra before making any reduction. The primitive retained degrees in (z,x) are bounded by (10,4) if 3∈C and (8,4) otherwise, and these are the exact degrees. No modular factor has been cancelled. Define the two quartic-padded projections in x by
```
R=Res(M₀,M₁),     L=Res(M₈+M₁₂,M₁₃+M₉).
```
Here the referenced sets are (0123),(0124),(0245),(1245),(1345),(0345). A physical finite x common to the four original input equations implies R(z)=L(z)=0 even if leading x-degrees drop on that fibre. Each projected degree in z is ≤4·8+4·10=72 by the original determinant degrees.

At each of the indicated prime places both q/donor constructions are complete (unit leading and simple chosen q root of the irreducible D₈; both distinct roots of the monic u quadratic). All rational denominators, and the degrees of all four original input expressions, are checked during reduction. The following raw full-degree units and consequent last Sylvester values are from the original polynomials, not fits selected at a putative physical prime:
```
p    q   donor choices   lc_z R   lc_z L   Res_z(R,L)
191 138     58,135         175       21          31
233  35     86,149          15       37          32
```
A putative original z therefore satisfies a degree-72 polynomial with valuation-unit leading term, is algebraic and integral under every prolongation of the chosen coefficient-field place, and its residue would be a common root of R,L. The complete reduced coprimality excludes it. **No integrality of x, fifth/sixth clocks, or either head's raw weights is required.** The argument also forbids original z that might have specialized to a previously divided z-boundary, since division was performed only in the original field, prior to this projected contradiction. Either prime and both donor lifts suffice; this does not discard a real embedding by preference.

It follows π≠0. By the [ordinary zero-β clean support](../sdirk-nine-seven-edge-zero-beta-clean-support-and-head/README.md), the only possible further dirty row in this placement was the height-five row of shift zero. It is now excluded, and the original d_source=1/2 is the sole dirty coordinate. The paid moment R₂d=0 gives (R₂)_source=0 **after**, not before, the proof. R₁,source=0 also follows by the same true pure-defect test; no neighboring support assumptions or original-weight equating are used.

## Independent checks

* `python3 -Bu certify.py` (python-flint 0.9) reconstructs the full original coefficients of all 15 minors and their exact z-divisions, checks μ₂(k_z)=0, and produces both complete reduced eliminants, their Bézout identities, plus the independent nonzero fifth-sum Möbius determinants.
* `python3 -Bu direct.py` (stdlib) constructs **1,800 literal eight-row strict prefixes** from true R₃/R₄ scalar moments, evaluates F₃,F₄ by matrix products, and fits the feature with fourth monomial normalized to one. Unlike the fifth-singleton control, the only R₂ determination here uses its actual annihilator h(h−σ): no unfiltered R₂ source mass or fifth-tail F₃ is fitted. Three regular trial β′ scalars applied to the unfactored signed moment equations recover the rank columns, with the zero trial independently testing d′=0 where legal. This independently reconstructs the original four matrix minors / symmetric sums at 6 x-values for each of 75 z-values per orientation; the padded 8×8 Sylvester projections, two unused z checks, and a final 144×144 literal determinant reproduce the table. Regular control grids do not add hypotheses to the preceding original polynomial proof.
* `python3 -Bu kernel.py` regenerates and compares the [module-first finite proof source](../../lean/RKCert/ReviewedNative/SDIRK9FourthZeroFifth.lean), which checks 36 eight-evaluation Bézout chunks; `python3 -Bu stock.py LEAN EMPTY_DIR` compiles it and a fresh public axiom consumer. These are arithmetic receipts, not an end-to-end native derivation from ordinary order.
