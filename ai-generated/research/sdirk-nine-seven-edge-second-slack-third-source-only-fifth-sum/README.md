# Third singleton: only the source is dirty, with a collision-safe fifth-pair sum

Assume ordinary order nine, strict SDIRK, width ≤13, exact active depth seven, ordinary cubic pure rank two, β=0, ℓ=2 and k=3, over a characteristic-zero field. The only dirty ordinary quadratic-defect coordinate is the original source: d=e_source/2. Both physical fifth shifts have the explicit sum Y(z)/D(z) below; their two individually nonzero R₂-weighted null-feature readings have opposite signs in the formal sense of being additive inverses. This does not assert a sign for individual RK weights. Both fourth clocks are **genuinely free and neither equals 4q**. The seven-feature cardinal rank is full even when a fourth clock coincides with one of the five earlier non-source clocks. The source-only geometry, other slack starts/ranks/depths and the unchanged 13–14 question are not excluded. No all-live weight or nonzero signed β′ premise.

Use Rⱼ=bᵀNʲ, Fⱼ=Nʲ1, H=diag(h), h=N1, N=A/g−Id, T=1/g=7q+2; μⱼ and Lⱼ are the formal shifted primitive functionals. The genuine head is source, first donors u,v=1±√2, second t=2q,z, third c=3q, then the free fourth pair r,s. These last two are distinct; earlier-only shifts u,v,t,z,c are distinct, with F₃,c=U(c)/sc≠0, U=(X²−2X−1)(X−t)(X−z), sc=μ₄(U)/λ, λ=μ₇(1). By the [three-carrier and dirty-fourth theorem](../sdirk-nine-seven-edge-second-slack-third-dirty-fourth-excluded/README.md), both R₃,r and R₃,s and both fifth R₂ readings are individually nonzero; only the source and possibly one fifth of shift zero have d=1/2. The latter possibility is not discarded in forming the kernel.

## The nominal mean is not an occupied clock

Write a₀=4q. It is the true one-mark weighted fourth mean, not one of r,s. Set
```
n₀=μ₃((X−c)L₃),  n₁=μ₃(X(X−c)L₃),
v₀=−μ₃(U)+sc μ₃(L₃),  v₁=−μ₃(XU)+sc μ₃(XL₃).
```
Solve the two **original** linear equations n₀j+λC=v₀, n₁j+a₀λC=v₁. Their determinant λ(a₀n₀−n₁) is a nonzero unit in the irreducible diagonal field ℚ(q). Define
```
J(X)=−sc+j(X−c),     k=U+J L₃+C L₄,
K=U(H)1+J(H)F₃+C F₄−2U(0)d .
```
μ₃(L₄)=λ and μ₃(XL₄)=a₀λ, both verified originally. Hence μ₃(k)=μ₃(Xk)=0. The second is a genuine grade-eight observation, not an extrapolation past order nine. The source-corrected K vanishes at the source, the first four non-source rows and c. In the R₃ and R₃H tests only r,s remain. Their clocks are distinct and their **individual** R₃ readings are nonzero, so K_r=K_s=0 also. No division by r−a₀ or s−a₀ or by a guessed mass has supplied these vanishings.

In fact the seven features (1,h,h²,h³,F₃,hF₃,F₄) have full evaluation rank on non-source u,v,t,z,c,r,s. A null combination would give a degree-three polynomial vanishing at the distinct first four, hence that polynomial is zero. The remaining affine F₃ coefficient at c must vanish because F₃,c≠0 and F₄,c=0, so it has form v(X−c). The R₃ and R₃H sums then force the two remaining coefficients to vanish by the same determinant λ(a₀n₀−n₁). The source gives no contribution to these combinations because F₃,F₄ there are zero. Thus the null coefficient with h⁴ normalized to one is unique; **there is no hidden seven-clock distinctness assumption**. This is an ordinary stage-feature rank, not a nonsingularity statement for the unrelated signed clock equations.

## Complete exclusion of an extra dirty fifth

The coefficients in k are affine in z: U,sc and both right hand sides are affine and the coefficient matrix lies in ℚ(q). The exact original calculation gives
```
μ₂(k)=0,        D(z)=μ₂(Xk),       Y(z)=μ₂(X²k),
```
with D,Y affine and their two coefficient rows nonsingular in ℚ(q). These are precisely the scalar slopes known for the different fourth-singleton geometry, but K's individual vanishing at the two **present** fourth rows was separately proved above.

Suppose a fifth is dirty. It has h=0 and d=1/2, and the source and this row f are the only dirty stages. R₂d=0 and the proven nonzero (R₂)_f imply (R₂)_source=−(R₂)_f≠0. For every true ordinary column v through grade four the rooted-product test R₂(d⊙v)=0 is paid (2+2+4≤8); hence v_f=v_source. In particular K_f=K_source=0. Thus the R₂ readings on K, HK and H²K could come only from the one **other** fifth shift e; for the first observation μ₂(k)=0, so the weighted K product there also vanishes. This forces D(z)=Y(z)=0, impossible by the original nonzero affine determinant. No status of e's original output weight is needed.

Only the source is dirty. In particular R₂,source=0, and every signed word row through grade six annihilates that individual source, by pairing with the genuine pure d. For the two free, distinct fifth shifts e,f, the actual feature (H−e)(H−f)K vanishes on the support of R₂, giving
```
0=Y(z)−(e+f)D(z)+ef μ₂(k)=Y(z)−(e+f)D(z).
```
Thus D(z) cannot be zero and e+f=Y/D. Finally (R₂)_e K_e+(R₂)_f K_f=0 and e(R₂)_e K_e+f(R₂)_f K_f=D; hence their actual products are D/(e−f), D/(f−e), nonzero even if one of the fifth clocks is **clean** at shift zero. That possibility is not excluded here. The original source-only statement over the whole ordinary rank-two ℓ=2 sector follows on combining the separately excluded regular β, other k=4,5,6 and signed-rank-three cases; no statement about ordinary rank three or other slack starts follows.

## Reproducibility

`python3 -Bu certify.py` uses exact ℚ[q]/D₈ arithmetic for the two-marker determinant and the complete affine identities; for each affine-in-z zero claim, evaluation at two original integers suffices and a third is checked. At 191:q138 and 233:q35 the two-marker determinants are 135 and 66. D,Y are respectively [149,74],[181,71] and [226,209],[143,165] with nonzero cross determinants 50 and 180. `python3 -Bu direct.py` (stdlib) independently reconstructs strict eight-row prefixes using ordinary R₄/R₅ moment cardinals, the two weighted fourth transports and actual N³,N⁴. At each place it checks full seven-feature rank, the null profile and all three exact model readouts on four fitted controls, including free fourths colliding with c, z and a first donor. The three collision grids have a rank-eight (not nine) ancillary split-mass system; these fixtures neither presume uniqueness of that system nor represent complete tableaux. `python3 -Bu kernel.py` checks the [portable unit/determinant arithmetic](../../lean/RKCert/ReviewedNative/SDIRK9ThirdSourceOnlySum.lean); `python3 -Bu stock.py LEAN EMPTY_DIR` compiles and imports the finite receipts.
