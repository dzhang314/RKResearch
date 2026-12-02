# Shortest-depth ordinary rank-two sector: the first slack cannot be at level one

Work over a characteristic-zero field with an actual order-nine strict SDIRK tableau of width ≤13, **exact active depth seven**, and **ordinary** cubic pure rank `dim K₃=2` in the [bilateral rank theorem](../sdirk-nine-width-thirteen-bilateral-pure-ranks/README.md). Let k, k′ be the unique interior singleton heights in the original and reflected [height profiles](../sdirk-nine-width-thirteen-seven-edge-profile/README.md). By the [slack-block theorem](../sdirk-nine-seven-edge-slack-and-support/README.md) put ℓ=7−k′≤k. The off-longest levels are exactly ℓ,…,k−1.

**Then k≥3 and k′≤5.** In particular the sector in which the reverse interior singleton is last (k′=6) is impossible at ordinary pure rank two, including every embedding of the degree-eight diagonal and both possible distinct second-height partners. No sign or individual-weight hypothesis. This packet does not transfer the square to all signed flags, exclude the other thirteen-stage families, or change the unrestricted real interval 13–14.

## Low-height identities, including the boundaries k=1,2

Use unit diagonal model A₀=A/g and N=A₀−I, h=N1, H=diag(h), y=1+h=c/g. For individual products and powers use coordinatewise convention; put d=A₀y−y²/2. The two genuine rank-two identities from the bilateral packet read
```
H d=β Nd,          2N h²=N²h+H Nh .
```
The first true nonzero first-height shift u fixes β=1+2u−u²; every height-one row has only the unique source as strict predecessor and a nonzero tap equal to its shift. Two such shifts u,v must be distinct by physical stage separation and then u+v=2. If height one is a singleton of shift u, each height-two child has some nonzero tap s from that row. The second identity gives 2su²=hᵢsu, hence every height-two shift is 2u. That contradicts the distinct-clock double if k=1.

If height one is doubled, at height two set Y=(Nh)ᵢ=a u+b v, Z=(Nh²)ᵢ=a u²+b v², where the two first-height coefficients a,b are not both zero. The second identity gives 2Z=hᵢY. Since uv(u−v)≠0, Y cannot vanish (otherwise Z vanishes and a=b=0). For the case k=2, height two is a singleton of shift x. The [saturated first-height commutator argument](../sdirk-eight-saturated-first-two-heights/README.md) uses only the flags available here; details: E₂=span(1,h,h²,N²1) restricts injectively to the source, two first donors and that height-two row (three distinct first clocks and then the nonzero Y). Its image under the invertible block-triangular R=CA−AC−A² restricts injectively as well, since the rows through a complete height set are closed under strict predecessors. Thus no vector of K₄=R E₂ can vanish through height two unless it vanishes globally. But the rescaled pure vector [A₀,R₀]h=(2N H N−N²H−HN²)h has three strict hops and vanishes through that height (R₀=diag(y)A₀−A₀diag(y)−A₀²). At each height-three child with nonzero strict tap v₀ from the unique height-two row it reads v₀((2x−hᵢ)Y−Z). Hence hᵢ=3x/2, dividing by v₀Y, not x. Height three is a distinct-clock pair, contradiction. Thus k≥3 independently of ℓ.

## Exact first-slack prefix and a genuine square

Now assume k′=6, so ℓ=1 and k≥3. Through the first three positive heights the on-longest vertices are unique (including the singleton if k=3). Denote their respective shifts q,2q,3q: the seven-hop one-mark gives q=(1−2g)/(7g). The other height-one vertex has shift u=2−q, and the other height-two vertex has shift z≠2q. There is **no** edge from the off-longest first vertex to the on-longest second vertex, since it would give the former a seven-hop path. The on-longest second therefore has nonzero tap s from the on-longest first and its only other possible strict input is the source. This reasons on true heights, not consecutive chronological numbering.

Write T=1/g=7q+2, B=1+q(2−q)=β, p(x)=(1+2x−x²)/2. The five initial quadratic defects at shifts (0,q,u,2q,z) start (1/2,B/2,B/2,δ,d_z). At the on-longest second row, Y=s q, and the true first identity gives
```
E s=q(3q−2),       E=2q−B(1−q/2),
δ=p(2q)+s q.
```
In the genuine diagonal field the polynomial of q is
```
D=[9088,33280,−890624,87808,10756480,−23126432,18823840,−6588344,823543]
```
in ascending order: 7D=T⁸L(1/T), L=9!λ₈ from the profile. D is irreducible over ℚ: its complete degree-preserving patterns at 11 and 17 are (2,6) and (1,7), with no common proper factor-degree subset. The original gcds with D of T,q,2−q,q−1,B,E,3q−2 are all constant (explicitly checked directly or via s q in the field). In particular no pole branch is dropped. The necessary shifted physical formula on *either* second row at shift x and with Y as above is
```
((4+B)x−4B)Y=2x(x−q)(x−u),     d_x=p(x)+Y .
```
Indeed u+q=2 and 2Z=xY give (a+b)qu=(2−x/2)Y. Then (Nd)ᵢ=x/2+(qu/2)(a+b) and H d=β Nd gives the formula without dividing by its Y coefficient.

Aggregation of genuine ordinary rooted products is essential here. The physical vector d⊙d has zero formal profile at grade four. Even though a root-merged product need not be a single clock/primitive word, its order-nine paid pairing with E′₄ vanishes. The latter's annihilator has dimension four and equals K₄, so d⊙d∈K₄. The four vectors d,Hd,H²d,N²d also belong to K₄ and are independent: on the source and the two first donors the first three restrict as a Vandermonde with individual nonzero defects 1/2,B/2,B/2; the fourth vanishes there and equals Y/2≠0 at height two. Now d⊙d−p(H)d vanishes on those first three pivots, hence is a fixed scalar multiple of N²d. At any height-two row this is d_x Y, since d_x=p(x)+Y; dividing by its **proved nonzero** Y yields the same d_x for both rows. Thus d_z=δ.

Substituting Y=δ−p(z) in the undivided shifted law, put a=q³−4q²−q+2=−2E. The resulting exact polynomial identity is
```
2a·[((4+B)z−4B)(δ−p(z))−2z(z−q)(z−u)] = B(z−2q) F(q,z),
F=a z²+(2q⁴−14q³+22q²+10q−12)z−8q⁴+40q³−48q²−8q+16 .
```
Here (z−2q) is removed **only** because the actual second-height pair has distinct physical clocks. B and the original leading coefficient a are units in ℚ[q]/D. Both other partner roots, with multiplicity if any, are retained by the full monic quadratic quotient.

## Original six-site moments and weighted elimination

Use the physical row r=bᵀN⁴. Its nonzero entries must have outgoing-to-live height at least four. Thus all original heights greater than three contribute zero, and an off-longest third (if present) also contributes zero. Its full possible support comprises the physical source, the two first vertices, the two second vertices and the unique on-longest third. Call the six actual entries w₀,…,w₅; none is assumed nonzero. Their shifts are exactly (0,q,2−q,2q,z,3q), and on the first five the original defect reads dᵢ=(1/2,B/2,B/2,δ,δ). Let v=w₅d₅ be a separate unknown. For m≤4 the genuine scalar value
```
μ_m = (1/T) ∫₀ᵀ (J−I)⁴ (y−1)^m dy
    = Σ_{i=0}^m Σ_{l=0}^4 (−1)^(m−i+4−l) binom(m,i)binom(4,l) i! T^(i+l)/(i+l+1)!
```
is paid, where J integrates from zero in the normalized physical variable y=x/g. These are formal primitives over characteristic zero, so the sign or size of T is irrelevant. The five equations Σwᵢhᵢᵐ=μ_m, and the three equations Σᵢ₍₀…₄₎wᵢdᵢ hᵢᵐ+v(3q)ᵐ=0 for m=0,1,2, cost grade at most 4+4=8. In addition the **genuine** ordinary square has zero-profile output against this row. Without division by w₅ this gives
```
v² + w₅ Σᵢ₍₀…₄₎ wᵢ dᵢ² = 0 .
```
Neither an individual weight nor a terminal pure amplitude is inverted.

Work in the full original 16-dimensional rational algebra (ℚ[q]/D)[z]/(monic F). The first seven equations (all five scalar and first two pure) have an explicitly invertible matrix. The last linear equation vanishes on their unique solved readings and is not counted as a veto. On these readings the last displayed square residual is a **unit**: the original program constructs its multiplicative inverse and checks product 1. It uses exact arithmetic under both quotient relations. Therefore no geometric point at either root and *any* characteristic-zero embedding of q can meet the undivided square. This is not inferred from one numerically selected embedding.

## Replays and scope

* `python3 -Bu certify.py` with python-flint 0.9 computes original denominator gcds, the two full q factor patterns, the original cubic division, exact matrix inverses and final square unit in the full quotient. No large interpolation or reconstruction is needed (<1 s).
* `python3 -Bu direct.py` (stdlib) builds original five-row strict matrices in both chosen residue places. It solves the actual on-second tap from two basis readings; at an arbitrary partner x it reconstructs both individual donor taps via the invertible q,2−q Vandermonde and the fixed δ−p(x). The degree-at-most-three physical calibration is checked to retain degree three, with all three distinct roots found including the excluded collision. At p=1009,q=277 the two other roots are 497,973; at 1021,q=499 they are 420,630. Both with all original unit guards. Separate literal formal primitive integration and seven-by-seven Cramer determinants reject both roots in each place. For this control any abstract original q gives the *same* field ℚ[q]/D, with an integral evaluation at the chosen root; its place extends to each z-field and z is integral there because the leading quadratic coefficient is a unit. Thus every such z reduces to one of the two roots. The weighted readings are integral at the extended place by the original matrix with determinant a unit there, even if raw tableau entries are not. This check is independent of the main exact quotient proof.
* The [stock arithmetic](../../lean/RKCert/ReviewedNative/SDIRK9OrdinaryFirstSlackSquare.lean) checks the finite solved systems, their left inverses, weighted squares and all marked roots. `python3 -Bu kernel.py` verifies the generated source; `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` tests a separate public importer. These receipts do not formalize the full tableau-to-quotient argument.

This veto uses a rooted square *on the ordinary side*. Arbitrary signed reverse products and all remaining depth profiles are not included.
