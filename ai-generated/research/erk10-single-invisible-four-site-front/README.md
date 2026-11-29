# Four distinct active reverse entrance sites are impossible

Suppose a fourteen-stage strict explicit order-ten tableau over a characteristic-zero field has a sole zero output weight carrying every original quadratic defect. In its actual reduced reverse with a multiclock quadratic seed, **the first four rows after the reverse origin cannot all be active at four distinct numerical clocks**. In physical forward numbering these are 13,12,11,10. A second, genuinely active copy of the reverse origin's numerical clock is **not** discarded. The proof needs neither a rational profile for the seed nor a pole model or an ordering of clock values.

Consequences include the exclusion of **all eleven-active-clock candidates** and a unique location, physical 10, for the last nonterminal dormant in the [nine active-singleton fork](../erk10-single-invisible-nine-patterns/README.md). This is a necessary conditional stage restriction, not an unconditional fifteen-stage lower bound.

## 1. The true linear bank

Let `M=Aᵛ` be the actual live weighted transpose in reversed chronology, `y=1−c` its true clock, and `u=M y−y²/2` its actual quadratic defect. The physical reverse origin 14 has `y=u=0` and physical 13 has `y≠0,u≠0`. The [single-ghost dual ledger](../ERK10-SINGLE-INVISIBLE-GHOST.md) gives `W₁=Ku, W₂=u P₁(y), W₃=u P₂(y)` here: `r∈W₂` is active at ≥3 clocks and `W₃` is not clock-invariant, so multiclock `u` in fact spans ≥4 clock labels. That ledger gives the genuine full-vector identities
\[
 M(y^{j+1})=y^{j+2}/(j+2)+u P_j(y)\quad (j=0,1,2),
 \qquad Mu\in u\mathcal P_1,\quad M(yu)\in u\mathcal P_2 .        \tag{1}
\]
The three polynomials in the first formula can of course differ. The old row `bu` annihilates all old clock polynomials through seven. Only the indicated integration-by-parts inputs and actual linear reverse flag are used; full rooted reverse order is **not** a premise.

Assume for contradiction the first four nonorigin rows are u-active at distinct clocks `x₁,…,x₄`. Write `ρᵢ=xᵢ/uᵢ`, defined even when `xᵢ=0`. On this actual prefix divide output rows and input columns by their amplitudes in the common way, `Nᵢⱼ=Mᵢⱼ uⱼ/uᵢ`. The deleted true origin has zero inputs throughout. Thus `N1,Nx` are evaluations of polynomials through degrees 1,2, and
\[
              N(x^j\rho)=x^{j+1}\rho/(j+2)+P_j(x)\quad(j=0,1,2).
\]
The transferred matrix remains strict.

For `m=2,3,4` let `D_m(X)=∏_{i≤m}(X−xᵢ)` and let `δ_m f=Σ_{i≤m} f_i/D'_m(xᵢ)` be the highest divided difference. It kills polynomial evaluations through degree `m−2`. For `m=3,4` the functional `δ_m N` is supported only on the first `m−1` sites and kills their clock powers of degrees through `m−3`, by the two pure-input formulas above. It is therefore `v_mδ_{m−1}` for a scalar `v_m`, **possibly zero**. Set `M_j^{(m)}=δ_m(x^jρ)`. The true power columns give
\[
 ((j+2)v_m-1)M_{j+1}^{(m)}=(j+2)v_m x_m M_j^{(m)}
             \quad(0\le j\le m-2).                              \tag{2}
\]
Indeed `M_j^{(m−1)}=M_{j+1}^{(m)}−x_m M_j^{(m)}` by elementary interpolation and `v_m M_j^{(m−1)}=M_{j+1}^{(m)}/(j+2)`. These are direct sums on genuine numerical stages, not residues at assumed distinct algebraic poles.

## 2. Every four-site alternative locks the first three readings

Put `M_j=M_j^(4), t=x₄, z=x₃, w=v₃`. If `v₄=0`, (2) gives `M₁=M₂=M₃=0`. By the three tests at four distinct sites the four values `xᵢρᵢ` are constant. That constant is nonzero since `x₁≠0`; thus all four clocks are nonzero and `uᵢ=λ xᵢ²` there for some `λ≠0`.

Otherwise put `S=1/v₄`. For `0≤j≤2`,
\[
 (j+2-S)M_{j+1}=(j+2)tM_j,\qquad
 B_j:=M_{j+1}-tM_j=S M_{j+1}/(j+2).
\]
The `B_j` are the three-site moments. Inserting these in (2) at `m=3` and eliminating the consecutive moment with the four-site equality gives
\[
           [((j+2)w-1)t-(j+3-S)w z]M_{j+2}=0\qquad(j=0,1).       \tag{3}
\]

If `t≠0`, then `M₃≠0`: otherwise the first recurrence backwards makes all four moments zero, forcing every `ρᵢ=0`, false at 1. Also `w≠0`, since otherwise (2) at three sites gives `B₂=0` contrary to `B₂=SM₃/4`. The bracket in (3) vanishes at `j=1` but has nonzero slope `w(t−z)`, hence is nonzero at `j=0`. So `M₂=0` and by the backwards recurrence `M₁=M₀=0`. Now the four values `ρᵢ` are a common nonzero constant. Thus all four clocks are nonzero and `uᵢ=λxᵢ`.

If `t=0`, the first three clocks are distinct and nonzero. At least one of `M₁,M₂,M₃` is nonzero: these are three consecutive moments supported on those three sites with nonzero weighted `xᵢρᵢ`. The four-site relation forces exactly one to be nonzero, at index `k` with `S=k+1`. The three-site moments are simply `B_j=M_{j+1}`. For `k=2`, the two lower recurrences would give `(2w−1)B₁=0` and `3wz B₁=0`, impossible. For `k=1`, `B₁=B₂=0`, hence `xᵢρᵢ` is a common nonzero constant on the first three sites; for `k=3`, `B₀=B₁=0`, hence `ρᵢ` is a common nonzero constant there. In these last cases no power profile at the active zero fourth site has been assumed.

In every case the first three clocks are nonzero and their three readings satisfy `uᵢ=λxᵢ^j`, either `j=1` or `j=2`, with `λ≠0`.

## 3. The three-site lock propagates through **all** later rows

This step uses the **original matrix M**, not the normalized prefix matrix. Let `v=u−λ y^j`. For `j=1,2`, (1) on the full true reduced reverse implies
\[
                    M(yv)=u P_2(y)-\lambda y^{j+2}/(j+2).
\]
The vector `yv` is zero on the true reverse origin and the first three nonorigin rows. By strictness, its advance is zero at these three rows. Their actual `uᵢ=λxᵢ^j≠0` calibrates `P₂(xᵢ)=xᵢ²/(j+2)`; as the three clocks are distinct this determines the whole quadratic-or-less error. Thus
\[
                          M(yv)=y(yv)/(j+2)
\]
on **every** live row. If `yv` had a first nonzero coordinate, its strictly causal left side there would vanish, whereas its clock is necessarily nonzero and so is the right side. Consequently `yv=0` identically, retaining arbitrary `v` at actual zero-clock peers. In particular `bu y=λ b y^{j+1}`. The left side vanishes by the genuinely paid old `bu` row; the right side is `λ/(j+2)≠0` by ordinary scalar quadrature. Contradiction.

The [portable Lean receipts](../../lean/RKCert/ReviewedNative/ERK10SingleGhostFourSiteFront.lean) check the fraction-free recurrence compatibility, affine slope and singular middle gate over commutative rings on stock Lean 4.34.1–4.37.0-rc1. The numerical divided differences, calibration, strict propagation and application to the RK tableaux are the mathematical proof in §§1–3, over characteristic-zero fields.

## 4. Eleven clocks close; nine singletons have a compulsory last dormant

On the twelve nonterminal live rows old 4 and 5 have the same numerical clock `p` but distinct readings of `r=L(C)u`, with `r₄≠0`. Thus at eleven active labels, either old 5 is the sole nonterminal dormant and all active labels are singletons, or all twelve are active and the only repeat is physical 4/5. In either case 13,12,11,10 are four distinct active sites, contradiction. No barycentric nonvanishing or special terminal coefficient is needed for this exit.

At nine active singletons the [nine-clock ledger](../erk10-single-invisible-nine-patterns/README.md) requires a nonzero `z` coefficient in `H=T r+βz` on the twelve nonterminal live rows and full local fibre rank in `span(1,r)`. Here `z=A(C−t)r` is the actual old grade-five pure column with `z₄=0,z₅≠0`. There are exactly three nonterminal dormant rows, including old 5, and at least one of the others is later than 5 (only the available old origin can be earlier).

Let `j>5` be the last such dormant. There cannot be a nonterminal dormant at numerical clock 1 beyond 5. Indeed each dormant indicator belongs numerically to old `E₅` since the entire annihilator `bu P₂` vanishes there. If `c_j=1`, the numerical vector `e_j/b_j−e₁₄/b₁₄` is genuinely pure at grade five: its model has zero origin and five zero moments against the powers through four, so vanishes by the nonsingular anchored moment matrix. Its `z` coefficient in `F₅=e₂+rP₂+Kz` must be nonzero (its terminal entry is nonzero, and `r₁₄=0`). Therefore `z=rB₂(c)` on live sites away from 1. Old 4/5 force `p=1`, since `z₄=0, r₄≠0,z₅≠0`. But at `p=1` the nonterminal fibre would now contain 4,5,`j`, violating its full local rank in just `span(1,r)`. Thus `1−c_j≠0`.

With at most two active successors of `j` their clocks are distinct. The true zero values `Mu=M(yu)=0` at dormant `j` separate and kill both normalized reads, since their individual `u` values are nonzero (with one successor one test suffices). Only the true reverse origin would remain as an input to that row, giving `u_j=−(1−c_j)²/2≠0`. Therefore at least three successors are active. Four or more would contradict §§1–3 by being active singletons. Exactly three occur, and the last nonterminal dormant is **physical 10**. This does not assert existence of that layout.
