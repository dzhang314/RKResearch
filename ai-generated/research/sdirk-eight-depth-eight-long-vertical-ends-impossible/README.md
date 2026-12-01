# Neither exceptional long-end shift is possible in the depth-eight double-first geometries

For a characteristic-zero lower triangular RK tableau of ordinary order ≥8, common nonzero diagonal γ and at most ten stages, suppose the active strict graph has depth eight and true forward height 1, 6 or 7 is doubled. **The first normalized clock shift v on the opposite long singleton cover cannot be 1 or 2.** Orient the true double-first end as the short side: it is ordinary for forward double 1 and signed-reverse for forward double 6 or 7. The long labels are the complements of its heights, with labels 0 through 6 singleton. The [true graph transfer, including the off-longest-path possibility at original height 6](../sdirk-eight-depth-eight-double-first-nonzero-second/README.md#which-original-graph-placements-this-covers), is part of this premise. No nonzero individual output-weight hypothesis, same weights across stages, nonzero weighted defect, or generic diagonal restriction is imposed. Other long ratios remain possible in these three layouts; this is not an exclusion of the full depth-eight or depth-nine graph, or a change to the real 10–11 interval.

Write M for the long strict tap operator, Y for the long clock, z_l for its true starting column, N=Mᵀ for the short strict operator in the shared physical coordinates, C=I−Y and z_s for the short starting column. In a signed direction the starting column is the **original b**. Use ⟨f,r⟩=8! times the actual pairing of a long column and short column transposed to a row. Paid scalar profiles can be paired when their total grade is at most seven. In the integral model these are the long polynomial in y and the short polynomial in 1−y. Separate scalar coefficients multiply evaluated readings; they do not concatenate higher-grade trees.

The long [accelerator H](../sdirk-eight-depth-eight-two-ended-accelerated-quadratics/README.md) has grade two and starts at label 3. The [long norm theorem](../sdirk-eight-depth-eight-double-first-live-long-norm/README.md) gives L=⟨MH,N⁴z_s⟩≠0 and the actual H entry at the long singleton 3 is nonzero. On v=1 its profile is 2γy and (y−2γ)2γy=2(J−γI)(2γy), where J integrates from zero. On v=2 the profile is 8γ² and (y−γ)8γ²=(J−γI)(8γ²). The difference of the corresponding two true grade-three vectors is zero-profile and vanishes on the first two coordinates. Those coordinates detect the whole grade-three pure space by the [ordinary](../sdirk-eight-saturated-first-two-heights/README.md) or [unnormalized signed](../sdirk-eight-saturated-signed-reverse-heights/README.md) two-coordinate pivot. The pivot applies on the long initial fixed sites, since their consecutive edges on a genuine eight-hop path and the starting endpoint are live. Therefore at long label 3 the clock actually equals 2γ (v=1) or γ (v=2), not merely after a specialization.

Let P(y)=(y−γ)(y−γ(1+v))(y−γ(1+2v)). The three roots are the actual first three long clocks, and the fourth is now one of them. Thus both grade-three columns P(Y)z_l and MH start at long label ≥4. No assertion of nonzero, scalar proportionality, or distinctness of the corresponding long-clock defects is needed.

On the short side x is the normalized shift on its true singleton height 2. Following the [calibrated short column](../sdirk-eight-depth-eight-long-ordinary-finite-diagonals/README.md#a-grade-three-double-side-input-delayed-to-height-four), put
```
U=(C−γ(1+x)I)N² z_s,    T=N³ z_s,
S=⟨M²H,U⟩,               W=L U−S T.
```
U,T start at short height ≥3. The row (M²H)ᵀ is zero above short 3; its pairing with T is L≠0, so it is nonzero there. The single-coordinate calibration gives W=0 through short 3, hence W starts at short 4, possibly later or identically zero. N⁴z_s also starts at short 4. The corresponding short rows can see long labels only ≤4, and long label 4 is a singleton. This pays two distinct original identities:
```
E₁=⟨P(Y)z_l,NW⟩=0,
E₂=L⟨P(Y)z_l,W⟩−⟨P(Y)z_l,N⁴z_s⟩⟨MH,W⟩=0.
```
The first is a support gap. The second is the two-by-two common-coordinate determinant for the two delayed long columns and the two short rows. Even the readings containing N⁴ have total grade only 3+4=7. No individual factor of this covariance is cancelled.

For the last equation let b denote the **clock** at long label 4 and d=1−γ(1+x) the clock at long label 6. Use the long five-slot covariance b|d on the actual input H. In the long orientation its early mark is in slot 1 and its later mark in slot 2 (zero-based). The partial sides, whether marked or strict, can meet only at long singleton 5. Thus f₀+f₁ b=0 for its two original coefficients with d inserted. Write (n,h)=(−f₀,f₁), retaining the possibility (0,0). Then
```
E₃=⟨P(Y)(hY−nI)z_l,W⟩=0.
```
Indeed P already kills labels 0–3, hb=n kills 4, and W ignores higher labels. The source costs are four plus three. The argument does not invert the raw map slope, a long weight, x, an intermediate leading coefficient or a nodal clock difference.

## Original Euclid

Primitive normalization of E₁,E₂,E₃ removes only rational numerical scalars. Their degrees in x are 1,1,2. Since the actual x is finite, the two padded x-resultants Res(E₁,E₂) and Res(E₁,E₃) vanish. This implication stays true if both linear coefficients vanish, an equation specializes to zero, or the quadratic's specialized degree drops: the Sylvester rows kill the monomial vector of (x,1). The complete original γ gcds are given up to nonzero rational constants:
| v | (γ,x) degrees | γ-resultant degrees | full gcd | quintic ℓ in ascending γ coefficients |
|---:|:---|:---|:---|:---|
| 1 | (12,1),(17,1),(21,2) | 27,41 | γ⁶ℓ | −1,35,−420,2100,−4200,2520 |
| 2 | (12,1),(18,1),(23,2) | 28,43 | γ⁹ℓ | −1,30,−300,1200,−1800,720 |

The actual L at v=1 or 2 is respectively a nonzero numerical multiple of γℓ or γ²ℓ. The code checks these polynomial identities over the integers. Both the strict diagonal and L are already nonzero, so neither gcd can vanish. No actual physical γ or tableau is specialized modulo a prime.

## Replays

From the packet directory with python-flint 0.9.0, `python3 -Bu certify.py` constructs the three original equations, the two full resultants, the exact gcds and both norm identifications. `python3 -Bu direct.py` starts from literal rooted-factorial words; it computes all γ coefficients on three complete integer x sections (sufficient by the linear/linear/quadratic x-degree bounds), verifies the source coefficient arrays and independently expands the two-by-two and three-by-three determinants. `python3 -Bu kernel.py` compares the lossless modular Bézout units for the two strict cofactor pairs at 1009 and 1013 against the [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightLongVertical.lean). All cofactor degrees are preserved at both controls. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds that module and a separate import consumer. The axiom-free stock result certifies the modular polynomial arithmetic; the physical argument and the characteristic-zero Euclidean computation are not claimed as a native HasOrder theorem.
