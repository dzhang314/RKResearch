# Dormant 8 sharing active 9: the oriented widths cannot be equal

**Scope.** Continue the ordered-field, all-live, half-clock two-carrier, seventeen-stage ordinary ERK11 equality chart with both new seventh boundaries, ten nonzero-first-pool active labels, twelve active noncarriers, and both full plateau pairs. The lone dormant physical 8 shares its clock with the active singleton at physical 9. Here (a) is the left oriented width, (b=1-d) the right oriented width. The exact slice **(a=b)** is excluded. This is a width assignment, not a symmetry hypothesis on the tableau. Different widths, other dormant positions, and the unrestricted stage interval are not excluded by this note.

Use the [rational dormant weight](../erk11-dormant8-weight-port/ERK11-NONZERO-TEN-TWELVE-DORMANT8-WEIGHT-PORT.md) and the [two literal same-clock temporal rows](../erk11-dormant8-full-moment-rank/ERK11-NONZERO-TEN-TWELVE-DORMANT8-FULL-MOMENT-RANK.md#1-two-directionally-distinct-actual-same-clock-temporal-rows), together with their three corrected ordinary moments. All of their coefficients are now rational in (x=a=b), since (s=C_2/H), (z=z_N/z_D), (eta=-[L_7,r_s]/[L_7,r_d]), and (D_8=[L_8,R_8]=1/b_8). No derivative cross-determinant, individual fixed moment matrix or (Q) endpoint is assumed live to form these rows.

## Rank-safe projective ingress

For each of the two actual same-clock temporal rows, take the signed four-row cofactor vector on the five monomials of the true second pool. Row denominators are cleared only through their live width factors. The resulting two polynomial vectors have coordinate gcds of degrees 236 and 218 respectively. Their **simultaneous** gcd is a unit after saturation by only the following actual nonzero rational width numerators, and the true reduced denominators of (s,z):
[
 x, 2x-1, s, z-s, z-x, z-(1-x), 1-s, s-x, s-(1-x), I_1-sI_0, D_8, A_L, A_R, ell_0,ell_1,r_0,r_1 .
]
Here (A_R=[L_7,r_d]) is the live weight port. The other port (A_L=[ell_a,R_{11}^circ]) is live from the actual (F_9ell_0 h_L(s)+sA_Lp_9/mathscr P(a)=0): its first term is nonzero, as all three factors are live at an active singleton distinct from the calibrated roots. This retains the first cofactor's individual degree-39 loss after saturation. At a true width, at least one of the two actual temporal cofactors survives, so one can always normalize the real (Q) to the corresponding primitive polynomial vector.

For whichever survives, use the [raw first-pool line](../erk11-dormant8-neighbor-slope-atlas/ERK11-NONZERO-TEN-TWELVE-DORMANT8-NEIGHBOR-SLOPE-ATLAS.md#4-the-surviving-right-loss-is-finite-in-the-true-dormant-coefficient) of the actual sparse profile in each own coordinate. The formula for this line needs only the live inherited widths and two initial slope pairs; it does not divide by the product-coefficient (B), by an individual moment pivot, or by an endpoint read of (Q). More precisely the raw line equals the true oriented line times (k^2 B/w), so if (B=0) it may be zero, and its physical projectivity still must vanish. Thus any actual width satisfies
[
 P_{L,0}^{
m raw}P_{R,1}^{
m raw}
       +P_{L,1}^{
m raw}(P_{R,0}^{
m raw}+P_{R,1}^{
m raw})=0 .
]
After each cofactor's primitive normalization, the replay constructs this rational numerator, saturates only by the named live width factors and normalizes it to monic. The two answers are **exactly the same polynomial**, irreducible of degree 182 over (mathbb Q). Equality is exact, not inferred by comparing numerical samples or degrees. Therefore all true equal widths, including any alternative temporal rank loss, or an actual (Q) endpoint or affine loss, lie in this one irreducible field.

## Whole coefficient-field exit by the actual ordinary pair laws

The field has a full-degree simple place at ((p,x)=(29,26)) with derivative 22. All the above width flags are units there. The actual rational dormant data ((s,z,
ho,eta,D_8)) reduce to ((11,7,2,25,4)). The first actual temporal cofactor is live and gives (Q=(27,20,23,8,3)) in increasing coefficients. Its two endpoints and both calibrated inverse product pivots are units; the two oriented first-pool lines are ((19,23),(7,1)), so the primitive first compatibility **does pass** here.

Use the two [same-topology ordinary plateau marks](../erk11-dormant8-right-initial-exit/ERK11-NONZERO-TEN-TWELVE-DORMANT8-RIGHT-INITIAL-EXIT.md#3-the-whole-sextic-fibre-violates-the-ordinary-pair-law). Their derivation uses the true two-pair shape and the actual mixed singleton at physical 10, but not which opposing right derivative row measured the profile. In particular they use the true ordinary residual (
ho=b_8omega(s)) at dormant physical 8; the active copy at physical 9 is zero in the lifted (Q) mask. The reconstruction uses the two calibrated cubic hulls, the common first/third pool identity, and the true active (z)-scale ((I_1-sI_0)Q(z)/(abkappa X_L(z)X_R(z))). All shape and scale denominators are verified units at the place. The measured differences in the left and right paid ordinary two-row laws are, respectively, **7 and 25 modulo 29**. Either contradicts the actual law.

Every root of the exact irreducible degree-182 field can be embedded at this full simple place, and the quantities used there are measured rational functions of that root. Thus the residue contradiction excludes the entire actual width slice, not only a finite-field point and not a general two-width curve.

The deterministic standalone exact replay is `python3 -B replay_erk11_dormant8_equal_width.py` with python-flint 0.9.0. It uses no cached bivariate norm or scratch imports and runs in about 0.4 seconds on the recorded replay. The adjacent core Lean checks the two residues on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1; the already checked portable [raw-line scaling](../erk11-dormant8-neighbor-slope-atlas/ERK11-NONZERO-TEN-TWELVE-DORMANT8-NEIGHBOR-SLOPE-ATLAS.md#4-the-surviving-right-loss-is-finite-in-the-true-dormant-coefficient) supplies its division-free scalar identity. The mathematical topology and algebraic place transfer are not asserted as a full Lean stage theorem.
