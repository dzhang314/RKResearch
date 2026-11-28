# Dormant 8 sharing active 9: neither plateau can be the opposite endpoint

**Scope.** Work in the ordered-field, all-live, half-clock two-carrier, seventeen-stage ordinary ERK11 equality chart with both-new seventh boundaries, `q=10,n=12`, and both full plateau pairs. The sole dormant noncarrier is physical 8 and its clock is the active singleton at physical 9; physical 10 is the other singleton. In this actual chronology **(a
e1) and (d=1-b
e0)**. The proof retains both possible individual fixed-moment losses, both possible actual endpoint-shape losses, and does not require a nonzero fourth coefficient of (Q). It does not close ordinary widths away from these corners or change a stage bound. The reflected statement is valid for the dormant-10 orientation.

## A direct grade-seven equation at a repeated ordinary root

Keep the [measured dormant reciprocal diagonal](../erk11-dormant8-weight-port/ERK11-NONZERO-TEN-TWELVE-DORMANT8-WEIGHT-PORT.md) (D=[L_8,R_8]=1/b_8), the width-only dormant mass (
ho=b_8omega(s)), and the [actual scalar and two same-clock temporal rows](../erk11-dormant8-full-moment-rank/ERK11-NONZERO-TEN-TWELVE-DORMANT8-FULL-MOMENT-RANK.md#1-two-directionally-distinct-actual-same-clock-temporal-rows). Here
[
 omega=X(1-X)(X-a)(X-d),qquad
 Omega=-omega=X(X-1)(X-a)(X-d).
]
The true grade-four two-pool vector is
[
 T=Q(C)mathbf1-P(C)F-Q(	heta)s_{
m carrier}.
]
Its scalar model is (Q); it is zero at all active singleton rows and both carriers, has numerical read (Q(s)) on the dormant row 8, and is otherwise supported only at the physical endpoints and two full pairs.

Suppose either (a=1) and take (x=1), or (d=0) and take (x=0). In both cases ((X-x)^2midOmega). The degree-three polynomial (K=Omega/(X-x)) still vanishes at **every distinct** endpoint or plateau label, including the double root (x). Hence (K(C)T) has possible support only on **physical 8**, with read (K(s)Q(s)); its active same-clock copy is already zero in (T). Ordinary forward payment at grade at most seven gives
[
 int KQ=b_8 K(s)Q(s),qquad
 oxed{(x-s)int KQ-
ho Q(s)=0.}
]
The substitution uses ((s-x)K(s)=Omega(s)=-omega(s)). Neither a pair response, a plateau value of (P,Q), nor an ordinary rational-measure denominator has been inverted. This is a direct actual scalar moment, not a merely formal repeated-pole condition.

## Exact two-minor projection and both complete field places

The three corrected moment rows from the grade-four mask and the two actual same-clock rows give constraints on the same five monomial coordinates of (Q). Adjoin the new boxed corner row. Take the two (5	imes5) determinants using the first three rows (corrected moments), the boxed corner row, and either one of the two temporal rows. Each must vanish on an actual width. Both off-diagonals use forward grade five and reverse grade five; the actual left and right slope pairs and the dormant weight are the width-only ones already proved. No ordinary reverse order eleven is used.

Clear the row denominators without dividing by a coefficient that might vanish. The live-saturation list, in physical width notation, is
[
 a,b,a-d,H,J_0,I_1-sI_0,s-z,s,1-s,s-a,s-d,z-a,z-d,
 r_0,r_1,ell_0,ell_1,A_R,D,A_L .
]
Every entry except the last is already earned in the [mixed clocks, slopes and weight-port lemmas](../erk11-dormant8-weight-port/ERK11-NONZERO-TEN-TWELVE-DORMANT8-WEIGHT-PORT.md). For (A_L=[ell_a,R_{11}^circ]), the true ([L_9,R_{11}^circ]=0) equation is (F_9ell_0 h_L(s)+s A_L p_9/mathscr P(a)=0). The first product is live since 9 is a true active singleton, its calibrated hull value is nonzero, and (ell_0) is live. Thus (A_L
e0) as well. These are actual guards, not simplifying assumptions about determinants of a symbolic matrix.

The two exact degrees before saturation are (163,156) in (b) at (a=1) and (187,176) in (a) at (b=1). In each case the replay takes the whole gcd, then repeatedly removes **only** common factors of the named live numerators. The remaining gcd is a single irreducible factor, of degree 28 or 32 respectively. All exact candidates on either slice are therefore algebraic roots of their respective factor.

At the simple places below the monic factor retains its full degree and nonzero derivative. The exact normalized width field embeds there, all the width denominators listed above are units, and the first left temporal row with the three corrected moments has a nonzero four-row cofactor. Its (Q) is therefore projectively the actual shape in characteristic zero. The two endpoints, all slope readings and the product denominators in the calibrated inverses are units at the displayed place. One does not need to assume them live for all arbitrary widths.

| exact slice | whole factor degree | residue place / derivative | (Q) increasing powers, including any degree drop | oriented first-pool lines | physical projectivity |
|---|---:|---|---|---|---:|
| (a=1) | 28 | (p=19, b=16, 5) | ((4,5,9,16,15)) | ((16,3),(10,3)) | (11mod 19) |
| (d=0) | 32 | (p=17, a=14, 14) | ((8,9,2,9,0)) | ((16,11),(12,15)) | (10mod 17) |

Both oriented first-pool lines must represent the same physical first pool up to the actual response calibration, so for lines ((L_0,L_1),(R_0,R_1)) in their own coordinates the required determinant is (L_0R_1+L_1(R_0+R_1)=0). The displayed nonzero residues exclude the **entire** respective exact irreducible width fields, not only the tables of residues. All normalizations use measured coefficient data, not a reduction of unknown physical stages.

The deterministic standalone exact replay is `python3 -B replay_erk11_dormant8_opposite_endpoint_plateaus.py` with python-flint 0.9.0, no cached polynomial or scratch import. It checks both full univariate exits in under one second on the reference replay. The adjacent portable Lean checks the scalar doubled-root clearing and two arithmetic witnesses on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The actual topology, paid ordinal moments and algebraic fibre transfer remain mathematical. Ordering is used for the inherited width flag and weight-port proofs; once the actual analogous guards are supplied, the new algebra is characteristic zero.
