# A quartic diagonal equation and one degree-150 short-ratio field for both depth-eight 3/5 layouts

For a strict lower triangular tableau of ordinary order ≥8 over a characteristic-zero field, at most ten stages and exact active dependency depth eight with forward doubled height 3 or 5, orient the rising cover so its **short fixed side** is double at label 3. If g is the common nonzero diagonal and u the actual short first shift divided by g, then (g,u) satisfies the bidegree-(4,4) equation below and u is a root of the [single irreducible degree-150 polynomial](phase.json). Both short third clocks' normalized shifts w₁,w₂ are distinct and w₁+w₂=2(u+1). Only if the short direction is the original ordinary one do we also assert the product formula below. These are necessary conditions, not witnesses for a tableau. In particular the argument does not assume all signed rows start with nonzero individual weight or identify fixed complementary labels with actual reverse heights.

## Paid initial ratio and graph guards

The [true two-ended experiment](../sdirk-eight-depth-eight-two-ended-accelerated-quadratics/README.md) and [four exceptional face exclusions](../sdirk-eight-depth-eight-double-three-five-nonvertical-heads/README.md) apply to these fixed covers. Let v be the other ratio. Here u≠0,1,2. Also 3u−2≠0: at the second singleton the actual nonzero feed and the [original signed singleton identity](../sdirk-eight-saturated-signed-reverse-heights/README.md) give feed·k(u)=2u(3u−2)z₂ in normalized units, where k(u)=4u−(1+2u−u²)(2−u). At 3u=2 the bracket does not vanish. All fixed singleton feeds invoked here exist on an eight-hop path; no interior numerically zero b was canceled.

Use the raw short binary determinant Θ₃(g,u), the genuine no-mark W(g,u,v)=8!V_v* N³ V_u, and the two original one-sided a|cd trilinears C_S,C_L with their first mark mapped by a|c. The last two marks of either flag are its opposite head's known singleton clocks; see the preceding ratio-face packet. Each trilinear vanishes even if the map is the zero pair. Hence the original bivariate equations Θ₃=Res_v(W,C_L)=Res_v(W,C_S)=0 are necessary, including finite roots at all specialized degree losses. Actual original v-degrees for the resultant operands are 3,12 and 3,3. Each full factorization is checked; drop only nonzero integer content and factors g or 3u−2. The remaining primitive (g,u) factor bidegrees in these three groups are respectively
```
(42,36), (48,36), (9,9), (7,3)
(5,3), (27,3), (42,18), (5,3), (5,3)
(42,36), (7,3).
```
Every physical tuple must meet at least one factor in each group. For each of the following six polynomials f in u, project the first two groups against f by taking the product of the original u-resultants, once per distinct factor in that group. The two resulting polynomials in g are coprime over ℚ in **every** case. The original full-degree Sylvester finite-common-root argument is enough; the group need not have a unique true factor, and the roots of f do not need to split in the base field.
```
u²−2u−1;  4u²+u−2;  u⁵−9u⁴+14u³+16u²−6u−4;
2u³−8u²+u+2;  κ=u³−4u²−u+2;  T=u⁸−8u⁷+21u⁶−6u⁵−41u⁴+4u³+26u²−2u−4.
```
Thus all are true nonzero scalars. In particular k=−κ≠0, so the signed starting weight of singleton short label 2 is nonzero by the actual feed identity. Starting entries at 0 and 1 were already live. Locally divide by these first three entries only. The initial normalized shifts are 0,u,2u, strict row taps u and (2u−a,a), with a=2u(3u−2)/k and β=1+2u−u².

## Two real or signed third rows as *projective* stages

In either direction use dimensionless n=N/g, clock H=C/g−I, A₀=I+n, C₀=I+H and actual initial z (ones or original weights). Put d=A₀ C₀z−C₀²z/2, Y=n²z. The [saturated actual flag](../sdirk-eight-saturated-signed-reverse-heights/README.md) gives Hd=βnd, 2nH²z=n³z+HY, and the whole grade-four pure space is R times the grade-two space, where R=C₀A₀−A₀C₀−A₀². Its four numerical generators are R applied to z,C₀z,C₀²z,n²z. In ordinary orientation ordinary zero-profile squares are included. In signed orientation we use **only actual linear words** for the common sum and quartic. Both d and n²d in these formulas are the orientation's actual defects.

For a label-3 physical stage of shift w, let z_i be its original starting entry and p_j=n_{ij}z_j for j at short labels 0,1,2. They are the only possible predecessors, not necessarily all nonzero. Write d₀,d₁,d₂=1/2,β/2,1/2+2u−2u²+au in the locally normalized first three rows. The true row sum is ∑p_j=wz_i, and the other two equations reduce to
```
B (p₁,p₂)ᵀ = (0,b z_i)ᵀ,   b=−w(1+2w−w²−β)/2,
B = [ 2u²−wu,                8u²−ua−2wu
      wu−β(d₁−1/2),          2wu−β(d₂−1/2) ] .
```
Set D=det B, P₁=−B₁₂ b and P₂=B₁₁ b. Do **not** divide by D or z_i. With indices starting at 1 in B, the solution for this stage is
```
(z_i,p₁,p₂)=τ_i(D,P₁,P₂).
```
Indeed these are signed minors of the two-by-three system. P₂=−u w(w−u)(w−2u)(u+w−2)/2. Let D₀=κD/u³, a linear polynomial in w. At w=0,u,2u,2−u it evaluates respectively to
```
−(u−2)(u²−2u−1)(4u²+u−2);
(u−1)(u⁵−9u⁴+14u³+16u²−6u−4);
κ(2u³−8u²+u+2);
−u³(u−2)(u−1)².
```
All are nonzero by the previous original guards, so the three minors never simultaneously vanish; the system has rank two everywhere. τ_i≠0: otherwise all its possible incoming taps vanish since the first three z_j are nonzero, and z_i=0; the entire physical word coordinate would vanish, contrary to saturation. This includes a silent signed stage (z_i=0, D=0); it is not a limit of a presumed normalized tableau. Equal w would give proportional coordinates on *every* word via the same projective stage and common clock, forbidden by full word rank. For w=0,u,2u the nonzero D allows normalization and the row exactly duplicates the earlier source/first/second row respectively, also forbidden. The projective word evaluations are linear in (z_i,p₁,p₂); divide out only τ_i on this row.

## The corrected scalar moments on five sites

The four local numerical R-columns span the correct pure space. Interpolate any column F on the first three rows by the first three R-columns; their determinant is −2u³. Subtract the same combination at a third row and call this residual r_F(w), in its projective scaling τ_i=1. For the fourth R-column (R n²z),
```
r₄(w) = −u⁶(u−2)(u−1)² w(w−u)(w−2u)/κ² ,
```
nonzero on both actual third rows. Thus for any F in the pure space the two row stamps r_F(w_i)/r₄(w_i) agree. For F=n²d the stamp is a quadratic in w with coefficient of w² equal to −(3u−2)κ/[2u³(u−2)(u−1)²] and coefficient of w equal to −2(u+1) times that. Since w₁≠w₂ their sum is S=2(u+1). Nothing in this step required a nonzero third-stage z_i.

For arbitrary F define Λ(F) to be the difference of its two stamps divided by w₁−w₂. It annihilates the entire actual pure grade-four space. Exact evaluation for F=C₀ʲz, j=0,…,4, simplifying with w₂=S−w₁, gives the following five values times the **same nonzero factor** −κ/[u³(u−2)(u−1)²]:
```
m₀=(u−2)²(u²−4u+2),  m₁=(u−2)(u−1)(u²−3u+1),
m₂=2u(u−2)(u−1)²,   m₃=6u²(u−1)²,   m₄=24u⁴.
```
These identities are independent of the product w₁w₂. No division by m₀, u²−4u+2, a terminal mass, or a signed third starting weight is needed. The numerical shifted-Legendre vector L₄(C)z is in the actual grade-four pure space: it annihilates every opposite grade-three feature since `L₄` is orthogonal to scalar powers through three; equality with the annihilator follows from saturated dimensions (in the opposite orientation use reflected L₄(1−c)=L₄(c)). This is the same Hilbert argument as in the [original five-live-clock proof](../sdirk-eight-at-least-five-active-clocks/README.md), and is not a claim that L₄ is identically a zero scalar polynomial. Hence
```
m₀−20g m₁+90g² m₂−140g³ m₃+70g⁴ m₄=0.
```
The original degree is exactly (4,4) in (g,u). Taking each factor group's product of resultants against this quartic **in g** gives three genuine original polynomials in u. Their complete primitive gcd in ℚ[u] is u⁶³(u−2)³⁰ f₁₅₀(u), with f₁₅₀ irreducible of degree 150. The excluded initial ratios leave only f₁₅₀, as stated.

**Ordinary-only supplement.** For z=1, neither third D can be zero by the projective null line (z_i=1), so the true local square d² in its homogeneous row is represented by the projective d_i²/D. Apply Λ to this visible zero-profile square. Its stamp difference equals the following *nonzero unit times* the displayed numerator:
```
w₁w₂ T − u(u−2)(4u²+u−2)(2u⁵−10u⁴+5u³+24u²−6u−6).
```
The unit is ±(u−2)(u²−2u−1)/(D₀(w₁)D₀(w₂)); every factor was paid in this ordinary orientation. Thus the true product is the displayed constant term divided by T. No signed square is used for an undetected signed short side.

## Replays and scope

`python3 -Bu algebra.py` (python-flint 0.9.0 and SymPy 1.14) runs `local.py` for the complete projective identities over rational functions and all original clock, norm and factorization tests. The common denominators in the projective word calculation are the listed u guards and r₄(w); only the explicitly ordinary supplement introduces D₀(w) at a third site. `python3 -Bu direct.py` (stdlib) builds literal three-by-four constraint null lines and left annihilators by signed minors. It tests 99 complement pairs, 99 noncomplements, actual zero starting entries, the separate ordinary-square residuals and three simple places of f₁₅₀. These control the original symbolic proof; they do not establish existence of a tableau. The [companion physical exclusion](../sdirk-eight-depth-eight-double-three-five-impossible/README.md) uses an independently reconstructed placed scalar gate. Neither packet excludes all depth-eight tableaux or changes width 10–11.
