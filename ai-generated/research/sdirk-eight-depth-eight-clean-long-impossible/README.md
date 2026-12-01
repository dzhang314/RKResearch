# Actual depth-eight forward doubles 6 and 7 cannot have a clean long first ratio

For ordinary order at least eight over any characteristic-zero field, a lower triangular tableau of at most ten stages with common nonzero diagonal g and true active depth eight, doubled only at **forward height 6 or 7**, has **1+2v−v²≠0** for its ordinary long first normalized shift v. Consequently its individual quadratic defects are all nonzero: the only alternative zero count is nine, which would make its first true nonsource defect zero. Fixed zero output weights, zero taps, and a donor sharing the unweighted original source are allowed in the proof. True forward double 1 and an arbitrary nonclean long ratio are not excluded here. The real width interval remains 10–11.

## Inputs and the two free parameters

Assume β_L=1+2v−v²=0. Use the [six true collision exclusions and oriented physical head](../sdirk-eight-depth-eight-clean-long-donor-collisions/README.md) for this exact layout. The original stage 0 has b₀=0 and δ=Ac−c²/2=(g²/2)e₀. The seven fixed nonsource ordinary clocks z=c₁,…,c₆,c*=1−g are pairwise distinct. The two actual short-side donors r,r′ are distinct, do not hit the sink by their true nonzero shifts, and do not hit any of the six other fixed clocks by that separate six-case theorem. A donor **may** equal the distinct original source clock g; since b₀=0 and N₀₀=0, all formulas below still use nine distinct **nonsource** sites. We never apply a ten-site Vandermonde.

Write nᵢ=Nᵢ₀ for the original strict source taps. Order requires the ordinary quadratures through degree 7, ∑bᵢnᵢcᵢʲ=0 through degree 4, and ∑bᵢnᵢ²cᵢʲ=0 for j=0,1. Their derivation, the four calibrated individual taps at c₁,…,c₄, and the individual signed donor law are proved in the linked collision source. In particular b*, b(r), b(r′) are truly nonzero; no other b is assumed so. With T=2−4g and s=rr′, introduce the monic quadratic q(X)=X²−TX+s, fixed seven-site polynomial K(X)=∏(X−z), D=Kq, w_z=b_z q(z), t_z=b_z n_z q(z), and m=w_*. The b₀=0 clock is omitted, not pooled with a donor. The six deflated quadratures ∑w_z zʲ=1/(j+3)−T/(j+2)+s/(j+1), j=0,…,5, determine all other w_z affinely in (s,m) by the fixed six-node Vandermonde. There is a genuine free sink mass, not a seventh independent linear reading.

As in the preceding proof the joint original coefficient field is F=Q(v,g) of degree 42 over Q(v)=Q(√2). All seven sites and four taps are in F if the tableau exists, integral with the verified unit pivots at **either** simple place (p,v,g)=(1009,571,895),(1031,474,292). Both signs of the quadratic embed the same field. We apply each place to the original symbolic polynomials over F; we do not assume that the original unknown s,m, or the individual weights or taps, are integral. Integrality of exactly s,m is established below before using remaining residue equations.

## Pole-free arithmetic on the unweighted and weighted node lists

Put W(X)=∫(K(X)−K(y))/(X−y)dy over [0,1] (rational monomial functional), k₀=∫K, and
```
A(X)=q(X)W(X)+k₀X+l,    l=m K′(c*)−q(c*)W(c*)−k₀c*.
```
At **every** nonsource node u, A(u)=b_u D′(u). Indeed ∑b_uD(X)/(X−u) equals the analogous integrated difference polynomial for D up to an additive constant, by the eight quadratures; dividing its difference into the K and q parts gives qW+k₀ X+constant. The value at the sink fixes this constant. Similarly the interpolation numerator R at those nine points with values R(u)=b_u n_u D′(u) has degree ≤3: the transform ∑b_un_u/(X−u) has its first five coefficients zero at infinity. Hence the four fixed values R(cᵢ)=nᵢ wᵢ K′(cᵢ), i≤4, already determine the whole cubic. Both W, K are fixed; the coefficients of R,l are affine in s,m; t_z=R(z)/K′(z). This also enforces t_z=0 if b_z=0.

Let η=1+q(c*)/g² be the short signed first coefficient. Write k=η n_* (**not** an independently normalized weight), and use the true common μ in n(r)=k+μ(c*−r) and n(r′)=k+μ(c*−r′). With L(X)=k+μ(c*−X), the original polynomial R−AL is divisible by the **monic** q. Put R=q(V₀+V₁X)+r₀+r₁X; for R=∑R_iX^i, V₀=R₂+TR₃, V₁=R₃, r₀=R₀−sV₀, r₁=R₁+TV₀−sV₁. Taking the two original remainder coefficients and the actual sink reading gives augmented rows, in the column convention [coefficient of k, coefficient of μ, right hand side]:
```
0   [l,       c*l+k₀s,                r₀]
1   [k₀,      k₀(c*−T)−l,             r₁]
2   [m,       0,                      η t_*].
```
Here and below c* denotes the sink clock, so c*l means its product with l. No determinant of donor weights or any coefficient of q was inverted.

Two further rows represent the true square conditions. Modulo the two genuine donor readings, (R−AL)/q is exactly
```
V₀+V₁X − W(X)L(X) + k₀μ.
```
The unsquared tap moments imply ∑b_u n_u L(u) uʲ=0 for j=0,1. Subtract from the two square moments. At donors n_u=L(u), so the resulting seven-site sum is ∑ zʲ n_z [(R−AL)/q](z)/K′(z)=0. Define U=w₅ w₆ m. For each j set h_z=zʲ n_z U/K′(z). At the first four sites this uses the known original taps. For z=c₅,c₆,c* instead insert zʲ t_z ∏_{other late sites} w_y/K′(z), an ordinary polynomial. This is **identically** zʲ n_z U/K′(z) on a tableau, including if one or more of those individual weights vanish; it is multiplication of the actual identity t_z=w_z n_z, not division by a physical w. Rows 3,4 (j=0,1) are
```
[−∑ h_z W(z),   ∑ h_z(k₀−W(z)(c*−z)),    −∑h_z(V₀+V₁z)].
```
These necessary equations can weaken at zero late weights but do not remove them. At a fixed-site weight zero the original square contribution is exactly zero for any tap.

## A genuinely signed extra reading at height two, with its separate loss

At c₆ write x=(c*−c₆)/g, Y=((M/g)²b)₆ on the true signed reverse side, d₆′ its signed quadratic defect normalized by g²/2. Then d₆′=(1+2x−x²)b₆+2Y. The [signed height-two law](../sdirk-eight-depth-eight-double-first-nonzero-second/README.md) states K_x Y = 2x(η−1−2x+x²)b₆, K_x=(4+η)x−4η. Thus K_x d₆′ = η D_x b₆, D_x=−x³+6x²−3x−4, by direct expansion. The signed calibrated identity for B Nδ is global: bᵢnᵢ=n_* dᵢ′+μ(M d′)ᵢ; the reverse defect law (c*−cᵢ)dᵢ′=η(Md′)ᵢ holds even on silent rows. Therefore η b₆ n₆=(k+μ(c*−c₆))d₆′. For **η≠0 only**, multiply by K_x q(c₆) and cancel η to obtain row 5:
```
[D_x w₆,  (c*−c₆)D_x w₆,   K_x t₆].
```
Neither K_x, D_x, nor b₆ was divided out. If η=0, row 5 is **not used**.

## Why neither original branch can escape to infinity at a proof place

For η≠0 take the minors A₀=det(0,1,2), B₀=det(0,1,5), C₀=det(0,1,3), E₀=det(0,2,5). Existence of the two true unknowns k,μ forces their vanishing without solving for either. The first two, before specializing, have total degree ≤4 in (s,m) and m-degree ≤3: their first two columns are affine, last column has degree ≤2; every individual entry has m-degree ≤1. Their s⁴ coefficients, if nonzero, are constants. Both s-degrees remain four at both places. The original degree of Res_s(A₀,B₀) in m is ≤15: for total degree four in each polynomial the degree-16 term is the resultant in y of their top forms at (y,1), by substituting s=my in the fixed-degree Sylvester determinant (equivalently its scaling law). Both top forms are divisible by y because no m⁴ monomial exists. Thus their resultant is zero and the degree-16 coefficient vanishes **in F**.

At both places the first elimination indeed has full degree 15 with unit leading coefficient (392 and 815 respectively). In any extension of either place to a hypothetical solution, m is integral by the resulting monic equation; no leading coefficient involving the unknown s was inverted to earn this. The constant s⁴ coefficient of A₀ is a unit there (929 and 690), so now **s is also integral**. Reduce the original four necessary minor equations. Their resultant degrees in the m-axis are 15,20,15 for the pairings (A₀,B₀), (A₀,C₀), (A₀,E₀), and successive common degrees 15,5,0. A finite common s would force a zero of each specialized fixed-degree Sylvester determinant, even if a leading coefficient at that particular m drops. The unit gcd contradiction holds over any residue extension. Degree 20 does not require an original degree-preserving lift: both original unknowns were already integral before using that test. The η≠0 cancellation occurred only on the original branch; row 5 is polynomial and remains valid even if its reduction has η=0.

For η=0 instead s=T c*−(c*)²−g² is fixed and integral, and k=0 **in the original field**. Use only rows 0,1,3,4, deleting their first column. The 2-by-2 determinant of 0,1 has m-degree ≤2 from its two affine columns; it specializes to the full quadratics [319,82,117] and [466,790,335] in ascending order. This makes m integral without assuming any donor weight, μ, clock difference or square coefficient is nonzero at reduction. The determinants of 0,3 and of 0,4 each have unit gcd with this quadratic at each place. This excludes the branch without reusing row 5 or inferring any division by η. Together the two branches exclude all distinct nonsource placements, including the case of a donor at the silent source g; the separately proved collision theorem supplies the only other alternatives.

## Replay

With python-flint 0.9.0 run `python3 -Bu certify.py`, `python3 -Bu direct.py`, and `python3 -Bu kernel.py` (all under one second here). The first performs the monic computations and direct original-slope tests. As an independent control, the second reconstructs ordinary b and weighted taps from all nine individually split coordinates on a 7-by-7 interpolation grid at each place, evaluates the true two donor lines and both literal seven-site square sums, and then takes 25 fixed-size Sylvester determinants per projection. Its use of nonzero probe weights is only for interpolating polynomial identities, not an assumption on a physical solution. It reproduces every projection coefficient in controls.json. The conservative probe degrees are at most six in either variable for the four small minors (row 3 has column total bounds 3,3,4); 25 samples cover the total-degree resultant bound 4·6=24. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` compiles the [stock Init certificate](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightCleanLong.lean) and independent public consumer. Its six Bézout identities are the residue arithmetic checks, not a claim that the entire tableau reduction is already formalized in Lean.
