# The second-slack, ordinary-rank-two sixth singleton is impossible

Over any characteristic-zero field, no ordinary order-nine strict SDIRK tableau of width ≤13 and exact active depth seven has ordinary cubic pure rank two, reverse singleton k′=5 (ℓ=2) and forward singleton k=6. No individual output-weight or clock-distinctness hypothesis is imposed. The [earlier nonzero-β result](../sdirk-nine-seven-edge-second-slack-regular-fourth-on-excluded/README.md) already handles that parameter; this proof closes the previously remaining zero-β, signed-rank-two case. Other singleton positions, ordinary rank three, greater depths and the unrestricted real 13–14 interval are not decided here.

Use normalized strict N=A/g−Id, h=c_RK/g−1, T=1/g=7q+2, I=7q, Fⱼ=Nʲ1 and Rⱼ=bᵀNʲ. Lⱼ is the formal (J−Id)ʲ1 profile in shifted variable and μⱼ(P) its order functional, the average integral on [0,T] of (J−Id)ʲP(y−1). Symbols X and x below are different: uppercase X is the integration variable; x is the physical off-third shift. Use the [source-only head](../sdirk-nine-seven-edge-zero-beta-clean-support-and-head/README.md) and [path support](../sdirk-nine-seven-edge-slack-and-support/README.md). The seven non-source R₃ sites have shifts
```
u,v=1±√2,  t=2q,z,  c=3q,x,  a=4q.
```
All seven are different by the independently proved [early-collision theorem](../sdirk-nine-seven-edge-zero-beta-last-singletons-early-collisions-excluded/README.md); collision with the silent source 0 is still permitted. R₂ additionally sees y (off-four) and e=5q (on-five). R₁ additionally sees r=6q and s=8q−2, since the distinct, individually live signed first shifts are q and 2−q. The source reads in R₀,…,R₆ are zero by the proven d=e_source/2. All statements use true rank/clock and trace data, not a numerical search.

## 1. The homogeneous off-fourth calibration

Set U(X)=(X²−2X−1)(X−t)(X−z), λ=μ₇(1), sc=μ₄(U)/λ, and ν(b,d)=μ₃((X−b)(X−d)L₃). The R₄ and three marked R₃ readings give F₃,c=U(c)/sc and the three products (R₃)ᵢF₃,ᵢ on c,x,a from the three-node Vandermonde (at x the value is ν(c,a)/((x−c)(x−a))). At a, (R₃)_a F₄,a=λ. Thus λ,sc,ν(c,a) are genuinely nonzero, the last by the true off-third extremal reads. Apply the scalar R₃ test to (X−a)U. Only c,x contribute. With P=μ₃((X−a)U), define
```
J_z(X) = [(c−X)P−sc·ν(X,a)]/ν(c,a).
```
This affine polynomial of X satisfies J_z(c)=−sc, J_z(x)F₃,x=−U(x). Its coefficients are affine in z. Put C_z=−μ₃(U+J_zL₃)/λ, and let the true grade-four column, respectively its model, be
```
K = U(H)1 + J_z(H)F₃ + C_z F₄ − 2U(0)d,    k_z = U+J_z L₃+C_z L₄ .
```
At the source and u,v,t,z,c,x it vanishes. At a it vanishes as well: R₃K=μ₃(k_z)=0 by the choice of C_z, all other live R₃ sites already vanished, and (R₃)_a≠0.

Write D=μ₂((X−e)k_z), Y=μ₂(X(X−e)k_z). Then **Dy=Y and D≠0**, with D,Y affine in z. The equality is the paid R₂((H−e)(H−y)K)=0. To see the slope is nonzero without assuming any numerical gap, the [one-mark visibility theorem](../sdirk-nine-seven-edge-one-mark-visibility/README.md) at m=5 makes E₄ restrict injectively to all nine physical rows through forward height four, including y. The nine features h⁰,…,h⁴,d,F₃,hF₃,F₄ are a basis: rational Hilbert pairing separates the five powers from K₄; d,Nd,HNd,N²d form a triangular K₄ basis from the source, first pair and on-second as in the [zero-β prefix proof](../sdirk-nine-seven-edge-second-slack-third-singleton-excluded/README.md). The exact cubic 4Nd=3(F₃−L₃)−(h−4)d and Hd=0 give the first two changes from Nd,HNd. For F₄−L₄, subtract (−2+h/3)Nd and its source multiple of d. The first-donor values vanish; at t its read is 3(t²−2t−1)/8, whereas N²d has (t²−2t−1)/4≠0. This follows directly from L₄+(−2+X/3)(−3L₃/4)=−3(X²−2X−1)/8. The last basis pivot is 3/2. Thus K is nonzero (coefficient 1 of the h⁴ feature) and K_y≠0. The actual D=(R₂)_y(y−e)K_y≠0 by the physical off-four extremal and its distinct reverse partner e. Both finite proof places also verify the determinant of the two affine fractional-linear coefficients, although that nonconstancy is not needed for the veto.

## 2. Five actual rows give a matrix pencil in x

The [rank and ordinary weighted-transport lemma](transport.md) ensures K₅ has dimension seven even though the signed cubic rank is two. In particular
```
bᵢ(F₃,ᵢ−L₃(hᵢ)) = (α+ηh′ᵢ)·d′ᵢ,    h′ᵢ=I−hᵢ,    d′ᵢ=(R₂)_i−L₂(h′ᵢ)bᵢ .
```
For k=6 the original β′=1+q(2−q) is nonzero. Signed D(1) and its two true cubic identities give, without dividing any row reading,
```
2h′ᵢ(hᵢ−r)(hᵢ−s)bᵢ = ((4+β′)h′ᵢ−4β′)(R₂)_i−3β′(R₃)_i .
```
See the [signed recurrence and its separate cardinal verification](../sdirk-nine-seven-edge-zero-beta-last-singletons-early-collisions-excluded/README.md). Consequently the matrix with rows (d′ᵢ,h′ᵢd′ᵢ,bᵢ(F₃,ᵢ−L₃(hᵢ))) has rank ≤2, **including** d′ᵢ=0, bᵢ=0, or loss of both fit columns. We use just the actual sites h=u,v,t,z,c.

Here are full algebraic formulas for an equivalent necessary, rowwise-scaled pencil. To avoid late divisions put S(X)=(DX−Y)(X−e), ρ=μ₂(S L₄)/λ and V(f)=μ₂(S f)−ρ μ₃(f). Write k₀=V(L₃), k₁=V(XL₃), and j₁=[X]J_z. At h in {u,v,t,z} set B_h(X)=∏_{w∈{u,v,t,z},w≠h}(X−w); this product is by the four **labeled** early sites. Define
```
g_h = B_h(h)(h−a)U(c)(c−h),
A_h = (c−h)[U(c) μ₃(B_h(X)(X−x)(X−a)) − sc ν(x,a)B_h(c)],
V_h = (h−a)U(c){(h−x)(c−h)[V(B_h)+j₁k₀] − J_z(h)[(x+c−h)k₀−k₁]}.
```
At h=c use g_c=U(c)(c−a), A_c=sc ν(x,a), V_c=(c−a)sc(k₁−x k₀).

In all five cases A_h=g_h(h−x)(R₃)_h by the six scalar cardinal readings after subtracting the known c contribution (use the scalar test B_h(X)(X−x)(X−a)). To check the V formula, set vᵢ=S(hᵢ)(R₂)_i−ρ(R₃)_i on the earlier seven sites. The y,e terms vanish identically; the model functional for this vector is precisely V. By (R₃)_aF₄,a=λ, v_a=0, without using F₃,a. Thus v_cF₃,c and v_xF₃,x are two readings of sum k₀ and first moment k₁. Use the scalar test B_h and J_z(c)F₃,c=−U(c), J_z(x)F₃,x=−U(x). Dividing J_z(X) by X−h gives j₁+J_z(h)/(X−h); the two-site reciprocal sum is ((x+c−h)k₀−k₁)/((c−h)(x−h)). Substitution gives V_h=g_h(h−x)v_h, and at c use the literal v_cF₃,c=(k₁−xk₀)/(c−x). Only the **already distinct seven early clocks**, nonzero F₃,c,F₃,x and fixed field units are needed in this derivation.

Write W_h=ρA_h+V_h, Δ_h=S(h), r_h=I−h, and set
```
P_h = ((4+β′)r_h−4β′)W_h−3β′Δ_h A_h,
Q_h = 2r_h(h−r)(h−s)W_h−L₂(r_h)P_h .
```
The first four scaled rows are (Q_h,r_h Q_h,−L₃(h)P_h). At h=c the row is (sc Q_c,sc r_c Q_c,(U(c)−sc L₃(c))P_c). These expressions are affine in x. They are the true rank rows multiplied respectively by 2g_h(h−x)Δ_h r_h(h−r)(h−s), with the additional factor sc at c. **The scaling need not be a unit for the necessary minor vanishings.** Thus a coincidence y=h, e=h, h=I,r,s, or an individual zero weight can zero a row but cannot invalidate the test. No normalization by b, fitted affine parameters, the source clock, a row pivot or an unproved later gap is made.

## 3. Original divisors and finite projection

Work in the explicit rational coefficient algebra ℚ[q,u]/(D₈(q),u²−2u−1), with v=2−u and D₈ the known irreducible degree-eight diagonal from the [first-slack proof](../sdirk-nine-seven-edge-ordinary-rank-two-first-slack-excluded/README.md). Reduce each product by both monic relations (D₈ up to its rational leading scalar). All required inverses of constants in ℚ(q) are computed by exact polynomial Euclid before specialization. Let z_* be the single root of sc(z); it exists with nonzero slope by the prior [original head pole](../sdirk-nine-seven-edge-zero-beta-clean-support-and-head/README.md), and sc=0 is impossible physically.

Form the ten actual 3×3 minors on the five rows. The original calculation divides and multiplies each divisor back in the above quotient polynomial ring. Only the following three normalized minors are needed:
```
M₀ = det(u,v,t)/(z−c)³,                      deg_(z,x)=(6,3)
M₁ = det(u,v,z)/[(z−c)³(z−u)(z−v)],         deg_(z,x)=(9,3)
M₉ = det(t,z,c)/[(z−c)³(z−t)(z−z_*)],       deg_(z,x)=(9,3).
```
All cancellations are earned by the prior original five-node distinctness or sc≠0. In particular z=0 is not a forbidden factor. No component is divided out merely because of a common modular factor. All three normalized minors must vanish at the **same** actual finite (z,x).

Take the padded cubic resultants in x, R=Res(M₀,M₁), L=Res(M₀,M₉). Both vanish whenever the particular original x is a common root, even if some x-leading coefficients vanish on that fibre. Their original z-degrees are at most 3·6+3·9=45 from the two groups of three Sylvester rows. The original quotient coefficients have unit denominators at both complete proof places; D₈(q) keeps degree eight with a simple selected q-root (191:138, 233:35), and u²−2u−1 splits with distinct roots. Each place **independently** covers either original first-donor assignment by extending a Hensel embedding of the abstract ℚ(q); no preferred real embedding or irreducibility of the donor quadratic over ℚ(q) is assumed. Both residue resultants in fact retain degree 45:
```
p    q    u    [z⁴⁵]R  [z⁴⁵]L   Res_z(R,L)
191  138   58    53       41        152
191  138  135    53      150         39
233   35   86    48       65         75
233   35  149    48      168        158
```
Consequently any original z must be algebraic and integral at the extending place (R has unit leading coefficient). Its finite residue would be a common root of the two original specialized resultants; their Bézout sum is a unit. This is impossible even in a ramified extension or if an originally valid denominator acquires zero reduction. No integrality or reduction of x, y, the tableau's other clocks, or individual coefficients is needed. Equivalently, degree preservation and the nonzero last Sylvester directly give original coprimality. This eliminates the complete sixth-singleton chart under the stated ordinary-rank and exact-depth premises.

## Replay

* `python3 -Bu certify.py` with python-flint 0.9 regenerates the original quotient polynomials through [the scaled pencil](pencil.py), independently checks all ten sets of monic divisions by multiplying back, and runs both complete residue lifts and degree-45 Bézout computations (about 1 s).
* `python3 -Bu direct.py` is stdlib only. At each of four donor/prime combinations it constructs 240 unrelated literal strict head configurations: solve actual R₄ and R₃ cardinals, reconstruct both second-/third-row taps and the on-fourth strict row by R₃N=R₄, then evaluate F₃,F₄ directly. Calculate the eight-feature null column and unmodified R₂ weights. It uses **none** of the analytic A_h,V_h formulas. It interpolates the three scaled cubic minors on actual evaluations on a separate grid, takes 96 literal size-six padded Sylvesters, interpolates two 45-degree projections with two extra test sites and computes their size-90 determinant (about 1 s). The interpolation points are arithmetic controls, not proposed RK tableaux; only this control needs to choose locally regular grid points.
* `python3 -Bu kernel.py` checks the regenerated [portable arithmetic receipts](../../lean/RKCert/ReviewedNative/SDIRK9SixthSingletonElimination.lean). `python3 -Bu stock.py LEAN EMPTY_DIR` checks a separate public importer on each stock release. These finite certificates do not assert a native end-to-end HasOrder proof.
