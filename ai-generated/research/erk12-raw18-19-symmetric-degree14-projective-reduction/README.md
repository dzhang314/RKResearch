# Raw18/19 ERK12: a degree-at-most-14 symmetric scalar rank-loss eliminant

**Exact scoped result.** Use the published 20→13 real ERK12 clock-release chart, keeping the old nine forward rows and their weighted contacts 0 and a=ρ/2=1/4. Move only the actual singleton labels d=c18 and e=c19; keep the other seven suffix labels, including the actual repeat d_*=c16=c17 and raw13 at one, and refit scalar weights on the same eleven distinct sites. In the live, contact-separated first-size-six release chart, every nonzero release compatible with all original necessary equations is at a real root of one nonzero univariate polynomial of degree at most 14. This is a written scalar reduction. It neither isolates any of those roots nor asserts that a projected support lifts to a Tableau.

## Unordered two-mover coordinate and exact moving mass product

Let N be the old monic degree-eleven scalar node polynomial. Put P=N/((X−d)(X−e)), and write
    A=∫ P(X)(X−e)dX,     B=∫ P(X)(X−d)dX,
    C=∫ P(X)dX,          V=∫ X P(X)dX .
All integrals are on [0,1]. Thus A=V−Ce, B=V−Cd, A−B=(d−e)C and AB≠0 by the original nonzero cardinal masses A=λ_d N'(d), B=λ_e N'(e). The latter prime is an X derivative. Write U=∏_{z∈Z}(X−z) for the six fixed singleton clocks Z (raws 10–15); then P=X(X−a)(X−d_*)U exactly.

The complete scalar order-eleven quadrature locus for the two moved labels (degree eleven in the clock, order twelve as RK bushes) is the one-parameter unordered moving factor
    L_t(X)=(X−d)(X−e)+t(CX−V),     N_t=P L_t.
Indeed the difference of monic quadratic factors is affine in X and must be in the kernel of ∫P times that affine polynomial. The kernel is exactly the line C X−V because (C,V)≠(0,0); ∫N=0 was paid by the original scalar quadrature. For connection to the old labelled shifts d+δ,e+ε, with ε=−Aδ/(B−Cδ), exact expansion gives t=δ(δ+d−e)/(B−Cδ). The labelled denominator B−Cδ=0 is a genuinely insoluble fibre of that shift equation because B≠0, δ≠0 and A≠0. The symmetric t chart does not divide by C and includes C=0. Every finite valid t gives the two unordered roots r,s of L_t, with at most two assignments to the physical distinguished raws.

Write L_t=X²−S_t X+P_t, where S_t=d+e−tC and P_t=de−tV. For a new site x, put g_x(t)=∫ N_t(X)/(X−x)dX; its new scalar mass is λ_x(t)=g_x(t)/N_t'(x) when the sites are distinct. At the two movers
    g_r=V−Cs,   g_s=V−Cr,   g_r g_s=V²−VC S_t+C²P_t=AB .
Thus moving numerators are genuinely nonzero on valid finite support, not an unverified nonzero assumption. For either assignment, B−Cδ=V−Cr is the numerator of the other moving site and is nonzero. Let G_t(X)=V−C S_t+CX, so G_t(r)=g_r.

## Signed partial fractions and pole cancellation

Let F=(X−ρ)U; its seven simple roots Z∪{ρ} are fixed and distinct. For every z∈Z set
    J_z=∫ P(X)/(X−z)dX,     f_z(t)=g_z(t),
and put f_ρ(t)=L_t(ρ). These seven f_z are affine and nonzero at t=0. Fixed singleton division gives
    f_z(t)=G_t(z)+L_t(z) J_z,
    f_z'(t)=C²−(V−Cz)J_z,
    AB−(V−Cz) f_z(t)=L_t(z) f_z'(t).
Here and below f_z' means the t derivative. For the last equality use (V−Cz)G_t(z)=AB−C²L_t(z). The t-slope of f_ρ is Cρ−V.

Let Ω_t=(X−d_*) U L_t be the nine-group node polynomial, K_ρ=X(X−a)(X−ρ), and define the same six bare moments as the paid Hankel screen:
    M_k=Σ_{x≠d_*} (x−d_*) x^k/[λ_x K_ρ(x) Ω_t'(x)^2],   0≤k≤5.
On the distinct support, multiplying λ_x by N_t'(x)=x(x−a)Ω_t'(x) shows the summand coefficient is 1/[g_x(x−ρ)(U L_t)'(x)]. Thus the fixed singleton contributions are z^k/[f_z(t) F'(z)L_t(z)]. For a mover x, the invariant product gives 1/g_x=(V−Cx)/(AB) and its contribution is (V−Cx)x^k/[AB F(x) L_t'(x)].

The fraction (V−CX)X^k/F(X) is proper for k≤5, with partial fractions
    Σ_{F(z)=0} (V−Cz)z^k/[F'(z)(X−z)] .
For the two roots r,s of L_t the signed identity is
    Σ_{x=r,s} 1/[(x−z)L_t'(x)] = −1/L_t(z).
For example interpolate the two values via (X−z)^−1 ≡ −(X+z−S_t)/L_t(z) mod L_t and take its linear coefficient. Thus the moving contribution is the negative of the seven corresponding fixed-pole fractions divided by AB. Combining it with the old fixed singleton terms cancels L_t(z) exactly by the displayed identity; at ρ use −(V−Cρ)=f_ρ'(t). The resulting uniform identity is
    M_k(t)=(AB)^−1 Σ_{z∈Z∪{ρ}} [z^k/F'(z)] f_z'(t)/f_z(t),     0≤k≤5 .
No individual slope is divided by, including when a slope is zero. The identity comes from two moving roots but the resulting rational function requires finding neither root to compute coefficients.

## Hard degree bounds, including constant or coincident factors

Let p=p0+p1X. Take Q_t(p)=S_1(p)−d_*S_0(p) and the same signed Hankel H_t(p)=(p0 M_{i+j}+p1 M_{i+j+1})_{i,j=0,1,2} of the guarded necessary screen. Its determinant must vanish for any nonzero release (also when the release has equal values on the repeat). The old proof uses only the unchanged actual front contacts and witnesses, the new scalar quadrature, and the live last-singleton entry. Put
    D_Q=∏_{z∈Z} f_z(t),     D_H=D_Q f_ρ(t).
Products here are **indexed products**, not products of distinct irreducible factors. Proportional affine factors, common zero locations, and nonzero constant factors are all allowed in the identities.

1. Q^#(t,p)=(AB) D_Q Q_t(p) is a binary quadratic with coefficient polynomials in t of degree at most four. In fact
       Q^#(t,p)=Σ_{z∈Z} [K_ρ(z)p(z)^2/F'(z)] f_z' ∏_{u∈Z,u≠z} f_u .
   The ρ term is absent since K_ρ(ρ)=0. This expression has initial degree at most five. The coefficient of t^5 is (∏_{z∈Z}f_z') times the sum of K_ρ(z)p(z)^2/F'(z) over all seven roots of F (the ρ term is zero). That sum vanishes: for a monic degree-seven F, the barycentric sum of any polynomial of degree at most five is zero by leading coefficient interpolation. This holds equally when some slopes vanish.
2. H^#(t,p)=(AB)^3 D_H det H_t(p) is a binary cubic with coefficient polynomials of degree **at most one** in t. Each term in H_t is rank one along v_z=(1,z,z²)^T. Cauchy–Binet gives the polynomial
       H^#(t,p)=Σ_{J⊂Z∪{ρ}, |J|=3} Vand(J)^2
                       ∏_{z∈J}[ f_z' p(z)/F'(z)] ∏_{z∉J} f_z(t) .
   This proves polynomiality without any coprimeness assumption on the f_z. To sharpen its degree, work over the fraction field in p0,p1 and expand in u=1/t. If m of the seven f_z are constant, then (AB)H_t=u H_0+O(u²), where H_0 sums p(z)v_zv_z^T/F'(z) over the nonconstant factors. The sum over all seven nodes is zero entrywise, again because degree is ≤5. Hence H_0 is minus the sum over the m omitted nodes and has rank ≤min(m,3). Determinant multilinearity requires at least 3−min(m,3) columns beyond the uH_0 contribution. Thus det H_t=O(u^(6−min(m,3))). Since D_H has degree 7−m, the polynomial has t-degree at most 1−m+min(m,3)≤1. If the bound is negative it is identically zero; the paid t=0 witness precludes that case for these actual inputs. Coincident polar locations do not alter the indexed Cauchy–Binet expansion or this power count.
3. Form R(t)=Res_hom(Q^#,H^#) as the determinant of the homogeneous coefficient map Q^#·P_2+H^#·P_1→P_4. Its three Q columns have t-degree≤4 and two H columns t-degree≤1, so deg R≤14. This map retains p0=0. At t=0 all denominators are nonzero and the exact old Q has exactly two distinct real projective roots; the two paid Hankel signs certify H^# nonzero at both. Those are all the complex projective roots of this nonzero binary quadratic, so R(0)≠0. Hence at most fourteen scalar t values, and at most two assignments of the movers per t, can pass this projected rank gate.

Nothing was cancelled from the physical chart. Guard distinct real roots of L_t and no collision with any fixed site (including 0,a,d_* and 1), avoidance of all decoder contacts, and nonzero masses at every live site. If L_t(z) cancels algebraically at a fixed singleton collision, that collision is still outside the chart. A zero of f_z at a fixed singleton normally makes its mass zero, provided its node derivative is nonzero; a zero of f_ρ means a mover hits the unweighted decoder contact. Both remain separate exceptional families. Proportional factors in the coefficient products can create spurious scalar resultant zeros at masked poles; no cancellation assumes the poles are distinct. The fixed repeat mass must have the intended sign and be split live, the last singleton must stay live and not equal one, and the common projective p must be real and satisfy the original square-sign condition (S_0≤0 for the selected positive repeat split). A rank-loss point does not solve the remaining actual suffix equations. An identically zero release and other clock families are not decided here.

## Small next isolation ingress, held only

The required coefficient field is generated by the **exact original nine scalar labels and their nine pooled masses** (together with rational 0,a,ρ), not by rounded midpoints. These are determined by the published isolated real solution (τ,s,x,z_1,z_2,z_3) of the six original rational equations and the literal physical fold; the pinned fixed-fold receipt already supplies enclosing intervals for all nine c, μ, and Ω'_old. The two old contact masses can be recovered from the exact degree-zero and degree-one moments. For all fixed sites, including contact/repeat guards, g_z(0)=λ_z N'(z) and
    J_z=[(g_z(0)−A)/(z−d)−(g_z(0)−B)/(z−e)]/(d−e)
are exact low-input reads whenever the indicated z is a fixed site of P. The rational formulas above and these old enclosures suffice for sign-certified coefficient intervals if they separate; they do not give an unconditional exact equality/sign oracle in the six-generator field.

A minimal next held certificate would build Q^# and H^# **directly by the displayed coefficient sums**, not by interpolating parameter samples. Constant-normalize each nonzero f_z(0) to one to limit outward growth. Use only coefficients 0–4 of the six Q products and 0,1 of the 35 Cauchy–Binet products, whose omitted coefficients are already proved zero. Compute the one 5×5 coefficient determinant with degree fourteen. Then cover one real half-line only, preferably the complementary t>0 half: on the already sampled δ>0 pole-free arc the signed old B<0, d>e and B−Cδ<0 imply t<0. Apply t=u/(1−u) to R and use one bounded interval-Bernstein/Descartes subdivision queue on 0<u<1, e.g. at most 32 boxes and 768-bit outward arithmetic before any refinement. Remove an interval only on a certified sign or zero real-root count; certify a single root only with separated variation bound and endpoint signs. A padded u=1 infinity factor is not a finite candidate. If coefficient signs, tails, repeated roots or support poles remain unseparated, report those boxes without deciding them. To prove an exact coincidence or sign that old boxes cannot separate requires the pinned original six-equation root and a separately justified refinement or ordered-real algebraic sign procedure, not another scan or an assumed coefficient equality. No new ground arithmetic, interpolation, scalar isolation, or Lean run was performed for this reduction.
