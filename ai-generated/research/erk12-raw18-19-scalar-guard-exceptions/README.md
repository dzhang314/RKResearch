# All scalar support exceptions in the raw18/19 two-clock chart

This is a classification of the allowed scalar quadrature sites and their possible zero masses, not an RK reconstruction. Retain nine fixed sites (the two weighted forward contacts 0,a=ρ/2, six fixed suffix singletons raws 10–15, and the pooled repeat γ=c16=c17). Move only the two old singleton sites d=c18,e=c19, in either label assignment. No a priori bound on real abscissae is imposed. The third forward contact ρ=1/2 is not one of the nine fixed scalar sites.

## Collisions are impossible even before any liveness condition

Let N_old=P L_0 with P the fixed monic degree-nine factor and L_0=(X−d)(X−e). Put C=∫P, V=∫XP, A=V−Ce, B=V−Cd, integrals on [0,1]. A and B are nonzero by the original distinct live movers, and the authenticated bounds have A,B<0. For any two real moved sites r,s (not initially assumed distinct or live), the candidate degree-eleven polynomial N=P(X)(X−r)(X−s) vanishes at every labelled scalar site. Exact quadrature through degree eleven entails ∫N=0 even if some weights vanish or some labels coincide. Subtracting L_0 leaves an affine polynomial in the one-dimensional kernel of integration against P, hence the factor must be L_t=L_0+t(CX−V) for a finite real t. Neither C nor V needs to be divided by for this deduction.

Let g_x=∫N_t/(X−x) for a site x. For a moving root r or s, g_r=V−Cs and g_s=V−Cr, and
    g_r g_s=V²−VC(r+s)+C²rs=AB≠0 .
These identities remain algebraically valid when r=s. If r=s, or either mover equals a fixed scalar site, the appearing repeated factor has multiplicity at least two in N_t. Removing one copy leaves N_t/(X−x) of degree ten still vanishing at every actual scalar site. Exact quadrature would then give g_x=0, contradicting the invariant for that mover. This includes a double mover, either moving-to-fixed collision, and simultaneous collisions. Thus valid scalar quadrature has eleven distinct labelled sites. Conversely for distinct sites and ∫N_t=0, integrating the unique degree-ten Lagrange cardinals fits degree eleven too. A labelled moved site always has nonzero mass since λ_x=g_x/N_t'(x) and the mover product is nonzero.

## Fixed mass and contact events are exactly localized, with rational guards

At a fixed site z, g_z(t)=g_z(0)+t g'_z is affine and g_z(0)≠0. For distinct scalar sites, λ_z(t)=0 exactly when this numerator is zero. For the six fixed suffix singletons and the repeat let β_z=g'_z/g_z(0); for the unweighted contact put β_ρ=(Cρ−V)/L_0(ρ), so the separate event L_t(ρ)=0 is 1+tβ_ρ=0. All the β below are already in the authenticated coefficient or first-bracket square receipt, not re-evaluated here. Set q=65536 and τ=t/q.

The following coarse strict intervals for qβ follow from **both** signed 768-bit endpoint prefixes. For digit counts below count hexadecimal magnitude digits, excluding the sign and 0x. The archived keys are the actual raw group IDs; the coefficient receipt key 0 in the contact-factor list means ρ, not the origin.

    site    common sign/prefix and digits      qβ interval            zero location τ=−1/(qβ)
    10       −2f…,189                          (−48,−47)/16           (1/3,16/47)
    11       +36…,189                          (54,55)/16             (−16/54,−16/55)
    12       −77…,188                          (−120,−119)/256        (32/15,256/119)
    13       −79…,188                          (−122,−121)/256        (128/61,256/121)
    14       −1a…,189                          (−27,−26)/16           (16/27,8/13)
    15       +30…,190                          (48,49)                (−1/48,−1/49)
    repeat   −e2…,188                          (−227,−226)/256        (256/227,128/113)
    ρ        −21…,189                          (−34,−33)/16           (8/17,16/33)

For example a magnitude with 189 hex digits and prefix 2f is strictly between 47·16^187 and 48·16^187 in the input integer units; multiply by 2^16/2^768 to get (47,48)/16. The strictness for all listed bounds is supported by the additional printed digits in both archived endpoints. The two negative intervals are separated by −16/55<−1/48; the three small positive intervals satisfy 16/47<8/17, 16/33<16/27, and 8/13<5/8. The repeat interval lies strictly in (9/8,17/15), because 256·8>227·9 and 128·15<113·17. The two large intervals are above 2, and 256/121<32/15. Thus there is no coincidence among any of these eight events.

Let a_0=−qA, b_0=−qB, c_0=−qC (here a_0 is not a forward contact). The same archived prefixes give d−e∈(157,159)/256, a_0∈(72,73)/256, b_0∈(28,29)/4096, and c_0∈(114,115)/256. The moving quadratic discriminant is exactly
    Δ(τ)=(d−e)^2−2(a_0+b_0)τ+c_0²τ² .
It is positive for τ<0 since a_0,b_0>0. For 0≤τ≤5/8 its strict lower bound at the coarse endpoints, dropping the nonnegative quadratic, is
    (157/256)^2 − (2394/4096)(5/8) = (24649−23940)/65536 > 0.
For τ≥2 use the strict lower quadratic (24649−38304 τ+12996 τ²)/65536. At τ=2 its numerator is 24649−76608+51984=25, and its derivative numerator is −38304+25992τ≥13680>0 thereafter. Hence all six fixed singleton poles and the separate ρ contact event have two real distinct moving roots, and no mover-to-fixed scalar collision by the previous proof. In contrast, the repeat pole cannot have real roots: on its interval 9/8<τ<17/15 the strict upper bound
    (159/256)^2 − (2360/4096)(9/8) + (115/256)^2(17/15)^2
has numerator (25281−42480)·225+13225·289=−47750 over 65536·225. Thus μ_γ never vanishes on real scalar support.

As one explicit exact counterexample to scalar liveness, take t=−1/β_11<0. The mover roots are real and distinct, all eleven labelled quadrature sites are distinct, and the unique degree-eleven scalar quadrature has mass exactly zero at fixed raw11. The same conclusion holds at each other listed fixed-singleton pole for that singleton. This is only a scalar rule, not an actual RK tableau. At any one of these poles no other fixed suffix mass vanishes and no mover is at ρ. The unweighted ρ event has both mover masses and all fixed suffix masses live. Either of the two fixed forward contact masses could vanish only at its own affine event, if any; their values are not needed here and need not be assumed live for the original primitive identities, which only require the two contacts to be exact wherever weighted.

## Economical remaining partition

1. Six separate fixed-suffix dead parameters, with exactly one dead fixed suffix group each and no contact/collision. The factor of that mass was cleared in the live eliminant; its zero is not evidence of a true projective obstruction or feasibility.
2. One mover hitting the unweighted third contact ρ, not a fixed scalar collision and not a dead-weight event in the suffix. The live Hankel transport that divides by K does not directly apply there.
3. All other scalar-admissible finite parameters have live suffix groups, distinct scalar support and no K contact; the proved live-chart equations use weighted forward primitives only where present, so an optional zero weight at the origin or a does not create a new obstruction. The already proved invariant zero-release gate also has no division by any fixed-site weight. A full RK decision at the six dead-suffix and single ρ sites is not asserted by this classification.

No coefficient replay, tableau computation, support search or Lean run was used.