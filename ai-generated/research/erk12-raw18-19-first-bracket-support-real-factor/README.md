# The first positive raw18/19 bracket passes exact scalar support

**Scope.** The accepted projected resultant cover has exactly one simple zero in 2047<t<4095. This note pays the scalar support and positive-repeat half-split guards on that entire bracket, and shows that its common projective factor is real. It does not obtain a sign for the square read S_0, isolate the remaining positive tail, fill any strict suffix tap, or give a tableau.

Let d=c18, e=c19, γ=c16=c17, a=1/4, ρ=1/2. As in the pinned symmetric reduction, N_t=P L_t with the same nine fixed sites in P, L_t=(X−d)(X−e)+t(CX−V), and A=V−Ce, B=V−Cd, AB>0. Use q=65536, τ=t/q, c̃=−q C, ṽ=−q V. The exact 768-bit archived endpoint prefixes imply the following strict bounds (each pair is divided by the denominator in the table):
    d:(229,230)/256, e:(71,72)/256, γ:(200,201)/256;
    c10:(106,107)/256, c11:(20,21)/256, c12:(222,223)/256,
    c13=1, c14:(147,148)/256, c15:(18,19)/256;
    −q A:(72,73)/256, −q B:(28,29)/4096,
    c̃:(114,115)/256, ṽ:(104,105)/256.
The signed C,V,A,B prefixes come from the directed coefficient receipt, and the clock prefixes from the older exact grouped receipt. The root-independent estimates below only use these coarse rational inequalities, not approximate clock values.

## No collision, all masses live, repeat mass positive on the proven bracket

For 0<t≤4095, τ<1/16 and L_t(X)=(X−d)(X−e)+τ(ṽ−c̃ X). Both L_t(e) and L_t(d) are positive: ṽ−c̃ d>(104·256−115·230)/256²>0, and e<d. At c10 the old negative magnitude exceeds (229−107)(106−72)/256², whereas the added term is strictly less than (1/16)(7/16)=7/256. At c12 the old negative magnitude exceeds (229−223)(222−72)/256², while the added term is strictly less than (1/16)(7/16)(1−13/16)=21/4096: use c̃>7/16, ṽ<7/16, and c12>13/16. Therefore the two real roots of the quadratic lie separately in (e,c10) and (c12,d). The original label bounds and fixed contacts show neither gap contains a fixed site or ρ. In particular this is a consequence of the actual L_t, not a presupposed bound on RK clocks. The two assignments to physical raws have the same support guards; neither possible raw19 clock is one.

For any fixed site z, put g_z(t)=∫N_t/(X−z). The fixed-site identities of the symmetric proof give the exact affine mass drift
    L_0(z) g'_z − (Cz−V)g_z(0)=AB,
    λ_z(t)=λ_z(0)+tAB/[N'_0(z)L_t(z)] .
No formula here divides by an individual zero weight. The original origin and midpoint weights are positive; the original repeat mass is positive. At the origin N'_0(0)>0 by the ten strictly positive old other abscissae and L_t(0)>0 by the two just located roots. At γ, N'_0(γ)=γ(γ−a)Ω'_0(γ)<0 by the pinned old derivative sign and L_t(γ)<0 since c10<γ<c12. Thus the origin and repeat weights both increase.

For the midpoint a, ṽ−c̃ a>0, so L_t(a)≥L_0(a)>0. The following strict product bound follows by matching the ten old differences to their displayed intervals and including the two factors of L_0(a) once more:
    |N'_0(a)| L_0(a)
      > (1/4)(1/6)^2(5/32)(1/40)^2(1/2)(5/8)^2(3/5)(5/16)(3/4)
      > 2^−26 .
In order, the factors respectively bound a−0; a−c11,a−c15; c10−a; e−a twice; γ−a; d−a twice; c12−a; c14−a; and 1−a. Also tAB<2^12/(3·128·2^32)=1/(3·2^27), from −q A<1/3 and −q B<1/128. Hence the midpoint weight changes in magnitude by less than 1/6. The old raw-9 output coefficient is >1/5: in the pinned literal coefficient enclosure both endpoint numerators begin 17159016 and both denominators begin 70600348, all 219 decimal digits, so already 17159016/70600349>1/5. This coefficient is unchanged by the old fold and is the weight at a. Its new mass is therefore >1/30.

At the six fixed suffix singletons (raws 10–15), the archived normalized fixed-factor slopes β=g'_z/g_z(0) are positive at raws 11,15. At 10,12,13,14 the negative endpoint magnitude is strictly below 2^−12 (the largest signed endpoint digit lengths are at most 189 hexadecimal magnitude digits, scaled by 2^−768, i.e. below 16^189/16^192). Hence 1+βt>0 for t≤4095 and their g_z(t) cannot vanish. Both moving numerators are nonzero by g_r g_s=AB. Distinct support makes their derivatives, and every other live site's derivative, nonzero. This pays all eleven scalar masses, the needed six K-contact guards (indeed all suffix K guards), and η=λ_γ(t)/4>0 at the selected half split. In particular support and positivity cannot exclude the actual first projected root; no assertion is made on the tail.

## Simple projected root implies one real projective factor

Let M(t) be the homogeneous 5×5 coefficient map for the archived cleared Q# and H#. At the certified simple real zero t0 of its determinant, rank M(t0)=4: rank≤3 would make every cofactor zero, forcing determinant derivative zero. Neither input form is identically zero there (that would give rank at most three). For nonzero homogeneous binary forms of degrees two and three, the kernel dimension of this map equals their gcd degree: writing the coprime quotients of the two forms, a relation is their opposite pair multiplied by a homogeneous form of degree gcd-degree minus one. Thus the common factor has degree one. Because all coefficients at t0 are real, the unique complex projective common point p is fixed by conjugation and is real.

A nonzero adjugate row is proportional to (p0^4,p0^3p1,p0²p1²,p0p1³,p1^4), since evaluation at that common point spans the left null line. Read p1/p0 from coordinates (1,0) if the coordinate-0 denominator separates, or p0/p1 from (3,4) if the coordinate-4 denominator separates (zero-based indices). The latter normalization includes p0=0, the projective point at infinity. A ratio whose interval includes zero need not distinguish exact infinity from a nearby point; either is covered for a homogeneous square sign. No claim of a specific numerical p interval is made here.

## Candidate-specific S_0 test, no mover radicals

Let F0=(X−γ)U, the monic degree-seven polynomial on the seven fixed suffix groups Z∪{γ}, with Z=raws10–15. For p=p0+p1X,
    S_0(p)=Σ_{all suffix x} x(x−a)p(x)^2/[g_x Ω'_t(x)]
          =(AB)^−1 Σ_{z∈Z∪{γ}} [z(z−a)p(z)^2/F0'(z)] g'_z(t)/g_z(t).
To see the second equality use the proper partial fractions of (V−CX) X(X−a)p(X)^2/F0(X) (numerator degree ≤5), the same signed mover read Σ 1/((x−z)L'_t(x))=−1/L_t(z), and the same fixed mass cancellation already proved. The only new normalized slope beyond the six in the coefficient receipt is β_γ=g'_γ/g_γ(0), obtained from the exact signed divided differences (or the drift identity). No refitted moving root needs evaluating.

One held exact-sign check can narrow the sole archived bracket using just R's 15 coefficient enclosures in v=1/(1+t)∈(1/4096,1/2048). Feed the stable scaled forms v^4 Q#((1−v)/v) and v H#((1−v)/v) to the same coefficient matrix and test at most five adjugate rows for one separated ratio. At the true root row scalings preserve the evaluation line. To read S_0 sign use the finite sum above with each β_z/[v+β_z(1−v)], keeping the positive common factor v/(AB) outside. An S_0>0 certificate excludes the bracketed nonzero first-size-six release in the selected positive-repeat split; S_0≤0 only permits the real contrast and is not a tableau. Any unseparated ratio or sign stays open. No computation or isolation run was used in this proof.
