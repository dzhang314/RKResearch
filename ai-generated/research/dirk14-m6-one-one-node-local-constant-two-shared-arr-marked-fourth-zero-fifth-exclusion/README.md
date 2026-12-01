# Original real DIRK14 M6 (1,1), two shared roots: after ARR and the new mark, no pure-zero fifth

**Exact scope.** In an original ordinary real lower triangular width-19 order-14 tableau, full E11 and M6 double gain, take the node-local constant-forward (1,1) [cleanless shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=2. In either actual retained bank assume its first four heads are the first marked b, two genuine regular heads a,z in that **physical** order, then the first weighted head of the other mark s (ARRA). Its fifth cannot be a pure head at numerical zero. This does not exclude a pure-zero fifth after a new **regular** fourth, or a weighted fifth. There is no assumed numeric monotonicity of the clocks.

## 1. Actual fourth primitive and pure fifth

The [actual retained boundaries](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md) and [genuine compensated banks](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md) keep fifteen head representatives, raw 3 through 17, with the only raw duplicate keeping its earlier-forward representative. The inverse actual scalar weight β is a signed ordinary class sum, not a fixed positive quadrature weight. Normalize the genuine head R so that R/β equals the true cubic primitive at the first three weighted rows. Only after applying the first-three causal results in the order b,a,z, use the symmetric polynomials of the first two clocks. Scale clocks by b≠0. In the remaining formulas the first marked clock is 1, a=r, z=G/H, and the actual fourth marked clock m=s/b, where r is the unscaled a/b and

    H=r²−4r+1,   G=−r(r+1),   M=5r²−14r+5.

The normalized head ratios are the original normalized ratios divided by b⁴; the choice changes no physical row or tap. Integration from the chosen bank's origin is I, and in this scale put

    p₃=x(x−r)(x−1),  φ=I p₃,
    h₃=(x−r)(x−1)(x−z),  p₄=x h₃,
    g=I p₄,  h=I(xp₄),  h₂=I(x²p₄).

The actual affine ℓ equals I(xp₃)/φ at r,1,z, and l=ℓ−z. The first three actual ratios are φ at all three, including r,z which are genuinely **regular**. Those three are distinct nonzero and their φ is nonzero. The equations for H,z imply r≠0,1,−1 and H≠0 (if H=0, G=0 is impossible); the three nonzero true φ values further require r−2, 2r−1 and M to be nonzero. In detail

    φ(r)=r³(2−r)/12,  φ(1)=(2r−1)/12,
    φ(z)/φ(r)=−(r+1)²(2r−1)M/H⁴.

No value of regular profile at either mark is substituted. The actual weighted fourth has a priori its own nonzero ratio u, which need not agree with that profile; the pole may be at a marked label.

The genuine scalar [fourth contact](../dirk14-m6-one-one-node-local-constant-two-shared-aar-weighted-fourth/README.md) is applied **before** that theorem's side-specific regular specialization. On an actual weighted fourth, the prior degree-three and degree-four primitive/commutator identities pay

    E₄(m,u)=0,  E₄(x,u)=e₀(x)+e₁(x)u+e₂(x)u²,
    e₀=p₄ Iφ−φ g,  e₁=−p₄(x−ℓ)+g+φ l,  e₂=−l.

Suppose actual fifth is pure at numeric zero (same-clock shear against the initialized clean). Its R is nonzero and its β is zero after the shear. The actual input βp₅ for p₅=(x−m)p₄ then vanishes through the entire prefix. The [paid grade-five error](../dirk14-m6-one-one-node-local-constant-three-shared-two-two-exclusion/README.md) is −R V₁ with V₁ of degree≤3 calibrated by the actual prior weighted seats. At fifth, causality and R≠0 force V₁(0)=0. Let A₂ interpolate h/φ at r,1,z. At these three heads g/φ=l, so the true V₁ is

    V₁(x)=A₂(x)−m l(x)−[A₂(0)−m l(0)] h₃(x)/h₃(0).

Define the temporary polynomials Q,U by

    x Q=A₂−x l−[A₂(0)−x l(0)] h₃/h₃(0),
    x³ U=h−x g.

At the measured fourth ratio the genuine calibration is u Q(m)=m² U(m), even at Q(m)=0. Consequently the undivided M₀=e₀ Q²+e₁ x²UQ+e₂ x⁴U² vanishes at m, by multiplying E₄ by Q² and using that calibration. As in the [original grade-only quintic derivation](../dirk14-m6-one-one-node-local-constant-two-shared-aar-zero-fifth-exclusion/README.md) §1, M₀ has the exact x³ h₃² divisor: anchored powers give x³; at each old clock t all terms in both brackets and the two multipliers of

    M₀=p₄[Iφ Q²−x²UQ(x−ℓ)]+(x²U−φQ)[g Q−x²U l]

vanish in the corresponding product. Here Q(t)φ(t)=t²U(t), Iφ(t)=(t−ℓ(t))φ(t), and g(t)=l(t)φ(t). The quotient is a clock quintic of degree at most five and vanishes at the true m, which is distinct from 0,r,1,z.

The exact rational coefficient replay computes this quotient in standard-library Q(r)[x], using genuine interpolants. Multiplication by

    6000 r²(r−2)²(2r−1)² H M²

clears every coefficient as recorded in coefficients.txt. This factor is nonzero at the actual r; it is not removed using modular evidence. In this branch m is the known fixed root ratio s/b, so the coefficient vectors in ascending clock order give a true univariate polynomial E(r) of degree≤12 requiring E(r)=0. Both leading units and every root/denominator are checked **before** dividing to get u=m²U(m)/Q(m). Thus a singular early amplitude or infinite r is not lost by the elimination.

## 2. The actual sixth: both proper repeats and two true weighted contacts

Both marked labels have appeared. The pure numeric-zero fifth is itself a genuine regular class, so there are three earlier regular classes despite only two earlier **weighted** regulars. The formal-cardinal count does not exclude a proper sixth; its two actual possibilities must be checked.

A sixth at either earlier mark is pure after same-clock shearing, with genuine R≠0. Since βp₅ continues to vanish there it would force the same V₁ to vanish at the repeated mark. This is tested in the complete replay below. A duplicate of an already identical class is not a retained new head. A second distinct numeric-zero regular cannot exist, so the remaining sixth is a new nonzero weighted regular, with a clock t distinct from 0,r,z and from the two marks.

On the latter branch use the actual [signed Gram flags](../dirk14-m6-one-one-node-local-constant-gram-clean-exits/README.md), the [primitive Fubini lift](../dirk14-m6-one-one-node-local-constant-shared-formal-cardinal-regular-budget/README.md) §2, and the original pure-fifth commutator of the pinned grade-only derivation §2. The true commutator K=C T_bank−T_bank C−T_bank² on βp₅ lies in R·P4. It only uses the true degree-five scalar error in R·P3, its actual clock and grade-six advance, and the genuine degree-six primitive strips; its scalar terms cancel by xI−Ix=I². The input vanishes through the actual first five. The five distinct R-nonzero clocks 0,r,1,z,m force the degree≤4 multiplier to vanish identically. At the next actual weighted t, the first active input is nonzero; the true commutator is diagonally minus the diagonal squared times that input, so the true diagonal is zero. Both βp₅ and βxp₅ therefore advance to zero there.

The true degree-six error multiplier V₂ interpolates I(xp₅)/φ at r,1,z, I(xp₅)/u at m, and 0 at the **actual pure** fifth; this uses no separate sixth or higher grade refund. At the actual regular sixth the necessary contacts are Ip₅(t)=T(t)V₁(t) and I(xp₅)(t)=T(t)V₂(t). In this notation T is the regular scalar ratio, not the triangular matrix.

The genuine regular ratio is now already determined on r and z. With Λ the monic missing quartic in the normalized clock and θ the normalized true affine pole, put F=φ(r)Λ(z), B=φ(z)Λ(r). Cross-multiplication at the two actual regulars gives

    θ=(B z−F r)/(B−F),
    T(x)=φ(r)(r−θ)Λ(x)/[(x−θ)Λ(r)].

Here F,B are nonzero, and if B−F were zero, the same cross-multiplication would force r=z. The true pole is off both r and z, and may coincide with either mark; the actual fourth u was not read using T(m). After clearing the true denominator, both contact polynomials have the exact old factor x(x−r)(x−z) by the independent actual calibrations. They have degrees at most seven and eight before division, hence the new sixth must be a joint root of the resulting degree≤4 and ≤5 cofactors.

## 3. Finite phases, guard lift, and independent checks

At 202751 and 202987 the fixed degree-six D/429 is monic and splits into six distinct, nonzero proper residues. All 30 ordered b,s are enumerated. Each E(r) has full degree twelve and unit leading coefficient. Factorization is reconstructed with multiplicities; for every irreducible degree n all its roots occur in the checked field of degree n, using the exact least Frobenius period and verifying each count. Thus all 360 phases per prime enter. All previously stated denominator units, genuine early noncollisions, and Q(m),U(m) are checked over every phase. Both V₁(1) and V₁(m) are nonzero at every phase, giving 720 separate proper-sixth rejects per prime. For each weighted sixth the two cofactors are full (4,5) and coprime. Direct mode additionally checks the nine-column padded Sylvester determinant, Newton interpolation, and reconstruction of the entire specialized clock quintic. The separate exact stdlib coefficient checker is run in both modes.

At a place over either prime, the fixed roots are integral with simple distinct residues and E has unit leading coefficient, making the actual early r integral in its algebraic extension. All residue phases of those true coefficients are represented. Nonvanishing of the audited denominators authorizes all subsequent reads. An actual proper repeat would make one of the checked values zero, and an actual regular sixth would force a characteristic-zero padded determinant zero before reducing its clock, regardless of its integrality. This only excludes the true marked-fourth/pure-zero-fifth fork. It is not a broader ARR or width-19 stage conclusion.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Python stdlib for exact rational coefficients, plus FLINT for the finite-field phase replays. No native Lean theorem is asserted.
