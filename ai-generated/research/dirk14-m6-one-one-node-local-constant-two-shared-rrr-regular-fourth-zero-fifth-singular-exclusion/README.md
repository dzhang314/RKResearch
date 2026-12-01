# Original real DIRK14 M6 (1,1), two shared roots: the singular regular-fourth pure-fifth fork is impossible

**Exact scope.** In an original ordinary real lower triangular width-19 order-14 tableau with full E11 and M6 double gain, take the node-local constant-forward (1,1) [cleanless two-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=2. In either actual retained orientation suppose its first four heads are genuine weighted regulars and its fifth is pure at numeric zero. In the true pure-fifth primitive relation u Q(m)=m² U(m) the singular fork Q(m)=0 is impossible. This does not assume or prove that every fourth satisfies Q(m)=0, and the nonsingular regular fourth and unrestricted width 19 remain separate.

## 1. Actual initial data and a division-free singular ratio condition

Use the [actual raw boundaries](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md) and [genuine two-sided low chronology](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md), keeping the single physical duplicate's earlier-forward representative. In the actual orientation the first three weighted clocks are a,b,z in that order, all regular. The genuine φ primitive ratios are paid before any scalar change, with signed inverse source β the true ordinary class sum. Scale by a≠0 and put

    r=b/a,  H=r²−4r+1,  G=−r(r+1),  ζ=G/H,
    M=5r²−14r+5,  p₃=x(x−1)(x−r),  φ=Ip₃.

The normalized clock values at the first three are 1,r,ζ. These are distinct and nonzero with φ nonzero on them, so r,r−1,r+1,r−2,2r−1,H,M are nonzero by the actual [third-primitive formula](../dirk14-m6-one-one-node-local-constant-three-shared-four-zero-exclusion/README.md). The fourth's true normalized weighted regular m is distinct from all three and from 0. No actual abscissa is required positive or increasing.

Use the [universal true pure-fifth derivation](../dirk14-m6-one-one-node-local-constant-two-shared-arr-marked-fourth-zero-fifth-exclusion/README.md) §1 before specializing its graded primitive to a marked fourth. With p₄=x(x−1)(x−r)(x−ζ), ℓ the true affine fit of I(xp₃)/φ and l=ℓ−ζ, the actual zero fifth forces V₁(0)=0 on the real earlier four-head cubic error. Write V₁ as in that proof, using the genuine earlier ratio u at m. Its true fourth calibration is u Q(m)=m² U(m), with the genuine clock cubics Q,U there. In the singular case Q(m)=0, actual m≠0 gives U(m)=0, and **no attempt is made to recover u by dividing by Q(m)**.

Put q=60r(r−2)(2r−1) H M Q and v=60r(r−2)(2r−1) H M U. This multiplier is actually nonzero. The stdlib exact primitive replay reconstructs both polynomials over Q(r)[x] and checks their integer coefficients in `primitive_coefficients.txt`; their clock degrees are at most 3 and ratio degrees at most 7 and 8. The full padded (3,3) determinant is exactly

    Res_x(q,v)=34560 r⁷(r+1)(r−2)³(2r−1)³ H M³ C₁ C_r C_ζ S,

where

    C₁=7r³−6r²+4r−1,
    C_r=r³−4r²+6r−7,
    C_ζ=(r²−3r+1)(7r²−22r+7),

and S is the explicit degree-twelve reciprocal factor in `ratio_factors.py`. The equation is an exact characteristic-zero integer polynomial identity: a six-by-six signed Bareiss determinant is checked against the product at 46 distinct integer parameters; the bound 3·7+3·8=45 proves equality without relying on any modular cancellation. Hence a true r lies in the guarded union of the last four factors only.

## 2. Exact earlier-clock singular fibres, and the remaining genuine fourth

The exact rational-polynomial replay verifies that both q,v at x=1 vanish modulo C₁; at x=r both vanish modulo C_r; and both homogenized evaluations at x=G/H vanish modulo C_ζ. Thus on each respective **characteristic-zero** ratio fibre there is an actual exact polynomial factor x−1, x−r, or x−ζ, respectively. Since the new actual regular fourth cannot equal that earlier clock, it must be a common zero of the exact remaining (2,2) clock cofactors. Their full degrees and independently padded determinant are checked at all 3+3+4 ratio phases. This does not discard a residue collision as if it were a real equality: the named common earlier clock and division are exact **before reducing** the ratio.

For the S factor, at every complete ratio phase q,v have full cubic leads and linear gcd, with the unique residue m distinct from 0,1,r,ζ. Therefore any true m is integral at that place (it solves the specialized unit-leading primitive cubic) and reduces to that actual residue. We do not assume that there is a characteristic-zero common primitive root merely from its residue. The original E₄ remains a necessary condition for such a regular m, independently of Q(m).

Let Λ be the unscaled monic missing quartic, with coefficients λ_j; there are two fixed but as yet unseen marks. From the [all-three-regular affine calibration](../dirk14-m6-one-one-node-local-constant-two-shared-rrr-marked-fourth-zero-fifth-exclusion/README.md) §1, the actual scale a satisfies Σλ_j k_j(r) a^j=0. Put w=a D_*, D_*=r(r+1); denote T₀=r²−r+1. After multiplication by the true nonzero (r+1)² this becomes the genuinely paid scale quartic

    Ψ(w)=12w⁴+(r+1)²[3λ₃w³+2T₀λ₂w²
          +3(r−1)²T₀λ₁w+k₀λ₀],
    k₀=(r−2)(r−1)²(2r−1)(r²+8r+1).

Write W(x)=Σ λ_j w^j D_*^(4−j) x^j, W₁=W(1) and W_r=Σ λ_j w^j(r+1)^(4−j); thus W(r)=r⁴W_r. The independently true first and second regular calibrations give the regular ratio at the new fourth with numerator/denominator

    U_n=−(2r−1)(2−r) W(m)/12,
    V_n=[(2−r)W₁(m−r)−r(2r−1)W_r(m−1)]/(r−1).

These follow from the two actual ratios φ(1),φ(r) and exact cancellation of r³ and r−1. No measured u is obtained by dividing by a possibly singular primitive polynomial. They give the following necessary **cleared original** E₄ polynomial in w:

    E=e₀ V_n²+e₁ U_n V_n+e₂ U_n²,
    e₀=(p₄ Iφ−φ I p₄)(m),
    e₁=[−p₄(x−ℓ)+I p₄+φ(ℓ−ζ)](m),
    e₂=ζ−ℓ(m).

This equation comes directly from the genuine degree-four first-active contrast, not the pure-fifth quintic obtained after multiplying by Q². Its degree in w is at most eight, since U_n,V_n each have degree at most four. The proof will contradict coprimality of Ψ and E before choosing any residue for w. Thus even a denominator that would become zero at a proposed scale residue is not silently divided away.

## 3. Independent complete guarded residue checks

At both 202751 and 202987 the fixed proper sextic splits simply. The four allowed ratio factors have respectively full degrees 3,3,4,12 and unit leading coefficients, pairwise coprime and off the initial guards and both genuine primitive clock leads at every residue. Factoring each with multiplicity and using its exact residue field covers all conjugate phases. Putative actual ratio roots are integral at a complete place by these full leads. Each of the ten earlier-clock phases has the nonzero determinant of its two exactly divided clock cofactors. In the remaining twelve phases the unique actual fourth-clock residue is guarded and each of the fifteen unordered fixed mark pairs is included, for 180 true remaining (4,8) tested pairs. Ψ and E have their full respective degrees four and eight with constant gcd. Direct mode independently computes the full padded 4-column and 12-column determinants, not just the gcd of reduced polynomials.

For a true original singular fourth, the earlier factor cases would force one of the earlier-clock determinants zero, or the S case would force the original Ψ,E determinant zero. In the latter case the actual ratio and fourth specialize as proved above, but there is no need to reduce the scale w or the unknown later row. Both necessary zero conditions contradict their checked residues. Fixed arithmetic and all used integration/true-factor denominators are units at the complete places, without an individual raw sign assumption. This proves only the singular Q(m)=0 part of the genuine regular-fourth pure-fifth RRR fork.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Exact standard-library primitive and integer resultant identity, plus finite FLINT replay with independent padded determinants. No native Lean theorem or unrestricted bound is asserted.
