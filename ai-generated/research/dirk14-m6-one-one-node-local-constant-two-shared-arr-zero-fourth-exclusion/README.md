# Original real DIRK14 M6 (1,1), two shared roots: no pure zero fourth in ARR

**Exact scope.** In the original real ordinary lower triangular width-19 order-14 tableau, full E11 and M6 double gain, take the node-local constant-forward (1,1) [cleanless two-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=2. In either actual retained orientation beginning with a mark and then two regulars (ARR), the fourth cannot be a pure head at numeric zero. A true newly measured marked fourth and a true weighted regular fourth are separate. This theorem does not assume that two marks have already appeared.

Use the [actual retained boundary](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md) and the [genuine two-sided low chronology](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md). The first three actual distinct nonzero weighted clocks are b,a,z in that order, where b is the first fixed proper mark and a,z are genuine head regulars. Let s be the other fixed proper mark, distinct from b. The unique raw duplicate keeps its earlier-forward representative, and the true inverse β is an ordinary signed **class sum**, not a fixed Lobatto mass. The two actual mark intervals overlap by the [original cleanless menu](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md) and the [retained-class cross-cardinal argument](../dirk14-m6-one-one-node-local-constant-three-shared-three-three-exclusion/README.md) §1: on the actual retained classes the same E6→E7 advance between their formal lifts is valid, since both live in the true class space. Thus b cannot have its second amplitude before the first observation of s. In particular no proper repeat is possible as the fourth or as the fifth if the fourth was pure zero.

The [true third relation](../dirk14-m6-one-one-node-local-constant-three-shared-four-zero-exclusion/README.md) is applied to the actual order first, then use pair symmetry of p₃=x(x−a)(x−b), φ=Ip₃, p₄=(x−z)p₃ and ℓ fitting I(xp₃)/φ at those three. This changes no physical taps. With r=a/b, H=r²−4r+1, the actual z is −br(r+1)/H, and true ρ=R/β=φ at all three. If the fourth were pure at zero, βp₄ would still vanish through it. Its true error R(z−ℓ) then forces ℓ(0)=z, equivalent to 3r²−7r+3=0 under the actual nonzero factors. This follows from ℓ(0)=ab(a+b)/[5(2b−a)(2a−b)] and the true z equation. Also l=ℓ−z is now a nonzero multiple of x, since the genuine slope is −6(a−b)²/[5(2b−a)(2a−b)]. The same-clock shear retains the nonzero R at the pure fourth while β becomes zero.

The fifth after that putative pure fourth is either the new weighted mark s or a new nonzero weighted regular. There is not a second distinct numeric-zero regular class and the early repeat b is forbidden by the actual interval cut above. The genuine commutator on βp₄ lies in R·P3: degree-four error R·P1, its clock/advance, and the degree-five primitive errors are paid in the original compensated strips. Its modeled terms cancel by xI−Ix=I². It vanishes through the three earlier weighted heads and the pure zero, all four at distinct clocks with nonzero R. Hence it vanishes identically. At the actual first input on the candidate weighted fifth, this commutator reads minus its diagonal squared times that nonzero input, so the weighted fifth diagonal is zero. Both true advances of βp₄ and β x p₄ therefore vanish there. The true error multipliers are −R l and −R V respectively, with V degree≤3 calibrated by I(xp₄)/φ at the three actual weighted heads and V(0)=0 from the real pure fourth. Consequently for new clock t and actual weighted ratio u,

    I p₄(t)=u l(t),    I(xp₄)(t)=u V(t).

If t=s the fixed proper mark, eliminate u by the necessary product identity I(xp₄)(s)l(s)−I p₄(s)V(s)=0; l(s)≠0 and no regular ratio at that mark has been used.

If t is regular, the genuine two known regulars a,z pay the affine pole without any later clock: with Λ the monic missing quartic, F=φ(a)Λ(z), G=φ(z)Λ(a),

    F(a−θ)=G(z−θ),       θ=(Gz−Fa)/(G−F).

Both F,G are nonzero and G−F=0 would imply a=z, impossible. The reference T(t)=φ(a)(a−θ)Λ(t)/[(t−θ)Λ(a)] equals the actual ratio on regulars. At neither of a,z does the true pole denominator vanish. Clear that denominator in the two tests. Their respective degrees are at most six and seven; the common old factor x(x−a)(x−z) is exact through pure0 and their two distinct **regular** calibrations. The actual fifth clock is neither of these old regulars nor numeric zero. Thus the degree≤3 and ≤4 remaining polynomials must share that root. This argument uses no artificial fifth equation at the true mark b or at the later unmeasured mark's second amplitude.

The replay reconstructs the six simple fixed roots and a verified quadratic field at each of 1237, 202751 and 202987. Both roots of 3r²−7r+3 are reconstructed with multiplicity, and all thirty ordered pairs b,s and true actual denominator checks enter. Each prime has 60 branches: the actual new-mark scalar is nonzero; the two regular cofactors keep their full degrees and have constant gcd. Direct mode checks divided-difference calibration, independent denominator clearing at the mark, and the full padded seven-column regular determinant. The actual r is integral at a place over one such prime by its unit-leading quadratic, and all later denominators are checked. Thus both contacts contradict the exact characteristic-zero equations. No unmeasured fifth clock or individual raw weight is assumed integral.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Python with python-flint; no native Lean theorem or unrestricted bound change.
