# Original real DIRK14 M6 (1,1), two shared roots: no pure-zero fourth in RRA

**Exact scope.** In an original real ordinary lower triangular width-19 order-14 tableau, full E11 and M6 double gain, take the node-local constant-forward (1,1) [cleanless two-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=2. In either true retained orientation assume actual first, second heads are regulars a,b, then the actual third is the first marked label z (RRA). The fourth cannot be a pure head at numeric zero. A true new weighted fourth in RRA and the RRR chronology are separate. The result does not assume increasing or positive actual regular abscissae and gives no unrestricted width bound.

## 1. The true **third mark** fixes the early scale on a pure-zero fourth

Use the [actual retained boundaries](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md) and [two-sided low chronology](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md). The retained fifteen true head positions appear in the chronological original order, with the only raw duplicate keeping its earlier-forward representative. Actual weighted inverse scalar β is a signed ordinary class sum, not the fixed positive rule weight. The actual prior low proof pays δ₃=0 and one observed head normalization, so all three actual ratios R/β equal φ=I p₃ for p₃=x(x−a)(x−b). The genuine affine ℓ interpolates I(xp₃)/φ at a,b,z. Here a,b are both genuinely regular, whereas z is a **fixed proper mark**. Write s for the unseen other mark.

Set r=b/a, H=r²−4r+1 and G=−r(r+1). The actual third equation z(a²+b²−4ab)+ab(a+b)=0 pays z=aG/H. The true a,b,z are distinct and nonzero with nonzero ratios; in particular H and G are nonzero and r≠1,2,1/2. This determines a=zH/G and b=ra, quite differently from the earlier ARR calibration.

Put p₄=(x−z)p₃. At a putative pure zero fourth, causality on βp₄ makes the true affine error R(z−ℓ) zero on that fourth, where R≠0 and β=0 after the actual origin shear. Thus ℓ(0)=z. With F=(2b−a)(2a−b), the [actual affine formulas](../dirk14-m6-one-one-node-local-constant-three-shared-four-zero-exclusion/README.md) §1 give ℓ(0)=ab(a+b)/(5F), ℓ′=−6(a−b)²/(5F); all denominators and a+b are nonzero at the actual first three. Combining with the true third equation gives

    3r²−7r+3=0,    l=ℓ−z=ℓ′x with ℓ′≠0.

The two roots of this actual quadratic are kept; the procedure does not interchange the two chronological regular rows. It uses their paid first-pair primitive only after the true third pay.

## 2. The real fifth has two possible genuine types and two actual primitive contacts

The two actual marked intervals overlap by the menu and the [retained formal-cardinal argument](../dirk14-m6-one-one-node-local-constant-three-shared-three-three-exclusion/README.md) §1. Since s is unseen, the fifth cannot be a proper repeat of z. No further distinct head at the same numeric regular zero is available. It is therefore the first weighted s or a new nonzero weighted regular. Even if the ordinary numerical pool of a marked clock cancels, its first weighted class genuinely has nonzero ratio.

The [pure-fourth commutator payment](../dirk14-m6-one-one-node-local-constant-two-shared-arr-zero-fourth-exclusion/README.md) uses only the real degree-four input βp₄, the true error R·P3 of its actual commutator C T−T C−T², and the four prior distinct R-live clocks 0,a,b,z. It is valid with the present measured first three, not with a substituted regular at z. Lower triangularity makes the commutator vanish through those four, so the genuine multiplier is zero. At the actual next weighted fifth it gives minus its actual diagonal squared times the nonzero input, forcing the fifth diagonal zero. The true advances of βp₄ and βx p₄ therefore vanish there. Put P=I p₄ and Q=I(xp₄), and let V have degree≤3 with V(0)=0 and V(t)=Q(t)/φ(t) at the three genuine earlier weighted heads. These are the actual affine and cubic error calibrations, with no higher-degree primitive used. For the real fifth clock t with measured ratio u,

    P(t)=u l(t),      Q(t)=u V(t).

If t=s, eliminate u by Q(s) l(s)−P(s) V(s)=0, with l(s) nonzero. Nobody evaluated a fabricated regular profile at either fixed marked label.

If t is regular, the two genuine regular ratio calibrations are at **a,b**, not at the marked z. Let Λ be the monic quartic of the missing fixed roots. Put A=φ(a)Λ(b), B=φ(b)Λ(a) for the two nonzero comparisons, giving the true pole and regular ratio

    θ=(B b−A a)/(B−A),
    T(x)=φ(a)(a−θ) Λ(x)/[Λ(a)(x−θ)].

Here B−A cannot vanish by the exact cross equation and a≠b. The actual pole is off the two actual regulars, but may be at either mark. Use the true regular ratio at t to clear both fifth contacts. Their degrees before division are at most six and seven, and both have the exact factor **x(x−a)(x−b)** by the true two regular calibrations and the actual pure initialization. Thus degree≤3 and ≤4 cofactors would share the same new real weighted clock t, without any regular-factor assumption at z.

## 3. Complete exact residue phases and independently padded fifth tests

At each of 1237, 202751 and 202987 the fixed D splits into six distinct nonzero proper roots, with two quadratic residue branches for every ordered z,s. The replay reconstructs the checked quadratic field and both r roots with multiplicities, and guards the actual distinct old clocks, their genuine ratios, the scale a=zH/G, the independently calibrated true pole and all denominators. Every new-mark scalar is nonzero and the genuine two regular cofactors have full degrees (3,4) and constant gcd, across all 60 actual phases at each prime. Direct mode also checks the marked equation without denominator clearing, divided-difference interpolation and the full seven-column padded regular determinant.

The actual ratio r is integral at a place above one of the tested primes by its unit-leading quadratic, after the fixed proper labels split simply. No selected residue phase is skipped. For a genuine regular fifth its determinant is already zero in the original coefficient field before any further clock is reduced, contrary to the checked nonzero residue. This is a pure-fourth exclusion only, with the actual RRA first-two regularity and third-mark premises.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Exact finite arithmetic uses python-flint. No native Lean theorem is asserted.
