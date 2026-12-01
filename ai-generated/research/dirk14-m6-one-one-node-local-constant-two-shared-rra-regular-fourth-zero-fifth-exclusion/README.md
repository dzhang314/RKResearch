# Original real DIRK14 M6 (1,1), two shared roots: RRAR forbids a pure-zero fifth

**Exact scope.** In an original ordinary real lower triangular width-19 order-14 tableau, full E11 and M6 double gain, take the node-local constant-forward (1,1) [cleanless two-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=2. In either actual retained orientation let its first four heads be two genuine weighted regulars a,b, a first fixed proper mark z, then a new weighted regular fourth. Its fifth cannot be pure at numeric zero. The [marked fourth version](../dirk14-m6-one-one-node-local-constant-two-shared-rra-marked-fourth-zero-fifth-exclusion/README.md) is distinct. This proof retains the golden-ratio real fibre rather than deleting an actual initial ratio, and makes no unrestricted width claim.

## 1. Dynamic true pole using a,b and the fixed third mark

The [actual retained boundaries](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md) and [genuine compensated chronology](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md) keep fifteen actual head representatives, with the single duplicate kept at its earlier-forward representative. Actual inverse β is an ordinary signed class sum. After calibrating the actual first three in order a,b,z, scale clocks by the nonzero first regular a. Put

    r=b/a, g=−(r+1), G=rg, H=r²−4r+1, M=5r²−14r+5,
    ζ=z/a=G/H,                 s/a=(s/z)G/H,

where s is the other marked fixed label. The true weighted prefix ratios after dividing by a⁴ are φ=I[x(x−1)(x−r)] at 1,r,ζ. They are all nonzero; r,r−1,r+1,r−2,2r−1,H,M are nonzero by the [paid actual RRA first-three read](../dirk14-m6-one-one-node-local-constant-two-shared-rra-zero-fourth-exclusion/README.md). In particular the earliest two regulars are now **1,r**, and the actual third ζ is a mark. No regular model is imposed at ζ.

Write Ξ(t)=∏_d(t−d/z), over the four missing fixed roots d, with coefficients ξ_j. Use the polynomial variable x in the normalized actual clock, and set

    W(x)=Σ_{j=0}^4 ξ_j (Hx)^j G^(4−j),
    W₁=W(1),   W_r=Σ_{j=0}^4 ξ_j H^j g^(4−j),   W(r)=r⁴ W_r.

At a true r the missing monic quartic in the normalized coordinate is W/H⁴. Every earlier actual regular is off its poles and zeros. From the two original regular calibrations at 1,r (whose ratios are (2r−1)/12 and r³(2−r)/12) the true regular ratio is U/V with

    U=−(2r−1)(2−r) W/12,
    V=[(2−r)W₁(x−r)−r(2r−1)W_r(x−1)]/(r−1).

This is the standard two-value linear-denominator solve, after exact cancellation of r³ and r−1. The displayed V numerator vanishes at r=1 coefficientwise because at r=1 the two displayed W evaluations agree. In the actual guarded region V is proportional to x−θ with nonzero scalar and θ off the actual regulars. Neither an actual pole at a mark nor a signed class cancellation has been removed.

Let p₄=x(x−1)(x−r)(x−ζ), φ as above, and let ℓ be the genuinely paid affine interpolant of I(xp₃)/φ at the actual first three for p₃=x(x−1)(x−r). The [original fourth contact](../dirk14-m6-one-one-node-local-constant-two-shared-rra-marked-fourth-zero-fifth-exclusion/README.md) §1 before specializing its marked fourth applies to the true regular fourth m. In particular E₄(m,U(m)/V(m))=0, with

    E₄(x,u)=p₄[Iφ−u(x−ℓ)]+(u−φ)[Ip₄−u(ℓ−ζ)].

With F=5(2−r)(2r−1), Fℓ=r(r+1)−6(r−1)²x. Define the polynomial clock cofactor

    B(r,x)=H F V² E₄(x,U/V) /
             [(x−1)²(x−r)² r(r+1)(r−2)(2r−1)].

The two exact squared factors use only the actual calibrations 1,r and the corresponding simultaneous primitive bracket identities. There is no division by a presumed regular factor at ζ. The input is polynomial before division using H p₄ and Fℓ as above. Exact division by the remaining scalar product is checked in Q[r] for all fifteen quadratic coefficient forms of Ξ. This suffices because U,V are linear in five arbitrary coefficients of Ξ, the numerator is quadratic and the divisors are fixed independently of those coefficients; the five square evaluations and ten polarized evaluations span all its coefficients. The arithmetic also verifies degree≤18 in r and ≤6 in the clock. The true new weighted regular m differs from 1,r, so B(r,m)=0.

## 2. Exact resultant factors and the retained golden-ratio branch

Suppose actual fifth is pure numeric zero, so after its true initialized clean shear β=0 and R≠0. In the [original grade-only pure-fifth primitive](../dirk14-m6-one-one-node-local-constant-two-shared-rra-marked-fourth-zero-fifth-exclusion/README.md) §1, before inserting any marked fourth value, the genuine degree-five multiplier V₁ has V₁(0)=0. Its actual four previous calibrations and E₄(m,u)=0 yield the undivided clock quintic A(r,m)=0 with the same pinned integer coefficient vectors A_j(r). This projection required neither a nonzero unknown amplitude denominator nor a regular calibration at the mark. The degree bounds are deg_x A≤5 and deg_r A≤12.

Let Δ(r) be the padded (5,6) Sylvester determinant of A,B. A true common clock forces Δ(r)=0 and its degree is ≤6·12+5·18=162. The exact standard-library coefficient checks give the following lower bounds for valuations at the forbidden scalar guard factors, in ascending clock order. The determinant entry is the least total of any allowed term of the padded shifted-column matrix:

| Factor | A | B | Determinant minimum |
|---|---|---|---|
| r | 4,3,2,1,1,0 | 6,5,4,3,2,1,0 | 24 |
| r+1 | 2,1,0,1,0,1 | 8,5,4,3,0,1,0 | 8 |
| r−2 | 1,0,0,0,0,0 | 1,0,0,0,0,0,0 | 1 |
| 2r−1 | 1,0,0,0,0,0 | 1,0,0,0,0,0,0 | 1 |

These lower bounds are verified separately on every one of the fifteen universal B coefficient forms over Q[r], and the determinant minima by the full finite permutation minimum. Thus r²⁴(r+1)⁸(r−2)(2r−1) is an **exact characteristic-zero** divisor of Δ; actual r avoids its factors.

A further divisor J=r²−3r+1 is **not an assumed forbidden initial ratio**. The exact standard-library check proves that the two homogenized old-mark values H⁵ A(r,G/H) and H⁶ B(r,G/H) vanish modulo J in Q[r] (for B on each universal coefficient form), with H and J coprime. Hence evaluation at x=G/H in the ratio quotient ring by J forces the padded resultant determinant zero there, by the evaluation row having first coefficient one. Consequently J is also an exact divisor of Δ. J is coprime to the four preceding factors and to all initial guard factors. We use it in two separate cases:

* **J=0.** Both clock polynomials have the proved exact factor x−ζ over the actual field of this ratio. A new regular fourth cannot have the same numerical clock as the already observed fixed mark ζ. Thus it must be a common root of the exact clock cofactors after that division. In each of the 60 phases per complete prime, the cofactors have full degrees (4,5) and constant gcd, and the direct replay checks their full padded nine-column determinant. This reconstructs both real quadratic phases at every ordered z,s, with H and all fixed denominators nonzero. A true common new fourth would force this specialized characteristic-zero determinant zero, contrary to the residue unit. J=0 is therefore excluded without consulting or deleting a putative sixth.
* **J≠0.** The actual ratio must vanish on the exact quotient Δ/[r²⁴(r+1)⁸(r−2)(2r−1)J], of degree at most 126. Both complete primes give a full leading unit and no common guard factor or J factor for each assignment. No clock is inferred from an incomplete modular residue. These phases continue below.

The coefficient operations in, and divisions of, the padded resultants have integral coefficients at each checked place; s and z are nonzero proper fixed roots at those places, rational integration integers are units, and the ratio division uses polynomials with unit leading coefficients. The exact J branch and the full degree-126 alternative exhaust the characteristic-zero possibilities.

## 3. Real fourth/sixth lift away from J and exact independent checks

All retained ratio residues off J occur among the complete factors and verified extension moduli of the projected degree-126 quotient. All input weights and old-clock pole denominators are checked as units. Both original clock polynomials have full degree, and their residue gcd is linear. Thus the actual normalized fourth m really is integral and must reduce to that unique clock: it is a root of a specialized unit-leading clock polynomial. This is only a forced reduction of a possible original clock, not a claim of existence based on a modular root. The proof verifies the original true E₄ at this ratio and clock and the genuine cross-calibration using 1,r.

Now actually compute the true degree≤3 V₁ from the four genuine Ip₅/ρ reads, p₅=(x−m)p₄. A nonzero V₁(0) contradicts the supposed pure fifth. On a surviving pure read, the sixth cannot be a proper repeat of z because the other mark s is still unseen: the two actual marked intervals overlap by the [retained formal-cardinal argument](../dirk14-m6-one-one-node-local-constant-three-shared-three-three-exclusion/README.md) and the original menu. The pure-zero fifth is a genuine regular class in the chronology; it does not become an extra weighted datum. There is not another distinct pure zero retained class. The sixth is thus either the new first weighted s or a new weighted regular.

The [paid genuine pure-fifth commutator and sixth](../dirk14-m6-one-one-node-local-constant-two-shared-rra-marked-fourth-zero-fifth-exclusion/README.md) §2 use the degree-five and degree-six strips only. βp₅ vanishes through the actual four weighted rows and the actual pure fifth, and the five requisite R evaluations are nonzero at distinct clocks. The original commutator is identically zero and pays a zero diagonal at the next new weighted site. Therefore βp₅ and βx p₅ have actual zero advances at either sixth type. With V₂ the true quartic calibrated from I(xp₅)/ρ on the four and true V₂(0)=0, a new mark s/a requires the undivided determinant

    Ip₅(s/a)V₂(s/a)−I(xp₅)(s/a)V₁(s/a)=0.

There is no substitution of the regular ratio there. A regular sixth calls for both Ip₅−T V₁ and I(xp₅)−T V₂ to vanish at its actual clock. Clearing T's true denominator gives clock degrees at most seven and eight; the exact old common factor is x(x−1)(x−r)(x−m) from the actual pure zero and three old **regulars**, not the marked ζ. A genuine new regular requires a common root of the (3,4) cofactors.

At 202751 and 202987 the six fixed proper labels split simply. The full degree-162 padded projection is reconstructed by finite differences and ordinary/padded scalar resultants in standard mode, and by all-padded samples and independent Vandermonde solve in direct mode, with extra sample checks and coefficient digests. Each factor is rebuilt, and its exact extension modulus covers its conjugates by Frobenius. Per prime the independent replay verifies 60 complete golden-ratio true clock-cofactor cases and 3,780 other complete phases. Of the latter, 2,040 fail the true V₁(0) read and the other 1,740 reject each allowed sixth possibility. Direct mode independently calibrates the polynomials and checks the full seven-column regular-sixth determinant. A true later new regular would force the original determinant zero before any reduction of that sixth clock. Both complete primes contradict that or the forced marked scalar. The statement excludes only the regular-fourth pure-zero fifth branch of RRA.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Exact characteristic-zero factor checks use only the standard library; finite arithmetic uses python-flint. No native Lean theorem or global stage improvement is asserted.
