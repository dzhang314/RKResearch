# Every prime at least 13: robust geometry and the final stage bound

**Theorem.** For every prime **`p≥13`**, there is a strict **15-stage** explicit Runge–Kutta tableau of **exact order ten** over its prime field `F_p`, over `Z_p` and `Q_p`, and over all `Z/p^k`. The same bound holds over every nonzero henselian local commutative ring of residue characteristic `p≥13`, and every nonzero commutative ring of finite positive characteristic all of whose prime factors are at least 13.

The proof is in three nonoverlapping pieces: [13 through 199](../erk10-fifteen-bounded-regular-lifts/README.md), a [gap-free 9,972-prime census from 211 through 104,935](../erk10-fifteen-gap-census/README.md), and the **unconditional `p≥104936`** argument below. This is a pointwise upper bound. It does not prove minimality, settle 11, exhibit a tableau over `Q`, or give one simultaneous tableau over the factorial localization. The coefficients can vary with the prime.

## 1. Only genuine irreducibility is required

Fix the [simpler line](../erk10-fifteen-cofinite-fixed-outer/README.md) `c=−2, d=−1/2, e=−1/1130, f=t−1/9`. Let `F(t,R)` be the primitive signed-minor cubic, `H=Ns²−4 Delta Np` the head radicand. Their bidegrees are `(2,3)` and `(12,10)`. Over characteristic zero the curve has genus 39. **We do not insist that its projective model have good reduction or that every branch remain simple.** Instead re-establish geometric integrality in characteristic `p`, and bound the genus of its own smooth projective normalization.

Write `F=alpha(R)t²+beta(R)t+gamma(R)`, `J=beta²−4 alpha gamma`, and `D=disc_R(F)`. Up to nonzero rational constants, denote the degree-26 odd-multiplicity factor of the resultant by `Q1`, its single degree-one multiplicity-six factor by `Q6`, and write `L(t)=F3(t)` for the degree-two cubic leading coefficient. The exact identity, up to the explicitly protected scalar, is

```
Res_R(F,H) = constant · Q1 · Q6^6 · L^12.
```

Over an algebraic closure of a field of odd characteristic, nonsquareness of a polynomial `P` is inexpensively testable with integer operations. At an integral shift `u` with `P(u)≠0`, a square must have the **uniquely determined** formal square-root series of `P(u+X)/P(u)` with constant 1. If `deg P≤2m`, the series must come from a polynomial of degree ≤m. Compute the first m coefficients recursively, and test all residual coefficients through 2m after squaring. Any nonzero residual rules out a square. Clear all involved scalars and take the gcd of these residual numerators, then the gcd of the possible-exception integers from ten different shifts. A passing prime has at least one usable shift and at least one nonzero residual. A rational-function square of a polynomial over an algebraically closed field would already be a polynomial square.

[robust.py](robust.py) does this for `J,D,Q1,Q1·D` (degrees 6,8,26,34) and protects all primitive polynomial scalings. It checks primitivity of the cubic in *both* variables by gcds of pairwise resultants of its coefficients, and checks its highest coefficients did not vanish identically. The exact combined possible-exception integer is

```
2^40 · 3^30 · 5^24 · 7^7 · 251^6 · 3371.
```

Consequently for every `p>3371`, the polynomial `F` is geometrically irreducible: as a quadratic in `t` its discriminant `J` is nonsquare in the rational function field in `R`; primitivity and Gauss's lemma give irreducibility in two variables, hence of the cubic over the geometric `t`-line. Its nonsquare discriminant `D` gives splitting field group `S3`. The sextic splitting extension over the first-root cubic field `K` is `K(sqrt(D))`; the normalization of the discriminant by the leading coefficient changes only a square.

The norm of `H` from `K` is `Res(F,H)/L^10`, whose square class over the geometric base is that of `Q1`. Neither it nor the product with `D` is a square by the explicit tests. If `H` became a square in `K(sqrt(D))`, then either `H` or `H·D` would be a square in `K` (compare the cross coefficient of a putative square). The second would have norm with square class `Q1·D^3 = Q1·D`; both alternatives are impossible. Hence the last quadratic is geometrically nonsplit. This proves the full degree-12 tower is geometrically integral in every stated characteristic, **even if branch divisors collide**. [Exact arithmetic](geometry.txt) and the [fully multiplied integer](geometry-guard.hex) are archived.

## 2. A uniform genus bound despite collisions

For `p>3371` the covers are tame. The binary cubic is étale away from the zeros of its homogeneous discriminant, a section of degree 8 on the base projective line. The primitivity tests exclude an entire vertical fibre there (and the degree-two family is nonzero at infinity). Thus there are at most eight geometric branch places for its sextic splitting cover. At each such place tame inertia is cyclic of order at most 3 in `S3`; its entire contribution to Riemann–Hurwitz is at most `6−6/3=4`. The sextic normalization therefore satisfies `2g6−2≤−12+8·4=20`, i.e. **g6≤11**.

Away from zeros of `Q6,L` and base infinity, all three first roots are integral and `H` has no poles. By the resultant/norm identity above, the **total** of its positive zero orders on the normalized cubic over these places is at most `deg Q1≤26`. This remains true for colliding roots: over algebraically closed constants the valuation of a norm is the sum of valuations in the normalizations, with residue degrees one, not an assumption of three distinct residue roots. Pulling to the sextic doubles the divisor degree, so at most 52 sextic points can have odd valuation there. At the remaining at most four base sites (one for `Q6`, two for `L`, and infinity), allow all six sextic points to branch, adding at most 24. The nonsplit final quadratic has at most 76 geometric branch points. Its normalization therefore satisfies

```
g ≤ 2·11−1+76/2 = 59.
```

This is not an assertion that genus 39 survives at every prime; 59 is the conservative uniform normalization bound used below.

## 3. Protect the physical tableau without enormous prime exceptions

The [full physical denominator ledger](../erk10-fifteen-cofinite-physical-bound/README.md) has 76 candidate polynomial factors in the raw clock variables. To ensure they and the bush are nonzero as functions mod `p`, evaluate them in the **entire** degree-12 reference tensors at five rational shifts `t=0,1,2,−1,3`. Each tensor is specified by computing the actual signed cubic, its quotient quadratic and the head Cramer quadratic. Include integers preserving the complete monic free fibre there: signed leading coefficient, discriminant, resultants of the cubic with both `Delta` and `H`, all rational coefficients and multiplication/coordinate denominators. A rational split place over the prime is **not** required.

For every atom and the ten-site bush, represent the specialized tensor in the twelve monomial basis elements, with common denominator. It remains **nonzero** over a prime field if its denominator is invertible and not all coordinate numerators vanish. Thus a sufficient integer for this one row is the product of its common denominator and the gcd of its coordinate numerators; one does not have to invert an unnecessarily large trace or norm. Lcm all row and scalar integers for each reference fibre, then take the gcd of the five resulting obstruction integers. Outside this gcd there exists at least one complete reference fibre on which all the data remain defined and individually nonzero. The finite free local monic presentation around that fibre injects into its integral generic field. Hence no relevant polynomial can vanish identically in the geometric function field.

[physical_common.py](physical_common.py) evaluates these computations over the rationals, not by random sampling. Its exact cumulative gcd has **only** the following factors:

```
2^199 · 3^273 · 5^104 · 7^13 · 13^9 · 17^2 · 29^9 · 47^7
· 61 · 97 · 113^77 · 251^20 · 1597.
```

The [transcript](common.txt), [exact integer](physical-common.hex) and [independent multiplication check](checked.txt) show that no large unresolved cofactor was discarded. In particular every `p>3371` passes both the genuine-geometric and physical tests. The earlier larger vertical integers were only sufficient for retaining an entire smooth branch pattern or a particular reference functional, not evidence of failure of the stage bound.

## 4. Rational points, boundary and lifts

All [fixed-line clock degree bounds](../erk10-fifteen-cofinite-fixed-outer/README.md#boundary-and-effective-prime-bounds) remain upper bounds on these normalizations. The tower still has degree 12; the map to the cubic first-root curve has degree 4; and a bidegree at most `(2,3)` gives each outer root pole degree ≤8. The Cramer numerators and denominator of bidegree ≤`(6,5)` bound the joint head-root poles by `6·12+5·8=112`. Input poles and final denominator-atom zeros therefore cost at most **66,004** geometric points. The nonzero normalized ten-site bush polynomial costs at most **140** zeros.

The cubic discriminant and radicand resultant together have at most `8+26+1+2=37` distinct finite sites even if they have repeated or common roots; remove their preimages and infinity for at most `38·12` points. This protects the leading cubic coefficient as well. Remove also the head pivot zeros at a cost ≤112; the inner denominator is an invertible fixed constant. The total boundary is at most **66,712**. All these are union bounds; collisions can only reduce the number of distinct sites removed.

For **every prime p≥104,936**, the smooth projective geometrically integral normalization has at least `p+1−118 sqrt(p)>66712` points by the Weil bound. A surviving rational point gives the actual tableau with all final denominators integral, a unit bush and simple distinct outer and head roots. The cubic signed minor and head pivot are units there. Lift the parameter to an integer, then lift the selected roots successively by Hensel on this **étale open**. Although some other points in the fibre may be singular or ramified, none of those points is being lifted. The regular final rational functions preserve all rooted identities by the integral [symbolic chart argument](../erk10-fifteen-cofinite-physical-bound/README.md#vertical-protection-and-lifting). Thus the analytic cover provides exact `Z_p` tableaux at every prime above the cutoff, not just some projective rational points or roots in extension fields.

Henselian local-base change on the simple-root opens works in the same way. At 13 the earlier integral algebraic construction belongs to the henselization of `Z_(13)` as explained in the [small-prime proof](../erk10-fifteen-bounded-regular-lifts/README.md#why-the-certificates-lift-to-all-exponents). For a finite positive characteristic with several allowed prime factors, combine all 15-by-15 coefficients and the common unit bush by CRT in `Z/n`, then base change. No homomorphism from the entire p-adic completion is required for an arbitrary henselian recipient.

## Verification and scope

Run `python3 -B robust.py`, `python3 -B physical_common.py`, and `python3 -B check.py` from this packet in the full research tree. The second accepts an alternate research directory for the original decoder. [RobustArithmetic.lean](RobustArithmetic.lean) checks **both entire integer products**, the boundary sum and the strict cutoff arithmetic in stock Lean [4.34.1](stock-4.34.1.txt), [4.35.0](stock-4.35.0.txt), [4.36.0](stock-4.36.0.txt), and [4.37.0-rc1](stock-4.37.0-rc1.txt). These are scalar formal receipts; the algebraic geometry and this all-prime theorem are mathematical proofs with exact code-supported arithmetic, not an end-to-end Lean formalization. The separate [universal 13-field rooted-order Lean proof](../erk10-fifteen-f13-core-cover/README.md) remains independently available.
