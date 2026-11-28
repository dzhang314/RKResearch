# Four fixed fifteen-stage ERK10 witnesses: residue-field coverage

The [fifteen-stage 3-adic tableau](../erk10-fifteen-q3/README.md) is defined over a degree-12 number field. Its normal closure and the three previously studied fixed witness fields give exact prime densities for this four-tableau family. These are **lower bounds** for the existence of arbitrary fifteen-stage methods over the stated fields, not nonexistence results at uncovered primes.

| Field at the rational prime (p) | Exact density | Percent |
| --- | ---: | ---: |
| (mathbb F_p) | (27459725363298054643/37872952896651264000) | 72.504843861 |
| (mathbb F_{p^2}) | (6199994122321/6242697216000) | 99.315951227 |
| (mathbb F_{p^3}) | (18736515212422303/22265110462464000) | 84.151907730 |
| (mathbb F_{p^4}) | (1) | 100 |

The corresponding three-witness densities were 67.810548911%, 97.947853682%, 76.948229426%, and 100%. Specified degree three need not cover a method whose least usable degree is two. For the four witnesses the exact distribution by **least** usable degree is computed separately in [the transcript](fourth-witness-exact-replay.txt). All density assertions ignore a finite bad set of primes, including nonintegral coefficients, polynomial or generator degenerations, ramification and nonunit defects. The real (14–15) and rational (14–16) intervals are unchanged.

## Normal group and the four-witness calculation

The new literal's outer cubic (U) has splitting group (S_3) and its head discriminant (H) depends only on the chosen outer root (R). Over the splitting field of (U), adjoin (sqrt{H(R_i)}) for its three roots. This embeds the normal group into (C_2wr S_3). At 29 the integral cubic has distinct roots (23,27,28); the three nonzero head discriminants are (19,23,23). Exactly one is nonsquare. Frobenius therefore lies over the identity in (S_3) and flips just one sign. Conjugating by lifts of the base permutations gives each of the other single sign flips, so the sign kernel is (C_2^3), and the normal group is the full degree-48 wreath product.

An embedding of the degree-12 field selects an ordered pair ((R,g)) of distinct outer roots and the sign over (R). For a base permutation (pi) and sign vector (epsilon), the action sends ((R,g,b)) to ((pi(R),pi(g),b+epsilon_R)) with addition modulo two. Out of the 48 permutations in this action, respectively (7,32,15,32,7,48) have a fixed embedding after raising to powers (1,dots,6). The criterion for residue degree (k) is exactly a fixed embedding for the (k)-th power. Outside the finite bad set, evaluating the literal under that embedding gives a tableau of the same exact order, and the row sums (at stages 5, 7, 14) recover the three generators. The fixed-tuple characterization does not assume every possible tableau comes from these fields.

The [three-witness result](THREE-WITNESSES.md) already gives a direct product of prior normal groups. The common quotient of that product with the new solvable group kills its alternating subgroups (A_9,A_{10}). It would therefore be a 2-group, and, if nontrivial, yield a common quadratic subfield. The two quadratic characters of each wreath product are the sign of the base permutation and the parity of its kernel sign changes, with square classes given by the base discriminant and the norm of the head or tail radicand. The old degree-four field contributes the quadratic square classes 3 and 7. The mod-prime tests in the transcript check rank eight of the resulting eight characters together, so there is no common quadratic subfield and the new normal closure is linearly disjoint from the prior compositum. Multiply the three-witness no-place probability by the fourth no-place probability (41/48,1/3,11/16,1/3) for the four specified degrees, then take the complement. The Chebotarev theorem identifies that group proportion with the prime density.

## New exact local placements

At 179 and 263 the old nonic and decic have no root and 7 is nonsquare. Neither prime is covered in degree one by the [three earlier fixed local witnesses](THREE-WITNESSES.md).

- **179:** (R=83, g=42, a=111) modulo 179 give a simple-root lift and an exact tableau over (mathbb Q_{179}). The order-eleven normalized bush defect is a 179-adic unit with residue 85 in this embedding. The minimum valuation among literal (A,mathbf b) coefficients is (-1) for this embedding, and all twelve local embeddings have at least one negative valuation. This literal therefore gives no claimed finite-ring witness there.
- **263:** (R=123, g=21, a=44) modulo 263 give a simple-root lift. All literal coefficient-coordinate denominators are units at 263, and the normalized order-eleven bush defect has residue 161, hence is a unit. This gives an integral (263)-adic tableau and compatible fifteen-stage methods of exact order ten modulo every (263^k), (kge1). They extend along the canonical map to every nonzero commutative ring of exact characteristic (263^k). This uses the verified exact rooted conditions on the number-field tableau, not approximate numerical checks.

The replay evaluates each rational tower entry after multiplying by its exact denominator's (p)-power, then performs Hensel substitution in a ring of residues of sufficient precision. This both proves integrality when the scaled numerator is divisible by that power and detects genuine negative valuations when it is not. Simple roots of the monic relations and the row-sum generator identities are checked separately.

## Replay

Run `python3 -B verify-fourth-witness.py` in this directory, with SymPy, and compare [the exact transcript](fourth-witness-exact-replay.txt). It recomputes the old modular square-class inputs from [their exact replay](verify-third-witness.py) and the new ones from the public literal. The [Lean arithmetic companion](../../lean/RKCert/ReviewedNative/ERK10FourthWitnessDensity.lean) checks the finite binary rank and embedding-action counts; Galois theory, Chebotarev, and local coefficient-ring transport are mathematical, not part of the Lean companion.
