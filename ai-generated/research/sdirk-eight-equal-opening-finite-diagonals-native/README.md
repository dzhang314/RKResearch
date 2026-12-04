# Lean certificate for a finite set of equal-opening diagonals

Let $(A,\mathbf b)$ be a strict SDIRK tableau over a characteristic-zero field: $A$ is lower triangular and every diagonal entry equals the same nonzero $g$. Suppose the tableau has order at least eight and has at most ten stages. The theorem concerns the chart with a genuine nine-edge path ending at a nonzero output weight, a nonzero quadratic stage defect at every stage, and equal ordinary and reflected normalized opening ratios.

**Result.** There is one finite set of diagonals for this entire chart over each characteristic-zero coefficient field. Every actual diagonal $g$ belongs to that set and is algebraic over $\mathbb Q$. For a ten-stage tableau the equality of the two opening ratios is exactly \(c_2+c_9=1\). The theorem does not claim that every element of the finite set occurs, give a cardinality, remove the nonzero-defect hypotheses, or improve an unrestricted stage bound.

The named physical endpoint is
`RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.equal_clock_pair_finite`.
Use `original_finite_diagonals` when supplying the existing physical frame rather than the ten-stage index condition.

## How the certificate works

The original cofactor identity and the original fourth-stage norm give two integer polynomials in the one shared opening, with coefficients polynomial in $g$. The first has degree at most 36 in the opening. Before substituting any physical diagonal, form the fixed-size resultant using that cap and the second polynomial's global degree. A common finite root then makes the resultant vanish, even at diagonals where one or both degrees drop.

The resultant is not identically zero: at the test diagonal $g=3$ modulo 1009 the first polynomial has degree 36 with leading coefficient 174, and an exact integer Bézout identity reduces to a combination of the two original rows equal to one. The second polynomial may drop degree at this section; the padded resultant lemma needs only the first leading degree. Only these integer identities are reduced modulo 1009. The proof does not reduce the coefficients of a putative characteristic-zero tableau.

The diagonal set is the roots, in the chosen field, of the image of this nonzero integer polynomial. Its rational image is likewise nonzero, giving the algebraicity assertion. The final bridge invokes the physical valuation and fourth-stage norm theorems independently and then substitutes equal openings.

## Verification

* The 14 fixed-section source modules were independently rebuilt in the complete 2,033-module cold closure. Their fresh consumer `SectionAudit.lean` checked 15 named declarations.
* All 41 additional pinned public modules and the three new projection modules were checked in source order against that cold closure with Lean 4.36.0. The unchanged public dependency `NativePencilProjectionLift` emitted one known linter warning at line 129; it is archived separately. The new sources were warning-free.
* The fresh `ProjectionAudit.lean` checked 26 named declarations, including both physical endpoints. Every declaration is either axiom-free or uses only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` or native computation axiom appears. Other Lean versions have not yet been checked in this replay.
* The independent exact arithmetic generator recreates the three deterministic data and gate sources. `reproduction-exact.txt` records their exact digests. Only this optional source regeneration requires python-flint 0.9.0.

## Rebuild in a checkout

The 17 implementation files are in [ReviewedNative](../../lean/RKCert/ReviewedNative/). With the pinned toolchain and Mathlib, from `ai-generated/lean` run the equivalent of:

~~~sh
lake build RKCert.ReviewedNative.SDIRK8EqualOpeningFiniteDiagonals
lake env lean /absolute/path/to/SectionAudit.lean
lake env lean /absolute/path/to/ProjectionAudit.lean
~~~

The two audit outputs should match `section-native-axioms.txt` and `projection-native-axioms.txt`. `public-closure.sha256` and `projection-extra.sha256` pin the imported public paths by Lean module name. For exact regeneration from this packet set `RK_RESEARCH_DIR` to the checkout's `ai-generated/research` directory, then run `python3 -B reproduce.py /path/to/empty/scratch` and compare its output to `reproduction-exact.txt`.
