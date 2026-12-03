# A unique diagonal polynomial for the singleton-first depth-seven chart

Let A be a lower-triangular Runge–Kutta tableau with a nonzero common diagonal γ, at most ten physical stages and ordinary order at least eight over any characteristic-zero field. Suppose there is no live eight-edge path (a path of nonzero strict coefficients ending at an individually nonzero original output weight), and the first true interior forward height consists of a single stage. Then **heights 2 and 3 also consist of a single stage, and γ is a root of the explicit degree-42 polynomial d42** in the [original exact candidate archive](../sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json). This is the Lean theorem `RKResearch.Certified.Graded.IntegralWord.FirstFeedCircuit.single_first_degree42`.

Accordingly the two doubled heights must be {4,5}, {4,6}, or {5,6} in this chart. This does not assert that any of the polynomial's roots occurs. It does not apply to a doubled first height or a path of length at least eight; the unrestricted stage bound is unchanged. The upper bound of 16 real candidates for this particular chart uses the previous exact real isolators, not a new Sturm theorem in Lean.

## Why just one new determinant is sufficient

The [two-doubleton result](../sdirk-eight-two-genuine-clock-doubletons-native/) and [first height-two cut](../sdirk-eight-earliest-double-not-two-native/) give singleton heights 0,1,2 and exactly two further interior singleton heights l,d. For their genuine clocks x,z,w the earlier two bilinear incidences 1|l, 1|d and trilinear incidence 1|l,d give a cubic f in x. The projective substitution is homogeneous: when either moving pair is (0,0), that pair still fits its genuine finite clock. Independently the [physical first-feed result](../sdirk-eight-first-feed-model-native/) gives a second cubic J in the same x. This new eliminant uses **only f and J**, not the other old cubic, h. The previously established diagonal candidate list does use the original (f,h) projected determinant.

A true finite common x forces the corresponding three-by-three Bézout determinant to vanish over the original field, without excluding degree drops or using a scalar slope. For each allowed placement all nine entries of the determinant are computed from the original integer word model. Packed integer-polynomial equality in Lean gives a nonzero integer scale times γ¹⁸ times the tall polynomial cubed times the following primitive degree-72 residual. Strictness and the earlier live tall-word result are exactly the two geometric hypotheses needed to cancel these factors.

| Singleton interior heights | Previously possible diagonal factors | Primitive 72-degree residual excludes |
|---|---|---|
| 1234, 1235, 1236 | d9, d39, d42 | all roots of d9·d39 |
| 1245, 1246 | d9, d81 | all roots of d9·d81 |
| 1256 | d9, d24, d33 | all roots of d9·d24·d33 |

The six distinct integer scales and all six **original degree-111** determinants are checked independently. Within each row of the table the raw polynomials are proportional, not necessarily equal. For each of its three rows, one integer Bézout identity between the normalized residual and the product in the last column supplies a nonzero integer constant. In a characteristic-zero field this is a unit, so no residue prime, degree-preservation assumption or numerical diagonal is involved. Only the first row survives; equivalently height 3 must be singleton and d42 must vanish.

## Reproduction

From this packet’s canonical directory:

    sha256sum -c SOURCE-SHA256SUMS
    sha256sum -c SHA256SUMS
    python3 -Bu certify.py | diff -u certification-exact.txt -
    python3 -Bu direct.py | diff -u direct-exact.txt -
    python3 -B replay.py plan | diff -u closure.txt -
    python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -

The original-integer replay (python-flint 0.9.0) separately constructs the six 6×6 Sylvester determinants, factor scales and three integer Bézout identities. The other arithmetic route independently derives the first-row residual from the literal three-stage prefix at two different next feeds, interpolates the two cubics from exact clock evaluations, and computes their common factor in each of the 16 original candidate-field cases. It obtains 13 constant gcds and 3 identical linear gcds over the d42 field. That independent arithmetic additionally identifies a unique possible first clock over each d42 embedding; this **last** fact is not part of the native theorem in this packet.

The Lean replay requires the pinned Lean 4.36.0 and project-free Mathlib/package path. All numerical certificates are kernel-reduced exact integer equalities. The fresh consumer also checks the genuine tableau-to-polynomial theorem rather than auditing only the polynomial computations.
