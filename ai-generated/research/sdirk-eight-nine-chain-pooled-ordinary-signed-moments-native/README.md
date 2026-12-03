# Pooling the two actual orientations on a nine-edge chain

**Lean theorem.** Let \(A,b\) have native rooted-tree order at least eight over a characteristic-zero field, have width at most ten, and be lower triangular with common nonzero diagonal \(g\). Assume the original strict dependency graph contains a nine-edge path ending at an individually nonzero output weight. The endpoint `Frame.original_pooled_marks` constructs a frame on those ten physical vertices. For an ordinary lost head it supplies the nine pooled mass, marked, and squared-mark moments of the actual ordinary quadratic. For a signed lost head it supplies the corresponding reflected moments **if the ordinary quadratic is detected**, meaning that the vector \(b(2Ac-c^2)\) is not identically zero (products componentwise, \(c=A\mathbf1\)). Both implications concern the same actual frame. Neither a lost head nor a signed detection is inferred.

## 1. Identify the duplicate without identifying the physical rows

Number the stages \(0,\ldots,9\) from the end with the lost head. In that orientation the actual opening shift is \(t=g\) or \(2g\). The fifth physical abscissa (index \(4\)) equals the abscissa at index \(1\) in the first case and at \(0\) in the second. The paired stages may have different incoming coefficients, different defects and opposite nonzero output weights. The other eight indexed positions need not have different clock values for this theorem.

Set \(d=2Ac-c^2\). In the forward direction we use \(q=d\) on the original clock \(c\). In the reverse direction the original [weighted quadratic line](../../lean/RKCert/ReviewedNative/SDIRK8SignedQuadraticTransfer.lean) gives \(b_id_i=\alpha d'_i\), where \(d'\) is the true signed quadratic functional. If \(bd\ne0\), then \(\alpha\ne0\), and we use the ordinary pure column \(q=d/\alpha\) on the reflected clock \(1-c\) in reverse physical order. Thus \(b_iq_i=d'_i\) without division by an individual weight. The square is \(b_iq_i^2\), not the square of an adjoint functional. The first four forward defects, or reverse weighted defects, also have their original factors \(g^2+j(2gt-t^2)\), \(j=0,1,2,3\).

## 2. Preserve all three moments separately

Sum \(b,bq,bq^2\) separately over the one pair and retain each other indexed stage. Write the resulting arrays as \(w,h,v\), indexed by nine positions with clocks \(z\). The order-eight conditions give
\[
 \sum_iw_i z_i^k=1/(k+1)\ (0\leq k\leq7),\qquad
 \sum_i h_i z_i^k=0\ (0\leq k\leq5),\qquad
 \sum_i v_i z_i^k=0\ (0\leq k\leq3).
\]
The singleton identity \(w_i v_i=h_i^2\) uses no nonzero weight; it is not applied to the pooled pair. In particular \(\sum_i v_i(z_i-a)z_i^k=0\), \(k=0,1,2\), for any \(a\).

For \(G_i(X)=\prod_{j\ne i}(X-z_j)\), the native endpoint `Merged.nine_mass_offsets` proves
\[
 w_iG_i(z_i)=\int_0^1G_i(X)\,dX+\theta,\qquad
 \theta=\sum_i w_i z_i^8-1/9 .
\]
The shift is the **unpaid** eighth-moment discrepancy: the coefficients below degree eight match, while every \(G_i\) is monic. No distinctness hypothesis or cardinal division is necessary. Separate first-stage reads in the importer describe a necessary two-zero-weight consequence when \(bd=0\) and the second defect coefficient is nonzero. This does not supply a pure signed representative on that branch.

This packet proves the physical moment interface only. The [separate original-algebra witness](../sdirk-eight-nine-chain-lost-nine-pooled-squares/README.md) additionally certifies distinctness and eliminates the square polynomials. Neither this native packet nor that written head-detection result excludes a nine-edge path.

## Replay

From this directory, in the repository layout:

~~~sh
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -B replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > native-actual.txt
cmp native-actual.txt native-exact.txt
~~~

The checked Lean 4.36.0 importer prints seventeen standard-axiom-only endpoints. The independent rational comparator exercises separate raw and pooled arrays in both orientations, opposite weights at the repeated label, zero singleton weights and nonzero eighth-moment errors. Its fixtures are moment controls, not Runge–Kutta tableaux.
