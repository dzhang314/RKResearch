# The original singly vertical prefix equals the reconstructed matrix

Let a characteristic-zero Runge–Kutta tableau have order at least eight, at most ten stages, lower-triangular stage matrix with a common nonzero diagonal g, and an active path of nine strict edges ending at a nonzero output weight. In the chronological frame, suppose that the first shifted abscissa at one end is g or 2g. On the opposite, regular end, the five abscissae and all entries of the original normalized strict 5×5 matrix are exactly the formulas in `Fifth.reconstructed` and `Fifth.fiveClocks`. If the regular end is signed, only the five reverse-prefix weights are divided out, after proving that they are nonzero.

The formulas use the diagonal, the opposite opening increment t, the fourth and fifth regular-side abscissae, and the two integer polynomial entries of the canonical pencil for the specified end. No original stage weights or unidentified matrix coefficients remain in the reconstructed matrix. The fifth row is fixed by its seed, its first two abscissa moments, and the genuine fourth-stage head. A nonzero original fifth derivative shows that the fourth head is nonzero; no separation of the fourth abscissa from the first three is needed. The same chronological embedding and active-level profile are forced in any complete path frame of the given tableau.

Applying the preceding packet’s determinant law, `Fifth.original_reconstructed_square` proves that the determinant of this explicit five-by-five commutator-and-squared-defect expression is zero on each of the two cases and in either orientation.

## What is, and is not, formally certified

* **Native Lean, from the original tableau:** the full matrix equality and necessary zero determinant, including the original signed normalization.
* **Native Lean, from earlier arithmetic packets:** a product of 21 literal modular numerators, including zero-based factor 19, is a unit on each respective complete diagonal locus modulo 1009.
* **Independent exact arithmetic, not yet a Lean bridge between those statements:** `whole-model.py` parses the original Lean pencil coefficient data, reconstructs all 25 strict-matrix entries by the formulas in this packet, compares all 25 entries of the determinant matrix with a separately generated fraction-free construction, and obtains precisely four times the archived determinant: its protected numerator 19 divided by its own unit denominator. The factor four is due to the square of twice the normalized stage-order defect. All comparisons cover the entire diagonal quotient in each of the two cases (degrees 96 and 84) at primes 1009, 1013 and 1033, rather than testing chosen roots.

This packet does not contain a native theorem excluding the singly vertical case, or the unrestricted ten-stage method. The real stage-count interval remains 10–11.

With Python and python-flint installed:
```sh
python3 -B whole-model.py | diff -u whole-model-exact.txt -
```
