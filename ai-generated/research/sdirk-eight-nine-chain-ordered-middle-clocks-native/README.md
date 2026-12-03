# The original one-sided pencil recovers the middle clocks in order

Assume ordinary order at least eight, at most ten stages, lower triangularity, a common nonzero diagonal, and an active nine-edge chain over a characteristic-zero field. The stages are indexed from 0 to 9. If either physical first shift is the diagonal or twice the diagonal, the [one-sided scalar pencil](../sdirk-eight-nine-chain-one-sided-clock-eliminants-native/README.md) now identifies both original abscissae at stages 4 and 5. The identities below do not assume different middle clocks, nonzero interior output weights, or invertibility of the mass matrix.

Write \(B,K,T\) for the mass, clock, and strict-hop matrices of the two genuine probes at either end. Keep the original physical orientation (ordinary inputs are columns; original signed outputs are rows). Define, for a \(2\times2\) matrix \(U\),
\[
\begin{aligned}
 d_{\rm row}(U)&\coloneqq T_{00}U_{10}-T_{10}U_{00},\\
 d_{\rm col}(U)&\coloneqq T_{00}U_{01}-T_{01}U_{00}.
\end{aligned}\tag{1}
\]
Then
\[
d_{\rm row}(K)=c_4d_{\rm row}(B),\qquad
d_{\rm col}(K)=c_5d_{\rm col}(B).\tag{2}
\]
The row determinant isolates the earlier site; the column determinant isolates the later site. Indeed, \(T\) factors through the single strict edge \(4\to5\). Subtracting its two weighted rows cancels the contribution from site 5; subtracting its weighted columns cancels the contribution from site 4. Relation (2) is a statement about the actual tableau, not an identification of unordered eigenvalues.

There is only **one** remaining nonvanishing condition for division. The earlier physical three-edge theorem already gives \(T_{00}\ne0\). For any pair of two-by-two matrices satisfying the strict and mixed mass determinant conditions, independently of the clock matrix,
\[
 d_{\rm row}(B)d_{\rm col}(B)=-T_{00}^{2}\det B.\tag{3}
\]
To check (3), put the left side plus \(T_{00}^{2}\det B\) over a common expansion; the result is \(B_{00}T_{00}[s]\det(B+sT)-B_{00}^{2}\det T=0\). Thus \(\det B\ne0\) guarantees *both* divisors are nonzero, and (2) gives the two clocks without choosing an ordering for the roots of a quadratic. The [whole-fibre arithmetic](../scalar-fibre-complete-reduction/README.md) checks that determinant on both surviving scalar fibres. It need not independently certify the divisors, although its two such certificates are useful cross-checks.

**Verified scope.** The native HasOrder theorem gives both division-free identities (2), the genuine strict entry \(T_{00}\ne0\), and the [conditional recovery](../../lean/RKCert/ReviewedNative/SDIRK8OrderedMiddleClocks.lean) from \(\det B\ne0\). The generic division-free cofactor argument works over commutative rings, and the nonvanishing consequence over domains. Neither this native theorem nor its consumer proves the scalar mass nonvanishing for all tableaux or the full singly vertical exclusion. No stage-count bound has changed.

The public scalar arithmetic measures the *other* orientation's local abscissae. In that convention its first middle clock is \(1-c_5\) and its second is \(1-c_4\) relative to the selected input direction. The arithmetic check verifies that reversal explicitly on the entire degree-96 and degree-84 reduced algebras at three primes.

## Replay

~~~sh
sha256sum -c SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
python3 -B compare.py | diff -u arithmetic-exact.txt -
python3 -B replay.py plan --repo ../../../ | diff -u closure.txt -
python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" \
  --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | diff -u native-exact.txt -
~~~

The independent inspection imports the original-word, standard-library checker by content hash. The fresh consumer prints seven native theorem-axiom reports; the Lean transcript shown is for 4.36.0 with Mathlib.
