# A single fraction-free product on the two complete reduced diagonal fibres

The [native spectrum theorem](../sdirk-eight-single-vertical-original-spectrum-native/README.md) and [native opposite-ratio theorem](../sdirk-eight-single-vertical-original-ratio-native/README.md) start with a characteristic-zero order-eight lower-triangular tableau, at most ten stages, common nonzero diagonal, a live nine-edge strict path, and one first-step ratio equal to 1 or 2. This packet simplifies the arithmetic *after* that starting point. It does not prove that such a tableau is impossible in Lean. The distinction is important: a sign or ordering error in the physical reconstruction cannot be repaired by checking a modular inverse.

## Why intermediate divisions can be removed

Let $f$ map a source ring to the physical coefficient ring, and $q$ map it to a reduced ring. Represent an unknown physical scalar $x$ by a numerator $n$ and denominator $d$ satisfying $f(d)x=f(n)$. Track $q(n)$ and $q(d)$. The denominator need not be a unit or even nonzero. Products and sums are treated by cross multiplication. If the physical equations give $az=b$, presentations of $a$ and $b$ yield

$$
                         f(n_a d_b) z=f(n_b d_a).
$$

This is a true equation even at a zero pivot. In particular, if an original necessary condition says that a reconstructed residual is zero, its physical numerator is zero. A unit reduced numerator excludes that case whenever full-fibre modular-unit transfer applies. If several numerator checks are needed, the product being a unit certifies every factor at once. These implications are proved by [the projective presentation lemmas](../../lean/RKCert/ReviewedNative/ScalarFibreProjective.lean). They do not allow replacing a physical equation $az=b$ by a formal division if that equation has not been proved.

## The actual arithmetic

The two phases use the degree-96 and degree-84 diagonal polynomials already archived. The new calculation starts from the proved rational formula for the opposite ratio $v$. It uses the unsigned and signed original-word pencil conventions of [the earlier reconstruction](../scalar-fibre-complete-reduction/README.md); the fourth clock and both chronological middle clocks are obtained from their **homogeneous** strict and mixed cofactor equations. The local fourth clock is the complementary original abscissa in the front-special orientation and the original abscissa in the rear-special orientation. The fourth and fifth strict rows are calculated using Cramer's rule without divisions. The ordinary or detected signed obstruction is a five-by-five determinant; the undetected signed obstruction is the integral of the monic polynomial in the seven remaining ordinary clocks. No root of the diagonal polynomial is selected.

Here is the exact order of the 21 reduced numerator representatives in each list. Numbering of tap rows in prose is one-based. Write $B$ for the unmarked two-by-two moment matrix, $T$ for the strict one, and index their entries from zero.

| Index | Quantity before clearing denominators |
|---:|---|
| 0 | Denominator of the native opposite-ratio formula |
| 1–4 | Diagonal $g$, then $v$, $v-1$, $v-2$ |
| 5–7 | Slope of the strict fourth-clock gate, determinant of $B$, first strict entry $T_{00}$ |
| 8–9 | $B_{01}T_{00}-T_{01}B_{00}$ and $B_{10}T_{00}-T_{10}B_{00}$ |
| 10 | $4v-(1+2v-v^2)(2-v)$ |
| 11 | Leading four-by-four determinant in the final independence check |
| 12–13 | $3v-2$, then the adjacent tap into the third normalized stage |
| 14–15 | Fourth-row coefficient determinant and fourth adjacent tap |
| 16 | Normalized fourth-stage head used in the fifth-row equation |
| 17–18 | Fifth-row coefficient determinant and fifth adjacent tap |
| 19–20 | Raw five-by-five determinant and seven-clock nodal integral |

For both lists one exact inverse of their product is enough. With $p=1009$, the native proof checks an **integer** polynomial identity $A D+B P=1+pJ$, where $P$ is the literal product of the 21 listed integer polynomials, $D$ is the actual archived diagonal polynomial, and $B$ is the inverse witness. The degrees of $P$ are 1901 and 1661. The [packed-identity theorem](../../lean/RKCert/ReviewedNative/ScalarFibrePackedProduct.lean) gives a unit in the *entire* quotient, not just nonvanishing at one point. The standalone arithmetic was also repeated at 1013 and 1033. In both phases at all three primes, the four reconstructed ratios/clocks and both final residuals agree coefficient for coefficient with the earlier independently implemented calculation, accounting for the old normalization of the determinant by its leading four-by-four minor.

**Verification boundary.** Lean proves the general projective implication and the two literal full-quotient product-unit statements. The assignment of the 21 literal residues to the physical recurrence is reproduced externally; it is not an assumption smuggled into the Lean endpoint. To obtain a native exclusion one must prove both that the recurrence tracks the actual tableau quantities and that the appropriate physical residual vanishes. In the signed orientation the starting weights may vanish: the homogeneous row equations for the unknown weight and weighted taps must be established before normalizing. The detected/undetected split needs its respective determinant or nodal law. Nothing here asserts a new stage bound.

## Reproduction

From this directory, with python-flint 0.9.0 for the arithmetic:

~~~sh
sha256sum -c SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c INPUT-SHA256SUMS
python3 -B pairs.py | diff -u pairs-exact.txt -
python3 -B reproduce.py | diff -u emit-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | diff -u native-exact.txt -
~~~

The 14-source cold plan uses the fresh consumer. The five new sources were built incrementally on Lean 4.36.0 with matching Mathlib; seven named declarations in the consumer use only standard axioms. A full cold rebuild is distinct from this recorded incremental run.
