# The two original shifts cannot both be vertical

**Theorem.** Let \(A,b\) be a lower triangular Runge–Kutta tableau over any characteristic-zero field, of order at least eight and width at most ten, with a common diagonal \(g\ne0\). Suppose a nine-edge path of nonzero strict taps ends at a stage of nonzero output weight. Number the original stages \(0,\ldots,9\). Then
\[
 (c_1-g\notin\{g,2g\})\quad\text{or}\quad (1-g-c_8\notin\{g,2g\}).
\]
The [last native theorem](../../lean/RKCert/ReviewedNative/SDIRK8NineNotBothVertical.lean) is stated for literal original rows of indices one and eight, not just an abstract scalar solution or a frame-dependent choice. It does not assert that both shifts avoid the pair, exclude a singly vertical or fully nonvertical chain, or say anything about a shorter active chain. The [published broader written proof](../sdirk-eight-depth-nine-no-vertical-ends/README.md) is distinct.

## The paid physical pencil

Suppose both shifts are special. Put \(t=c_1-g\), \(u=1-g-c_8\), \(N=A-gI\), and \(C=\operatorname{diag}(A\mathbf 1)\). Write \(H,R\) for the ordinary and signed accelerated heads, with \(R\) a row. The [fourth-clock theorem](../sdirk-eight-nine-chain-unconditional-middle-gates-native/README.md) shows the fourth clock at either end repeats one of the first three local clocks. Use the grade-three columns
\[
 NH,\qquad\prod_{j=0}^2(C-(g+jt)I)\mathbf 1
\]
and rows
\[
 RN,\qquad b^\top\prod_{j=0}^2(C-(1-g-ju)I).
\]
The last expression has a **minus sign** relative to the local reverse monic cubic, and its seed is the actual output vector \(b\). In particular a silent output row does not need to be normalized. All column/row pairings see only heights four and five. Denoting the arrays by \(E,O\), put \(B=OE,\ K=OCE,\ T=ONE\). Literal order words pay all their entries. The two-site restriction of \(N\) is strictly triangular, so
\[
 \det T=[s]\det(B+sT)=[s]\det(K+sT)=0.
\]
No matrix, clock difference or output weight has been inverted. The [original-words adapter](../../lean/RKCert/ReviewedNative/SDIRK8VerticalOriginalWords.lean) and [physical three-gate theorem](../../lean/RKCert/ReviewedNative/SDIRK8NineSimultaneousVerticalReads.lean) are separate from the arithmetic.

## Four undivided integer identities

Set \(t=xg,\ u=yg\), with \(x,y\in\{1,2\}\). Multiply every matrix entry by \(8!\); this leaves the three zero gates unchanged. Using the actual heads, the full polynomials in \(g\) have degrees \(18,17,17\) respectively. Let \(D=\det(8!T)\) and \(M=[s]\det(8!B+s\,8!T)\). The two original operands already have the entire common divisor of all three. In each case the archived integer cofactors give the following coefficientwise identities, not just computations at sampled points:

| \(x,y\) | integer polynomial combination \(P D+Q M\) |
|---|---:|
| \(1,1\) | \(12360016498189435401840987456\, g^8\) |
| \(1,2\) | \(766888922497278162377472768\, g^9\) |
| \(2,1\) | \(766888922497278162377472768\, g^9\) |
| \(2,2\) | \(3380482173656022349824\, g^{10}\) |

The right-hand sides cannot vanish: characteristic zero and the strict diagonal are sufficient. The matrix entries with a clock in the middle are also paid physically and are independently checked in the arithmetic archive, but are not needed in these Bézout contradictions. The generator independently compares the original word calculation against the earlier divided-power pairing: relative to that pairing the first row and first column have factor \(g^3/2\), the second row has sign minus, and the second column is unchanged. Thus all three actual determinants acquire the factor \(-g^6/4\). Neither the native obstruction nor the direct coefficient calculation discards a factor in the diagonal.

## Replay

From this directory in the canonical checkout:

~~~sh
python3 -B direct.py | cmp - direct-exact.txt
python3 -B exact.py | cmp - arithmetic-exact.txt
python3 -B generate.py | cmp - generated-exact.txt
python3 -B replay.py plan --repo ../../../ | cmp - closure.txt
python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" \
  --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt
~~~

The first route needs only Python's standard library. It rebuilds every one of the 48 original entries using the backward word recurrence over rational polynomials, verifies the four full coefficientwise Bézout identities by convolution, checks the monomial divisibility of all three gates, and checks the finite packing bound. The second route uses python-flint 0.9.0, forward integration, an independent divided-power computation, and the Euclidean algorithm. The generator checks all 36 generated Lean sources and the complete archived integer operands. Use its optional output switches only to regenerate into a fresh directory.

The native proof checks all 32 entries used by the four contradictions, four dense integer identities and their physical implications. The independent consumer reports eleven results, standard axioms only on Lean 4.36.0. The first-check table records the source digest, size, output digest and measured time for each new source, including the consumer.
