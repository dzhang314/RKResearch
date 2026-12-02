# A finite set of common diagonals for order eight and active depth at most seven

Let a lower triangular tableau over a characteristic-zero field have ordinary order
at least eight, at most ten stages and a common nonzero diagonal $g$. Either one of
ten displayed integer polynomials vanishes at $g$, or the tableau has a strictly
increasing path of eight nonzero stage coefficients ending at an individually
nonzero output weight. The same finite set works for every such tableau over the
given field; it has at most 285 members. In an ordered field every member is
positive. In particular a negative common diagonal forces a genuine eight-edge
path. No assumption about the signs of the weights or equality of stage clocks
is needed.

This is a necessary condition, not the assertion that any candidate supports a
tableau. The sharper count of **97 positive real candidates** and their isolating
intervals have a [separate original-polynomial proof](../sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/README.md).
The 285 count here is an upper bound for every characteristic-zero field. This
packet does not formalize the 97 count, the impossibility of active depth seven,
or the unrestricted 11-stage real minimum.

## Why the clock factor applies to the original tableau

The [native undivided projection theorem](../sdirk-eight-fifteen-undivided-clock-projections-native/README.md)
shows that absence of an eight-edge output walk forces $L(g)\ne0$ and one of
15 actual clock determinants to vanish. No individual clock, slope, clock
difference, leading coefficient or eigenvalue was divided out, even when the
two cubics both vanished. What remained was to identify those determinants
as nonzero polynomials and bound their actual common-diagonal candidates.

For each quartet, expand the three bilinear and two trilinear forms only in
their clock variables: there are $3\cdot4+2\cdot8=28$ coefficients. Each is an
integer polynomial in $g$ from the same grade-seven word recurrence, with $8!$
clearing its rational moments. All $15\cdot28=420$ positions are now compared
in the kernel with their actual original lists; only 76 distinct lists occur.
The determinant itself is evaluated as an arithmetic expression in those
lists, preserving all cancellations and the exact sign.

For each determinant a packed integer equality, together with an independent
sum-of-absolute-coefficients bound, proves an identity over **every commutative
ring**. Specifically the left and right lists differ by a polynomial of norm less
than $B=2^{704}$. If its value at the integer $B$ vanishes, reduction modulo
$B$ shows its constant term is zero and then induction removes that term. The
proof uses no random evaluations, homomorphism from the physical coefficient
field to a finite field, numerical root approximation or assumption that a
projective root is simple.

All 15 factorizations are an explicitly nonzero integer times
$g^{36}(-L(g))^6$ and powers of members of the ten-polynomial catalogue.
The physical diagonal is nonzero by hypothesis, and the original order and
depth supply $L(g)\ne0$; characteristic zero makes the integer coefficient
nonzero. These are the only three cancellations. The ten actual
positive-degree polynomials have nonzero constant terms and degrees
$5,7,9,17,24,28,33,39,42,81$. The root finset of their nonzero product has
cardinality at most their sum, 285. Evaluating their alternating
coefficients at a nonpositive argument gives a strict sign throughout,
so no such argument is a root in an ordered field.

The final public declarations in
`RKResearch.Certified.Graded.IntegralWord.PackedCuts` are
`finite_or_eight` and `negative_diagonal_eight`.
The latter concerns the actual matrix, not a normalized or shifted surrogate.
The intermediate `steps_iff_chronological` identifies the two path relations,
including their individually nonzero terminal coordinate.

## Reproduction

Use a canonical checkout, the pinned Lean 4.36.0 executable, a Mathlib-only
search path with no RK project artifacts, and a new empty output directory:

```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```

The independent Python control parses the Lean coefficient lists and reconstrues
all 420 slots from the previous packet's literal rooted-tree factorials. It also
checks each of the 15 unexpanded determinants at 295 consecutive integers against
the exact exposed factors. The total degrees are at most 294 before cancellations;
the factored degrees are 204. This suffices as an independent exact check and is
not required by the Lean theorem. The optional deterministic sources
`size_packed.py`, `emit_packing.py` and `emit_join.py` regenerate the tensor data,
literal expression certificates and four native join files; run the emitting
scripts only in a scratch checkout. The separate fresh importer audits the
public endpoints and representative ring-uniform identities.
