# The unmarked mass determinant is nonzero; both middle abscissae are recovered in order

Take a characteristic-zero field, a lower-triangular order-eight tableau with at most ten stages and nonzero common diagonal $g$, and a nonzero nine-edge strict path ending at a nonzero output weight. Suppose that, at either end, the first shift is $g$ or $2g$. No sign, distinct-abscissa, or all-weights-nonzero hypothesis is made.

**The original two-by-two unmarked mass matrix has nonzero determinant.** This removes the outstanding hypothesis in [the ordered middle-clock theorem](../sdirk-eight-nine-chain-ordered-middle-clocks-native/README.md). The result here is separate from [recovery of the fourth local abscissa by the strict slope](../sdirk-eight-single-vertical-original-fourth-clock-native/README.md).

Let $M,C,T$ denote the original two-by-two matrices for no insertion, an abscissa insertion, and a strict-step insertion, respectively. For a matrix $U$ write

$$
 r(U)=T_{00}U_{10}-T_{10}U_{00},\qquad d(U)=T_{00}U_{01}-T_{01}U_{00}.
$$

Then $T_{00}$, $r(M)$, and $d(M)$ are all nonzero. The **ordinary abscissa at path index 4** is $r(C)/r(M)$, and the **ordinary abscissa at path index 5** is $d(C)/d(M)$, with zero-based indexing and the path in its original order. These are not two unordered eigenvalues. The earlier cofactor identity $d(M)r(M)=-T_{00}^2\det M$ supplies both divisors once the new mass determinant result is known.

## Eliminate the fourth coordinate before dividing

In the model with special ratio fixed, let $t(a)$ be the determinant of the strict-step matrix and $m(a)$ the determinant of the unmarked mass matrix. The regular fourth abscissa $a$ occurs only in one row, so both are affine. The order conditions give $t(a)=0$ at the actual abscissa. Hence

$$
 t(1)m(0)-t(0)m(1)=[t(1)-t(0)]m(a).
$$

It suffices to establish that the left side is nonzero. This expression contains no unknown fourth abscissa. In particular the argument is not an inference from nonvanishing of the strict slope alone, and it does not confuse $m(a)$ with the mixed mass/strict determinant.

The new verified word calculation gives the displayed left side as a polynomial of degree 12 in the opposite first-step ratio. Substituting the [already determined ratio](../sdirk-eight-single-vertical-original-ratio-native/README.md) and clearing its denominator to power 13 gives an ordinary integer-polynomial expression. Its reduction, times an explicit multiplier, equals **factor 6** of the [whole-fibre product](../sdirk-eight-single-vertical-fraction-free-product/README.md) in the complete mod-1009 diagonal algebra. Factor 6 is a unit. The native transfer argument proves that the displayed affine resultant does not vanish at the actual diagonal in characteristic zero, in either phase or orientation. It follows that the original unmarked mass determinant is nonzero.

The independent coefficient calculation checks the scale prior to specialization. For each of the two determinants, minus eight times the native word polynomial equals $g^9$ times its reference normalized polynomial. The reference projective mass denominator is $W^{168}D_a^{21}$, where $W$ is the recovered opposite-ratio denominator and $D_a$ is the projective denominator of the fourth clock. The modular multiplier is checked against these actual normalizations and the archived factors 5 and 6.

**Still outstanding.** Combined with the earlier results, the opposite ratio, its fourth local abscissa, and both central ordinary abscissae are determined by the diagonal. This does not reconstruct the whole physical tableau: the two normalized strict tap rows, the nonvanishing of weights needed to normalize signed equations, and the appropriate final determinant or nodal contradiction are separate steps. No stage count is changed here.

## Reproduction

From this directory in a full checkout, with python-flint 0.9.0:

~~~sh
sha256sum -c SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c INPUT-SHA256SUMS
python3 -B scale.py | diff -u scale-exact.txt -
python3 -B reproduce.py | diff -u mass-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | diff -u native-exact.txt -
~~~

The five new modules were checked incrementally in Lean 4.36.0 against verified warm dependencies. The fresh consumer prints ten declarations, all standard axioms only. The supplied cold runner checks the whole pinned closure from source.
