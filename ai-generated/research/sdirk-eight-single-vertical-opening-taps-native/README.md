# Original weighted opening taps on the singly vertical nine-edge branches

Let an order-eight lower-triangular Runge–Kutta tableau over a field of characteristic zero have at most ten stages, a common nonzero diagonal $g$, and a path of nine nonzero strictly lower coefficients ending at a nonzero output weight. Number the sites along the path from zero through nine. Suppose the first shift at either end of the path equals $g$ or $2g$.

Then the original output weight at site seven is nonzero. Moreover the first two strictly lower rows, normalized by the original source weights, are determined **at both ends**. In the forward direction the source vector is $\mathbf 1$; in the reverse direction it is the original vector of output weights in reverse path order. In particular one does not assume these signed weights to be nonzero before solving for them.

## Why the third weight is nonzero

Write $M_{ij}$ for the strictly lower coefficient in the direction under consideration, $z_i$ for the source weight and $t$ for the first shift in that direction. The first three local shifts are $0,t,2t$. Set
\begin{equation}
 v\coloneqq t/g,\qquad s\coloneqq 3v-2,\qquad k\coloneqq 4v-(1+2v-v^2)(2-v).
\end{equation}
Reading the accelerated order identity at the third site gives the exact, **undivided** equation
\[
 k\, M_{21}z_1=2ts\,z_2.
\]
The path and earlier order identities give $M_{21}z_1\ne0$. The new arithmetic step proves $k\ne0$ at the actual ratio. It follows immediately that $z_2$, $s$, and the normalized adjacent tap are nonzero. The two original row sums now give
\[
 \frac{M_{10}z_0}{z_1}=t,\qquad
 \frac{M_{21}z_1}{z_2}=\frac{2ts}{k},\qquad
 \frac{M_{20}z_0}{z_2}=2t-\frac{2ts}{k}.
\]
On the reverse side $z_2$ is the original $b$ at site seven; the reverse rows are original transpose coefficients, not an invented adjoint tableau.

At $v=1,2$, nonvanishing of the cubic $k$ is immediate. For the opposite ratio, the [prior refinement](../sdirk-eight-single-vertical-original-ratio-native/README.md) supplies a nonzero denominator $W$ and a numerator for $v$. Homogenization to $H=W^4 k$ then gives a particularly simple physical interpretation of [protected factor 10](../sdirk-eight-single-vertical-fraction-free-product/README.md): it reduces to $W H$ in the entire degree-96 or degree-84 diagonal algebra modulo 1009. Both integer polynomial identities are checked natively. Since the protected factor is a unit in that algebra, the earlier characteristic-zero transfer excludes $k=0$ at the actual ratio.

This recovers only the displayed normalized entries, not all original coefficients or the fourth and fifth rows. It does not exclude the ten-stage case or change the stage bound.

## Reproduction

From this directory in a complete checkout with python-flint 0.9.0:

~~~sh
sha256sum -c SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c INPUT-SHA256SUMS
python3 -B reproduce.py | diff -u feed-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | diff -u native-exact.txt -
~~~

The five new modules passed incremental checking against warm verified dependencies on Lean 4.36.0. The consumer prints seven declarations with standard axioms only. The source closure and cold runner are provided for independent replay.
