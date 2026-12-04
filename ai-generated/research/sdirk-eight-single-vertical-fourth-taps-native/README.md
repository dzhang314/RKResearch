# The nonvertical fourth row of the original nine-edge chain

Let a lower-triangular order-eight Runge–Kutta tableau over a field of characteristic zero have a common nonzero diagonal $g$, at most ten stages, and a path of nine nonzero strictly lower coefficients ending at a nonzero output weight. Suppose one end of that path has first shift $g$ or $2g$. On the opposite end, the three normalized strict coefficients in the fourth row are uniquely determined. In the reverse orientation the original weight at position six of the path (counting from zero) is nonzero. No individual weight in that row is assumed nonzero.

The conclusion concerns the fourth row in the nonvertical orientation. It does not determine the fifth row, exclude every nine-edge path, or change the unrestricted ten-versus-eleven stage bound.

## The actual fourth-row equations

Use the nonvertical end's own coordinates. Write $\mathbf z=\mathbf 1$ for the forward source, or take the original output weights in reverse path order for the signed source. Let $t$ be the first local shift and $y$ the fourth local shift. Put
\begin{equation}
 v\coloneqq t/g,\quad \beta\coloneqq1+2v-v^2,\quad s\coloneqq3v-2,\quad
 k\coloneqq4v-\beta(2-v),\quad \sigma\coloneqq2ts/k.
\end{equation}
The [opening-tap result](../sdirk-eight-single-vertical-opening-taps-native/README.md) establishes the needed nonzero divisors, including $z_2\ne0$, and identifies $\sigma$ as the preceding normalized adjacent tap. For $j=0,1,2$, set
\begin{equation}
 m_j\coloneqq M_{3j}z_j ,
\end{equation}
where $M$ is the strictly lower operator in this orientation. The unknown original weight $z_3$ is not divided out.

The order identities give three linear equations:
\[
 m_0+m_1+m_2=yz_3,\qquad U_1m_1+U_2m_2=0,\qquad
 t(V_1m_1+V_2m_2)=Ez_3 ,
\]
with coefficients
\begin{equation}
\begin{aligned}
 U_1&\coloneqq2t-y, & U_2&\coloneqq8t-\sigma-2y,\\
 V_1&\coloneqq2y-\beta(2g-t),&
 V_2&\coloneqq4y-2\beta(2g-2t+\sigma),\\
 E&\coloneqq y(\beta g^2-g^2-2gy+y^2).
\end{aligned}
\end{equation}
The cubic order identity supplies the middle equation and the degree-two defect identity supplies the last. The Lean proof reads both at the actual fourth site and uses no signed squaring rule.

Define the determinant
\begin{equation}
 D\coloneqq U_1V_2-U_2V_1.
\end{equation} Eliminating $m_1$ gives $tDm_2=U_1Ez_3$. The adjacent edge $M_{32}$ and the preceding weight $z_2$ are nonzero, hence so is $m_2$. Thus $D\ne0$ forces $z_3\ne0$. Only then do we divide to obtain
\[
 \frac{m_1}{z_3}=-\frac{U_2E}{tD},\qquad
 \frac{m_2}{z_3}=\frac{U_1E}{tD},\qquad
 \frac{m_0}{z_3}=y-\frac{m_1}{z_3}-\frac{m_2}{z_3}.
\]

## Why the divisor cannot vanish

These two-by-two equations would not suffice without a nonvanishing proof. The simplification is that, although both $U_i$ and $V_i$ depend on $y$, their determinant is affine in it. For an absolute local abscissa $a$, define
\begin{equation}
 Q(a)\coloneqq [4(1+\beta)s-2(4+\beta)k](a-g)
                +\beta(8gk-4gs-6ts).
\end{equation}
A direct expansion gives $kD=tQ(y+g)$. The [fourth-abscissa result](../sdirk-eight-single-vertical-original-fourth-clock-native/README.md) supplies an affine strict-pencil determinant $S(a)$ whose slope is nonzero and whose root is the physical abscissa $a=y+g$. Consequently
\[
 S(1)Q(0)-S(0)Q(1)=[S(1)-S(0)]Q(a).
\]
The left side no longer involves $a$. In each phase the exact original rooted-word calculation expresses it as a polynomial of degree eleven in the opposite end's ratio. Substitution of the previously determined ratio, with the denominator cleared to power twelve, gives an integer-polynomial expression. Its reduction times an explicit multiplier equals [protected numerator 14](../sdirk-eight-single-vertical-fraction-free-product/README.md) over the full mod-1009 diagonal algebra. The checked unit transfer therefore proves the physical left side nonzero in characteristic zero, and hence $Q(a)\ne0$.

Independently, the undivided elimination agrees with the reference three-by-three row matrix: $2k\det=t^3Q(a)$ in both complete fibres at each of the three primes 1009, 1013 and 1033. Those checks also recover the normalization of the modular multiplier; the native crosswalk, not an isolated finite-field sample, supplies the characteristic-zero conclusion.

## Reproduction

From this directory in a complete checkout with python-flint 0.9.0:

~~~sh
sha256sum -c SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c INPUT-SHA256SUMS
python3 -B scale.py | diff -u scale-exact.txt -
python3 -B reproduce.py | diff -u fourth-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | diff -u native-exact.txt -
~~~

Seven new modules passed on Lean 4.36.0 against verified dependencies. The fresh audit prints nine declarations with standard axioms only. The pinned cold runner checks the whole source closure.
