# The fifth-row determinant and five live original weights

Suppose a lower-triangular order-eight Runge–Kutta tableau over a field of characteristic zero has at most ten stages, common nonzero diagonal $g$, and a nine-edge path of nonzero strict coefficients ending at a nonzero output weight. If one end's first shift is $g$ or $2g$, the true fifth-site moment equations at the *opposite* end are nonsingular. If it is the front end that has the special shift, the original output weights at path positions $5,6,7,8,9$ are all nonzero (positions start at zero).

The last conclusion is deliberately asymmetric: in that case the opposite end's source is the original signed weight vector, read in reverse. If the opposite source is the ordinary all-ones vector, we assert nonsingularity of the actual fifth-site equations, not new information about unrelated output weights.

## Reduce four physical taps to two scalar moments

Use the nonvertical end's own coordinates. Write $t$ for the first shift, $a$ and $x$ for the fourth and fifth absolute abscissae, $\mathbf h$ for the local abscissae minus $g$, $M$ for the strictly lower step in this orientation and $\mathbf z$ for its source. At its fifth site $i$, write
\begin{equation}
 y\coloneqq x-g,\quad v\coloneqq t/g,\quad \beta\coloneqq 1+2v-v^2,\quad
 s\coloneqq3v-2,\quad k\coloneqq4v-\beta(2-v).
\end{equation}
To prove that $z_i$ is nonzero **without dividing by it**, it suffices to see what the raw order identities would imply if it vanished. The two unknown moments are
\begin{equation}
 U\coloneqq(M^2\mathbf z)_i,\qquad
 V\coloneqq\big[M(\mathbf h^{\odot2}\odot\mathbf z)\big]_i .
\end{equation}
The cubic order identity gives $(M^3\mathbf z)_i=2V-yU$. The defect identity supplies one linear equation in $U,V$. A second equation comes from the actual strict pencil: if $\mathbf H$ is the accelerated head, its read satisfies $w(x-a)H_i=r(M\mathbf H)_i$, and $(M\mathbf H)_i\ne0$. These assertions use the actual factorization of each strict pencil entry across the single edge joining path sites four and five. Here $w$ is the strict pencil's first entry and $r$ its signed off-diagonal coefficient in the local convention.

Both right-hand sides of the two equations are proportional to $z_i$. The new calculation gives the following expression for twice their determinant:
\[
 r\,Q(x)+6\beta k\,w(x-a),
\]
where $Q$ is exactly the affine function that controls the [fourth-row determinant](../sdirk-eight-single-vertical-fourth-taps-native/README.md). If the displayed scalar is nonzero, $z_i=0$ would force $U=V=0$, hence $(M^3\mathbf z)_i=0$. The definition of $\mathbf H$ would then give $(M\mathbf H)_i=0$, contradicting the original strict-pencil read. This argument uses neither a pointwise square of a signed row nor presumed nonzero output weights.

## Eliminate the two clock variables

In the canonical pencil, the regular leg is in the row direction. The first row of each strict, mass and clock matrix is independent of $a$. Its two homogeneous cofactors give a presentation of $x$ whose numerator and denominator are therefore independent of $a$. Clearing that presentation in the displayed fifth-row scalar leaves an expression *affine in $a$*: only the off-diagonal strict entry and the explicit term $x-a$ depend on $a$. The earlier [strict-pencil identity for the fourth clock](../sdirk-eight-single-vertical-original-fourth-clock-native/README.md) is also affine. Taking their two-point resultant eliminates $a$.

Exact word arithmetic in both orientations gives the same bivariate polynomial, of degree 20 in $v$ and of degree 53 or 54 in $g$, depending on the phase. Substituting the known ratio and clearing its denominator to power 21 produces a characteristic-zero expression whose reduction, times an explicitly verified multiplier, equals [protected numerator 17](../sdirk-eight-single-vertical-fraction-free-product/README.md). The protected numerator is a unit in the entire mod-1009 diagonal algebra. The native field-transfer theorem thus excludes zero at every actual diagonal in this branch, not just at sampled real roots.

The independent physical four-by-four determinant also factors as
\[
 2k\,\det=t^3 H_3^{\mathrm{norm}}
       [\,r Q(x)+6\beta k\,w(x-a)\,]
\]
in the reference normalization. Here $H_3^{\mathrm{norm}}$ is the normalized head at the preceding fourth site. A separate exact calculation checks this identity in the whole degree-96 and degree-84 algebras at each of 1009, 1013, and 1033. The native fifth-weight proof uses the two-moment argument above, not division by this determinant or by a signed weight.

This is not yet an exclusion of the singly vertical nine-edge branch, a reconstruction theorem listing every fifth-row tap, or an improvement of the unrestricted ten-versus-eleven stage bound.

## Reproduction

From this directory in a complete checkout with python-flint 0.9.0:

~~~sh
sha256sum -c SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c INPUT-SHA256SUMS
python3 -B factor.py | diff -u factor-exact.txt -
python3 -B clockfree.py | diff -u clockfree-exact.txt -
python3 -B reproduce.py | diff -u fifth-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | diff -u native-exact.txt -
~~~

The fifteen new modules passed on Lean 4.36.0; eleven printed theorem declarations report standard axioms only. The source plan, complete original arithmetic, and byte-exact consumer transcript are provided for independent replay.
