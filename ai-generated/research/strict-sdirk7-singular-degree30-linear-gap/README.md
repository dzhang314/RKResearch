# Linear rear-gap read in the strict SDIRK7 singular degree-30 fibres

This is an exact arithmetic simplification of the two degree-30
fibres from strict-sdirk7-eight-real-singular-ghosts, one each for
front Z/A with rear arithmetic. It is not a native composition
yet, and does not regenerate any tableau coefficients.

Over \(\mathbb Q[u]/(u^2-2u-1)[z][v]\), let \(Q,P\) be the
fixed crossing polynomials of degrees 3 and 9 in \(v\), respectively.
The successive pseudo-remainders
\[
 A=\operatorname{prem}_v(P,Q),\qquad B=\operatorname{prem}_v(Q,A)
\]
have degree 2 and 1 in \(v\). Thus any true common root of
\(Q,P\) must kill both A and B, including specialized degree drops;
no leader is canceled in either pseudo-division. After discarding the
already paid \(z^{14}\) factor, \(B=B_0(z,u)+B_1(z,u)v\), with both
coefficients having \(z\)-degree 94. Reduce each modulo the exact
degree-30 factor. The single field transfer below proves that
\(B_1\) is a unit after extending the coefficient algebra to
characteristic zero, so there is one actual read
\(v=-B_0/B_1\) over those fibres. The downstream native square and
every guard can therefore be attached using only a \(z\)-algebra
of rank 60 over the rationals (including both front \(u\) choices),
not a further monic \(v\)-extension or joint ideal.

The reduction checks the exact degree and **all** factors of that
degree-30 polynomial modulo 23 in front Z and 31 in front A. For each
of the two roots of the \(u\) quadratic, it verifies \(B_1\ne0\) at
every residue factor, evaluates the stated affine read, verifies
both true crossing equations there, and checks all already agreed
singular square/cardinal guards and the nonzero actual square
polynomial at that read. The full residue \(z\) factor inventories
are degree \(30\) for each root in front Z, and \(1,6,23\) and
\(3,12,15\) in front A.

All coefficients interpreted in the finite modules have denominators
prime to the specified prime; the script checks this by exact inverses.
Monic \(z\)-degree is retained. Working in the finite free algebra over
\(\mathbb Z_{(p)}\), the determinant of multiplication by \(B_1\)
is nonzero modulo \(p\), hence a unit there and nonzero after rational
extension. This permits its inverse in the same localized ring. The
same argument applies to each scalar guard and the square after
substitution, because all checked residue factors see nonzero values.
This is a characteristic-zero field argument and never reduces a
proposed tableau or an actual \(v\) to a finite field.

From this directory, run

`python3 -B singular-30-linear.py ..` with Python 3 and SymPy. It
recomputes the first exact (z) projection via the adjacent
singular-ghost replay. Native proof composition still needs a typed
pseudo-remainder/cofactor bridge and an exact quotient transfer for
the degree-30 factors. The separate native singular-square packet has
already paid the true scalar square.

