# Eight exact asymmetric scalar and five-row survivors

This is an exact **scalar and necessary support** result in the
[asymmetric local-\(D_1\) double-center chart](../dirk14-seven-old-asymmetric-five-row-pencil-cap/README.md).
Keep the same old bank, two first-forward raw zero-mass helpers and
three size-six restores, center repeat, live last origin with local
\(D_1\), and the max-child-seven family. The preceding fixed pencil
was excluded. Here the first pair and arms move.

Eight exact guarded real scalar geometries pass the five-row test.
There is no assertion that any extends to the full physical rows
or to ordinary order twelve or fourteen.

## Exact rational quotient and pivot

Write \(U=2(1-c)-1\), \(Y=U^2\), \(a\) for the first pair's squared
radius, and \(r\) for the signed fourth proper site (the first
arm after the early center). Set \(P=(U-r)Q_5\), \(Q_5\) monic.
Here the coefficient of \(U^4\) in \(Q_5\) is the free parameter
\(t\). The other four coefficients are fixed by the three
degree-thirteen scalar hull moments and the exact fourth causal
contact. We use the regular Cramer pivot on those four coefficients.
Scalar solutions only in another, singular \(Q_5\) coordinate
are **not** censused by this packet.

The support coefficients \(A_{jk}\) use the quotient of the actual
arms polynomial \(P\), as in the preceding packet. The computation
works over \(\mathbb Q[a,r,t]\), keeping a common projective scalar
denominator and using fraction-free cofactor calculations for
multiplication by \(U\Theta\) modulo \(P\). All removed denominator
factors are factors of the scalar coefficient pivot, \(P(0)\), or
the multiplication determinant. These are genuine guards at
every candidate with live scalar cardinals and no zero arm.

The exact calculation gives \(A_{01}=0\), \(A_{02}\ne0\) on this
guarded regular chart, and
\[
 10(a-1)^2 A_{11}=(429a^3-441a^2+155a-15)A_{02}.
\]
The two homogeneous padded reads in the five-row test force
\(\beta=0\). If \(A_{11}\ne0\), both densities are zero, contradicting
the undivided last-column equation on actual proper sites. Thus
\(a\) is the unique real root of the displayed cubic, between
\(15/100\) and \(16/100\). Its derivative is strictly positive.

## Isolations, not a numerical fit

The two unpadded rows now require
\(A_{00}\kappa_1-A_{10}\kappa_0=0\).
The exact numerator after removing the guarded pole factors is
independent of \(t\) modulo the early cubic, and has degree five in
\(r\) over that cubic field. Its lexicographic eliminant gives a
single irreducible rational polynomial of degree fifteen in \(r\)
and one formula for \(a\) in that field. All five real embeddings
are used. At them the scalar pivot and both even support
numerators are live, so full support rank is two and the
\(\lambda\) value is exact. The true \(D_2\) tie follows from
the two actual support right sides.

Name the last arm \(\ell\), which must be one of the roots of
\(Q_5\). Write \(Q_5=Q_{5,0}+tQ_{5,1}\) after specializing
\(a,r\). The two coefficient polynomials are coprime, so the
undivided scalar equation determines
\[
 t=-Q_{5,0}(\ell)/Q_{5,1}(\ell).
\]
Insert this into the undivided fifth-row equation. The original
cleared polynomial has degree eleven; after removing the
already-guarded factors, the remaining polynomial is a **quintic
in the signed \(\ell\)**. The \(\ell=-2/3\) case has already been
excluded by full rank and a live right side, before removal.
The guards used in the quintic are checked to be coprime to it.

The exact algebraic Sturm calculation counts all real roots
in \((-1,1)\) in the five real embeddings: \(2,3,3,3,3\).
The replay gives rational isolating intervals for \(r,\ell\)
and, at each exact candidate, computes an outward Sturm
certificate for \(Q_5\). Eight have all five proper simple
roots. It also checks their unwanted coincidences, both orders
of the first-pair restore determinant, true asymmetry \(t-r\ne0\),
and all full scalar cardinal denominators and weights. Arb is
used only for outward sign enclosures of identified algebraic
points, not to infer an exact equation from a small residual.

Indices are increasing in the respective real root isolation.
The eight surviving index pairs and their isolations are in
expected.txt. The remaining arm order between first and last,
the actual \(N\) rows, higher \(D_3\) and \(N^\top h\) actions,
and the ordinary rooted order verification are not paid by
this certificate.

    python3 -B replay.py | diff -u expected.txt -
    sha256sum -c SHA256SUMS
