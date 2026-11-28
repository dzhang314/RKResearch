# Completing the two-active-label characteristic-13 six-site case

This supplements the [two-active-pair proof](../erk10-fifteen-f13-clustered-two-pairs/README.md)
and [clustered scalar and higher-active census](../erk10-fifteen-f13-clustered-six-high/README.md).
Keep exactly ten high rows, six nonzero high labels, all ten
physical scores live, and a unique first reverse endpoint.
When exactly two distinct clock labels support
\(\mathbf{u}=K(Y\mathbf{w})-Y^2\mathbf{w}/2\),
the remaining possible multiplicities are an active triple
and active pair plus dormant pair, two active triples,
or an active fourfold plus an active pair. The proof here
covers all of them, including equal ratios and zeros at
later copies. It is an exact finite field statement, and
does not extend to arbitrary characteristic-13 fields or
unsupported shapes.

## The pure one-dimensional grade-four quotient

For the same mathematical reason as in the preceding packet,
\(D_4\) is pooled-exact, has dimension three, and
\(D_3=\langle\mathbf{u},Y\mathbf{u}\rangle\).
Let \(a\) be the first nonendpoint ordinate and \(b\) the
second **distinct** active label. Before the first \(b\)
there may be any number of copies of \(a\); they will all
have the same normalized \(q=u/w=-a^2/2\). To see this,
at the first \(a\), \(K\mathbf{u}=0\). The \(D_3\)
representation gives \(K\mathbf{u}=k(Y-a)\mathbf{u}\)
everywhere. At the next \(a\) all previous ordinary
ratios are the same nonzero ratio, so its normalized
\(\mathbf{q}\)-read forces the total \(a\)-tap to vanish.
Its second-moment response then forces the same \(q\).
For a new dormant label before the first \(b\), the same
zero tap contradicts the nonzero required \(y^2/2\).
Hence there are only those initial repeats and then \(b\).
The first \(b\) ratio remains
\[
 q_b=-ab^2/[2(a+2k(b-a))]
\]
because only total \(a\)-tap enters.

Subtract from the two true grade-four vectors
\[
 \tilde{\mathbf{J}}=KY^3\mathbf{w}-Y^4\mathbf{w}/4,\qquad
 \tilde{\mathbf{N}}=KY\mathbf{u}
\]
the unique affine multiples of \(\mathbf{u}\) agreeing
at the first \(a,b\). Their residuals are in the same
one-dimensional space, with both having zero values at
these first representatives. They are also both zero at
every leading copy of \(a\) before finding \(b\): the total
nonendpoint tap was just shown to be zero. Their residuals
cannot both be zero on the whole tableau: these two
operations generate \(D_4\) modulo \(D_3\), and collapse
to \(D_3\) would produce the forbidden invariant plateau.
Thus they are \(\sigma\mathbf{r},\rho\mathbf{r}\)
for some nonzero vector \(\mathbf{r}\) and some
projective \((\sigma:\rho)\in\mathbb P^1(\mathbb F_{13})\).
An active **pair** has \(r=0\) at both copies because its
grade-four aggregate is zero. At an active triple or
fourfold, \(r\) can be independent of \(q\) at later copies;
the code retains both unknowns there. At each ordinary
singleton both ratios are zero.

The chronological equations are exactly the same six input
columns as in the preceding packet, with target fourth
coordinate altered by \(\sigma r\), and sixth coordinate by
\(\rho r\). The remaining scalar opportunities are tested
with the true pooled mass and both silent constraints
\(\sum w_i q_i=\sum w_i r_i=0\).
When the actual grade-five contacts are required, the new
ones remain \(LY^4\mathbf{1}-Y^5\mathbf{1}/5\) and
\(L\mathbf{r}\); \(LY^2\mathbf{q}\) is already silent
by the quadratic relation on the two supported ordinates.
No candidate reaches six rows, so there is no ignored
terminal ambiguity or claim about lifts.

## Exact enumeration

The three ordered multiplicities are \((m_a,m_b,m_{\rm dormant})\);
when there is no dormant repeat the last entry is 1.
The exact prefix counters are:

| Repeats | Through 4 | Through 5 | Through 6 |
|---|---:|---:|---:|
| (3,2,2) | 20,814 | 126 | 0 |
| (2,3,2) | 10,734 | 84 | 0 |
| (3,3,1) | 10,488 | 11,100 | 0 |
| (4,2,1) | 10,284 | 13,140 | 0 |
| (2,4,1) | 3,564 | 6,216 | 0 |

For prescribed earlier columns, the unknown future ratios
are recovered from the projection of the entire affine
solution space. All nonzero score splits at each closed
pool are retained, not just an equal division or a nonzero
new-mode subcase. The output reports zero through six in all
five rows of the table. This is a scoped exact obstruction,
not an unrestricted lower bound.

    python3 -B audit.py ../erk10-fifteen-f13-clustered-six-high
    sha256sum -c sources.sha256
