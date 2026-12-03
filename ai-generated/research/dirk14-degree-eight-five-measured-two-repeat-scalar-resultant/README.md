# Free-scale scalar obstruction for two off repeats and a separate origin

This is a finite **scalar-only** obstruction for the exact
five measured sites of the
[supported old bank](../dirk14-degree-eight-five-measured-supported-old/README.md).
Let \(B\) be their physical reflected hull. We test the
particular disjoint new numerical support
\[
                           0,\ s,\ 2s,\ 4s,\ z
\]
with arbitrary real \(s,z\). A prior causal argument
may prescribe the shapes of these labels; no such
chronology and no sign assumption is used in the
present scalar test. Repeated physical rows or zero
weights cannot repair it. No claim is made for a
different old measured hull or a different scalar
topology.

The degree-ten null input
\[
                       B(T)T(T-s)(T-2s)(T-4s)(T-z)
\]
vanishes on the entire stated physical support.
Its first four true scalar comparisons have degrees
ten through thirteen. Put
\[
  a_j(s)=\int_0^1 T^j B(T)T(T-s)(T-2s)(T-4s)\,dT .
\]
Scalar exactness requires \(a_{j+1}=z a_j\) for
\(0\le j\le3\). In particular the polynomials
\[
     P(s)=a_0a_3-a_2a_1,\qquad
     Q(s)=a_1a_4-a_3a_2
\]
must vanish at a common \(s\). This remains
necessary even if any \(a_j\) vanishes, with
no division by a low moment.

The replay obtains the actual \(B\) from the
byte-pinned real old geometry, then forms these
two cubics-times-cubics with outward exact
coefficients. After the same fixed rescaling
by \(10^{-3}\) both have degree six; their
strict leading coefficients are near
\(-4.48083468\cdot10^{-8}\) and
\(-4.17636262\cdot10^{-8}\).
The \(12\times12\) square formed by the
coefficient rows of \(s^iP\) and \(s^iQ\),
\(0\le i\le5\), has determinant strictly in
\((-2.087,-2.084)\cdot10^{-84}\).
The row ordering and every actual interval
elimination pivot are replayed. At a common
root, the nonzero monomial column
\((1,s,\ldots,s^{11})^\top\) would be in the
kernel of this square. Thus no scalar rule
on these sites can reach degree thirteen.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
