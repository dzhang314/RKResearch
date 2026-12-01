# A genuine second-radius scalar contact root, not a complete tableau

This changes an independent scalar radius in the
[separated-pair cofactor geometry](../dirk14-seven-old-separated-zero-pair-radius-cofactor/README.md).
Keep the first squared radius \(a=81/256\), the
third squared radius \(c_0=1/9\), and vary \(b\).
Continuing the same actual scalar hull and earliest
co-site chronology equation gives
\[
 \delta=\frac{112073b-83875}{13(11979b-8621)},\qquad
 U_*=-\frac{6633(111657b^2-34782b-35107)}
            {35(259705017b^2-326031354b+94759121)} .
\]
These rational formulas are derived from the exact
moments in the source. On \(b\in[9/40,73/320]\),
Bernstein signs certify proper distinct clock labels,
old/helper separation, the live cardinal weights
(signs \(+,+,+,-,+,+\) in squared-site order), and
the first three primitive pivot. This genuinely differs
from the earlier fixed-\(b=9/121\) interval.

Recall the two actual necessary chronology functionals
\(\mathcal F\) from that packet. The determinant
for the two true last ordinary contacts changes sign
strictly on the smaller exact bracket
\[
                    [18467/81920,\ 7387/32768].
\]
Outward enclosure covers that whole bracket with
64 rational subboxes. A degree-two minor of
\(\mathcal F\) stays live; the first component of
\(\mathcal F(U^2-\delta)\) stays nonzero. The unique
quadratic whose first functional and two last contacts
are paid has strictly nonzero co-site numerator
throughout. At a zero of the determinant its second
chronology functional is paid as well. This is a
guarded true real scalar contact root, not an
unconstrained float or a degenerate zero-density point.

## Exact rational contact normalization

With \(r=\sqrt\delta\), let
\[
 \begin{aligned}
 E&=U_*(1-3\delta)+2\delta^2,\\
 O&=1+(2U_*-3)\delta,\\
 A(r)&=(1+2r)(r+U_*)(1-r)^2=E+rO .
 \end{aligned}
\]
From the actual two last ordinary formulas in the
cofactor predecessor,
\(R_h(r)/R_h(-r)=A(-r)/A(r)\). Consequently the
two-contact quadratic has the form
\[
 R_h(U) = K(E-OU)+t(U^2-\delta),\qquad
 K=R_h(-r)/A(r)\ne0 .
\]
The denominator is positive here, and the contact
\(R_h(-r)\) is nonzero. The decisive determinant can
therefore be taken purely rational:
\[
               \det(\mathcal F(E-OU),\mathcal F(U^2-\delta)).
\]
Its primitive numerator is irreducible of degree 17,
with exactly one real root in the smaller rational
interval and with multiplicity one. Its denominator
is coprime to that numerator. This also verifies
uniqueness and simplicity of the contact root and
avoids squaring an expression involving \(r\).

At the root the two stated scalar chronology equations
and the two true last ordinary contacts admit the
specified quadratic cofactor, with all their physical
clock and weight guards. The raw tableau equations,
further padded actions and original order require
separate tests. This packet claims **no order or stage
bound** and does not infer a literal completed order
twelve candidate from the contact root.

## Replay

New executable predecessor: the
cofactor packet (patch SHA-256
4211ccdb4c7cd1ac84fd37933899d7f99efb3e0d1912c73763956a4de86199ef).
Requires Python 3, SymPy and python-flint.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
