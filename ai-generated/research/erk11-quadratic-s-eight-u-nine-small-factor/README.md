# Exact clean/virtual collisions on the small mixed factor

**Real result.** In the maximal all-live nonhalf \(N=10\)
quadratic chart with seven distinct active clean clocks, take
\(s,u,v\) at physical rows 8,9,11. The small \((7,7)\) coefficient
cross factor of the
[disjoint-support mixed gates](../erk11-quadratic-s-eight-u-nine-mixed/README.md)
is impossible. This is in addition to the earlier excluded
earliest-denominator and \(t=3/4\) strata. The larger \((39,38)\)
factor and the overall 17–18 stage gap remain open. Neither the
particular forward residual nor the ordinary reverse order is
assumed to be nonzero or known, respectively.

Write \(F_7(r,y)\) for the small irreducible factor, \(G,H\)
for the two mixed norm numerators, and keep \(E\ne0\) and
\(y\ne0\). The actual ordinary reconstruction gives
\(s^2-\sigma s+\tau=0,\ u=\sigma-s\) with its live two-charge
pivot. Define \(C_Q\) as the reduced numerator of the norm
\(Q(s)Q(u)\). Its bidegree is \((24,24)\). At an actual
width \(C_Q=0\) would mean that one of these two **active
physical clean labels** is a root of \(Q\), a forbidden
virtual contact. This uses the actual reconstruction
denominator and does not set a physical carrier or clean
weight equal to a virtual weight.

## Exact projection and joint existence of the forbidden condition

The gcds of the two padded pair projections from \(F_7\)
against \(G,H\) are
\[
 (r-3/4)^{42}(r^2-8r/3+2)^{12} R_{200}(r),\qquad
 (y-3/4)^{42} y^{24}Y_{200}(y).
\]
The degree-200 factors are squarefree, and the \(r\) quadratic
is strictly positive. At \(r=3/4\) direct common gcd of
\(F_7,G,H\) is \((y-3/4)^3\), inadmissible on \(E\ne0\).
Thus any viable real \(r\) is a root of \(R_{200}\).

Separately the padded **collision** resultants
\(\operatorname{Res}_y(F_7,C_Q)\) and
\(\operatorname{Res}_r(F_7,C_Q)\), after making monic, are
\[
 (r-3/4)^{30}(r^2-8r/3+2)^8 R_{200}(r),\qquad
 (y-3/4)^{30}y^{16}Y_{200}(y).
\]
In particular the degree-200 factors are exactly the **same**,
not just the same degrees. The replay proves
\(\gcd(R_{200},\operatorname{lc}_y F_7)=1\).
Therefore at every real root of \(R_{200}\), there exists
an actual common **finite** complex \(y\) of \(F_7,C_Q\);
the leading-degree guard prevents the zero determinant from
being a projective root at infinity. Any such \(y\) is among
the roots of \(Y_{200}(y)(y-3/4)y\).

## Exact matching rather than a projection overlap

The directed 512-bit replay isolates all complex roots of
both squarefree degree-200 factors, checks separation, and
finds 22 real roots on each axis. For each real \(r\), across
all 202 disjoint complex \(y\) boxes (including 0 and \(3/4\)),
exactly one survives the \(F_7,C_Q\) tests. It is real.
The already-proved finite existence makes it a genuine
**joint** common zero, not two separate projection roots.

For a possible physical width, filter the real boxes with
\(y\ne0\) by \(F_7,G,H\). The 22 surviving boxes coincide
exactly with those same matched contact boxes, one for
each \(r\); 484 other real projected pairs fail a strict
enclosure test. Each box contains exactly one root of the
appropriate common \(y\)-axis polynomial, so the physical
width, if present, is **that exact** contact pair. This
proves \(C_Q=0\) on every apparent survivor and excludes the
small factor. No microscopic real difference was identified
with zero merely because a ball enclosed zero. There is no
need to assign \(s,u\) in the two orders, since a contact
at either label contradicts the hypotheses.

Run `python replay.py` with Python FLINT 0.9.0 and assertions
enabled, with the mixed-gate packet as a sibling. The new
certificate uses exact rational identities and directed root
isolation. No additional Lean theorem is claimed here; the
cleared norm and mixed-product identities are checked in the
preceding packet.
