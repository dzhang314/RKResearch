# The off repeat at the numerical origin cannot share one proper old site

This is the **repeated-zero** companion to the
[proper off-repeat chronology](../dirk14-degree-eight-five-measured-one-share-proper-repeat-chronology/README.md).
In the real five-measured degree-eight \(13+7\) fold,
the seven physical new rows have one proper shared
singleton \(s\ne0\), two off numerical origin copies,
and four other distinct proper off singletons. The
five distinct measured old sites support the old
weights. Every weight may be zero or signed. No
physical origin is deleted, merged with the other,
or presumed first. This argument does not use the
\(r=2s,y=4s\) finite scalar cap.

## True shared and origin-pair columns

Use \(H=e_{o_1}-e_{o_2}\) on the two actual original
origin copies and write \(E=\langle e_s,H\rangle\).
The actual \(BP_4\) on the five off labels forces
\(W_{10}\subseteq E\), so \(D_0,\ldots,D_3\)
belong to \(E\). The original positive scalar
\(X B^2\) test ensures a live proper off singleton.
At the first live proper new row,
\(D_2-XD_1=w_iX_i^3/6\ne0\), so that row has
label \(s\) and \(w_s\ne0\). If \(W_{10}\) were
a line it would be \(e_s\) and \(M e_s\) would
belong to it by the grade shift. There would be
no earlier proper weighted tap into the first
live proper off row, which would give the same
contradiction there. Thus \(W_{10}=E\).

Use the numeric off projection that forgets \(s\)
and sums the two literal origin coordinates.
It has kernel \(E\). By the scalar quotient
argument in the proper off-repeat proof, the
projections of \(M e_s, M H\) cannot both be
zero: otherwise the actual pooled causal
\(D_1,D_2=0\) equations fail at their first
proper live row. The two projections annihilate
\(BP_3\) on the five distinct off labels, hence
are multiples \(\alpha G,\gamma G\) of the
same full numerical cofactor \(G\). In particular
\(G\) is nonzero at the pooled origin and all
proper singleton rows. All these objects are
literal weighted-transpose columns.

## Both original pooled origin powers and physical chronology

Let \(y\) be the first live proper singleton off
row. It has the actual \(P_3\) scalar primitive
from \(D_0,\ldots,D_3=0\) there. If neither
live origin copy precedes it, its only possible
live numerical donors are \(s,y\). The input
\((T-s)^2(T-y)\) gives a nonzero primitive there,
so at least one **live physical** origin precedes
\(y\). The actual \(P_3\) test on
\(T(T-s)(T-y)\) then also forces \(y=2s\).
The actual \(s\) tap at \(y\) is nonzero:
without it, \(D_2-XD_1\) at \(y\) would have
just the nonzero self-cancelled right side.
In particular \(\alpha\ne0\).

Suppose both physical origin rows precede the
second live proper singleton off row, or that
there is no such second row. The only live
proper donor labels before these two physical
origin rows can then be \(s\) and \(y\).
The two **pooled** \(D_1,D_2\) equations at
the origin have zero targets; every actual
earlier origin tap has zero scalar factor.
Writing \(p_s\) for the sum over the two
physical origin receivers of their actual
weighted taps into \(s\), and \(p_y\) for
the corresponding \(y\) sum, they give
\[
                       s p_s+y p_y=0,\qquad
                       s^2 p_s+y^2 p_y=0 .
\]
If \(y\) has not appeared its tap is literally
zero by triangularity. Otherwise these two
equations are invertible on its proper and
distinct \(s,y\). Thus \(p_s=0\) in every case.
But \(p_s=w_s(\pi M e_s)_0=w_s\alpha G_0\ne0\),
a contradiction. No individual origin
defect had to vanish, and neither physical
origin weight was divided here.

Consequently the second live proper singleton
\(z\) exists and precedes the second physical
origin. Both \(y,z\) can use only the first
physical origin copy; that copy was proved
live before \(y\). On these actual two rows
\(M H\) is exactly the first-origin tap,
since the other is still future. Thus after
normalizing each live receiver by its own
weight, their weighted tap pairs into \(s\)
and this prior origin are proportional,
from \(\pi M e_s=\alpha G,\ \pi M H=\gamma G\).
Use the two true scalar inputs
\((T-y)(T-z)\) and \(T(T-y)(T-z)\).
They kill both actual relevant receiver clocks
and the earlier \(y\) source at \(z\); only
the proportional taps into \(s,0\) can remain.
The nonzero actual primitive determinant
\[
                 -y^2 z^2(y-z)^3/24
\]
contradicts this. Hence no such repeated-origin
geometry survives, with or without a dead
second physical origin weight.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
