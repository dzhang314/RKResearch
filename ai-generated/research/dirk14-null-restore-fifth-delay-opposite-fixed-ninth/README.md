# Three literal ninth-row tests at the second fifth-delayed scalar fixture

This checks the **fixed** scalar and old data of the
[second fifth-delayed scalar/eighth construction](../dirk14-null-restore-fifth-delay-opposite-moved-ingress/README.md).
Its scalar exactness, 72 actual earlier reads and two real
forward restores remain valid independently. This does not
exclude any moving head, other fifth root, or general
20-stage ordinary DIRK method.

Use the same original projected $D_6$,
$N^\top(X^2H)$, and $N^\top(X^3H)$ receiver equations
from the
[earlier all-three ninth verification](../dirk14-null-restore-fifth-delay-moving-ninth/README.md).
The old band is unchanged between the two old embeddings
at fixed $a,s$, not between the two scalar fixtures.
The projected $\Lambda(L_3)$ now lies strictly between
$-.0000140$ and $-.0000137$. This signed guard is earned
on the same exact common real root; unlike the exterior
negative-scale case, it does not follow from all receiving
labels lying beyond the old interval. The true $D_6$
source removes $(15/7)g$ and uses the physical row eight
on the second $1$; the first physical $1$ and origin have
zero adjusted outputs. The two proper marks are likewise
computed on the unsplit original rows.

For each available cubic filler, recover its actual
height by the original signed cardinal numerator and
solve the nine-by-nine low system on the first nine
physical coordinates. All these low systems are live,
their self taps are nonzero, and each solves all nine
actual lower comparisons. Its three normalized higher
differences, actual minus required, satisfy:

| Filler | Scalar $Y^6$ | Mark $Y^2h$ | Mark $Y^3h$ |
|---|---|---|---|
| First | $(2.53,2.55)$ | $(7.58,7.60)$ | $(7.43,7.45)$ |
| Second | $(-.005,-.003)$ | $(-.0181,-.0180)$ | $(-.0320,-.0318)$ |
| Third | $(.0026,.0030)$ | $(.0104,.0106)$ | $(.0170,.0172)$ |

Thus none of the three actual placements extends this
fixed early history under its continuing low laws and
the order-14 projected tests. The same replay checks
that the regular high quotient has live pivots but
forces a clock in $(.6096,.6098)$, off all three cubic
fillers. The original direct comparisons, not this
secondary regular quotient, supply the exclusion.
In particular the checked tenth/eleventh roles are not
required to retain the prior chosen filler for the
second forward restore.

## Replay

SymPy and python-flint. The original signed receiver
source and the separate exact stage fixture are pinned.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
