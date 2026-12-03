# A rank-seven dirty ninth cannot admit the measured tenth in this fold

Use the fixed
[eight-row cubic-reverse old seed](../dirk14-order-six-cubic-reverse-rank-four-old/README.md)
and a literal ninth old row which increases its actual \(F_7\)
rank to seven. This applies in particular to the
[positive e=1/2 prefix](../dirk14-cubic-reverse-rank-four-dirty-ninth/README.md);
that prefix's true \(F_6\) rank and its genuine detector
are not disputed. The hypothesis is the same fully disjoint
degree-eight \(13+7\) fold with first reverse origin as in the
[original size-eight transfer](../dirk14-degree-eight-inactive-fixed-mark-cap/README.md).
This is the rank-seven branch only, not a new real stage bound.

The original first eight rows have two pure evaluations,
the physical origin and the actual eighth emitter, at
old unscaled clocks \(0,1\). Their old \(F_7\) already
fills the six physical proper seed coordinates. Adding
one stage can increase \(F_7\) by at most one.
If its rank is seven, all seven remaining earlier
coordinates, including the ninth and the original
zero-output old row, span the actual \(F_7\) support:
every original deviation vanishes at the two pure
positions, and the seven-dimensional
coordinate space on their complement has the same
dimension. The numerical ninth clock may repeat an
earlier clock; this support statement is physical.

A tenth row pure through size seven is necessary to
have six distinct measured old copies with only four
old slots left. Let its unscaled clock be \(t\ne0,1\).
The disjoint degree-eight transfer forces actual
size-eight deviations on the measured old copies to
share the Jacobi shape. The earlier emitter's true
nonzero sixth print makes its shape value live, so
\(Av=k\beta(v)\) for every earlier \(F_7\) deviation,
where \(k\) is the one common multiplier between
the two measured receivers. The deviation's current
coordinate is zero by purity of the tenth.
Because \(F_7\) fills the literal seven-coordinate
support, the tenth's taps there must be **exactly**
\(k\) times the corresponding actual emitter taps.
That includes the forced zero tap on the ninth
and on the original zero-output row. This is a
consequence of the marked conditions, not a
permitted deletion of those physical rows.

Only the origin, emitter, and self taps are now left
besides this prescribed multiple of \(\beta\).
The emitter is an exact order-six output, so its
scalar trace integrates \(P_5\).
On the two exact scalar endpoint-zero and integral-zero
polynomials
\[
 Q=T(T-1)(5T^2-5T+1),\qquad
 U=T(T-1)(14T^3-21T^2+9T-1)
\]
the measured tenth row would thus need
\(dQ(t)=JQ(t)\) and \(dU(t)=JU(t)\), for the
literal tenth self \(d\) and primitive \(J\) from zero.
Their unchanged determinant is
\[
      JQ(t)U(t)-JU(t)Q(t)
         =t^4(t-1)^4(7t^2-7t+2)/3 >0
                  \quad(t\ne0,1).
\]
This refutes the measured tenth in the stated
rank-seven branch, independently of the ninth's
other actual coefficients and without fitting a
constraint at a scalar-only seed.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
