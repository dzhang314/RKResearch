# Two independently nonflat repeats at distinct clocks

There is a real literal reverse six-row prefix with a nonflat
origin repeat and a different, nonflat proper repeat. It satisfies
the six scalar and three marked equations at every row. Both
repeats have nonzero height differences at their own clock.
The fixed prefix cannot extend to a separated seventh under the
same low flag; the proof checks the undivided scalar pivot.
Neither result claims full scalar quadrature, a complete DIRK
tableau, or a stage bound.

Let a be the smaller root of a^2-3a+1, so a is in (.38,.39).
Take f=a+1. The clocks and heights are

    clocks:  0, 1,   a,     0, f,              f
    heights: 0, 1/6, -1/6,  1, (2a-3)/6,      (2a-3)/3.

The replay evaluates every identity in the exact real quadratic
field Q(a). The true low reads offered by the prefix are

    Ahat X^i = X^(i+1)/(i+1) + h T_i(X),  0<=i<=5;
    Ahat(h X^j) = h R_j(X),                 0<=j<=2,

where T_0=T_1=0, T_2=1, deg T_i<=i-2 for i>=3,
and deg R_j<=j+1. Here J is primitive vanishing at zero,
and we write T for the linear extension of the T_i.

The actual zero and trapezoidal rows come first. The a row
is defined by the scalar cardinal functional through degree
two. At the repeated zero, pooled scalar taps read the
functional with moments 0,0,1 on the sites (0,1,a).
The unpadded h read chooses the literal repeat diagonal;
the two positive-clock marked inputs vanish at both origin
donors. The actual degree-four scalar and first-clock marked
ratios are then calibrated on the available distinct live
sites. On the fourth proper occurrence f, provision its
aggregates by the actual scalar primitive through degree
three on (0,1,a,f), with the stated proposed height. Its
true quartic scalar read has a zero pivot in this geometry,
but the chosen height and literal taps satisfy that equation,
not an equation divided by its zero coefficient. The
unpadded mark fixes the actual origin split. Degree-five
scalar and second-clock marked ratios are computed on the
resulting four distinct live samples. The actual f diagonal
is zero.

## The second independent repeat

Here a=f^2/5 and 1+a=f. The four weighted sites 0,1,a,f
carry their exact Lobatto scalar primitive to f through
degree five, with weights Q=(f,5f,5f,f)/12 in that order.
This is a local row-comparison quadrature to f, not the
global RK weights. Applied to the first-clock and
second-clock marked inputs it gives zero: the interior
heights are 1/6,-1/6 and h_f=(2a-3)/6. The unpadded
input gives Q(h)=f h_f/12 if the zero donor is taken at
its first height zero.

Let the sixth scalar aggregate row be twice the first f
row minus Q. Use zero sixth self diagonal. Its actual
unpadded h read is repaired by adding f h_f/12 to the
tap of the live h=1 origin, and subtracting the same
amount from the first origin. This leaves every scalar
and positive-clock mark unchanged. The sixth h is
exactly 2h_f and different from the first h_f. The replay
checks all 54 literal low read identities in Q(a).

## No separated seventh in this fixed construction

For new Y distinct from 0,1,a,f, let H be its height.
With M the monic hull of those four sites, the actual
scalar equations give

    d M(Y)=J M(Y)+H T(M)(Y),
    H [T(XM)(Y)-Y T(M)(Y)]=J^2 M(Y).

The first uses the degree-four old hull and actual self
diagonal d. The second uses the degree-five hull including
the proposed new clock. Both equations are undivided.

Consider the true marked difference X^2 h-f Xh. Its input
profile has no surplus at either repeated scalar label:
the scalar coefficient vanishes at 0 and f. Represent
the earlier values by its degree-three interpolant P,
and set L=R_2-f R_1-T(P). Only the new self has surplus
H Y(Y-f)-P(Y). Thus the actual marked condition is

    M(Y)[H L(Y)-J P(Y)]
      - [J M(Y)+H T(M)(Y)] [H Y(Y-f)-P(Y)] = 0.

Write its coefficients as A H^2+B H+C and set
Z=T(XM)-Y T(M), I=J^2M. Every solution necessarily has
A I^2+B I Z+C Z^2=0, even at Z=0 where the actual scalar
equation requires I=0. The exact replay gives this
homogeneous polynomial as a nonzero constant times

    Y^6 (Y-f)^6 (Y-1)^2 (Y-a)^2.

No separated Y solves the causal reads in this fixed
two-repeat construction. New distinct clocks in other
chronologies and additional repeated labels are not
excluded.

Replay with Python and SymPy:

    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS
