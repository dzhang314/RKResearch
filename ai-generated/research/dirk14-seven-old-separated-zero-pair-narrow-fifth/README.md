# A rational fifth gate for a globally consistent fourth-last marker

The
[direct narrow chart and local raw tail](../dirk14-seven-old-separated-zero-pair-narrow-direct/README.md)
records four scalar chronology equations and two real
local fourth-marker values at one seed. This packet
eliminates the extra choice of which one of the three
actual remaining cubic sites is fourth-last. The result
is a **fifth rational necessary quotient equation**,
not a new RK tableau or stage bound.

Let \(M(U)\) be the actual monic cubic of the other
three ordinary sites after the first three and before
the committed \(v,z,y\) clock tail, as in the direct
chart. All three roots must be real, proper, distinct
and live as before. Let \(R_h(U)\) be the required
global quadratic cofactor and
\(W(U)=(U-U_*)\kappa(U)\) the actual live weight
numerator through that quotient. Write \(x>0\) for
the reverse proper co-site clock, and
\(T(U)=(1+U)/(2x)\). All \(y,z,v\) clocks in the
following are normalized by the same \(x\).

The actual fourth \(h/w\) ratio at a root \(U\) of
\(M\), divided by \(x^3\), would be
\(R_h(U)/(x^3 W(U))\). Let \(P_2\) interpolate the
three committed normalized tail values, and write
\(\phi(T)=(T-y)(T-z)(T-v)\). The previous local
fourth contact uses
\[
 t=\frac{R_h(U)-x^3 W(U)P_2(T(U))}
         {x^3 W(U)\phi(T(U))}.
\]
The denominator here is strictly nonzero at each
actual root of \(M\), by weighted liveness and the
three distinct committed tail clocks.

The exact local contact is \(A_0+tB_1(T)-t^2C(T)=0\).
Clear it without dividing by \(H_t\) or by
\(C(T)\). Let \(n,d\) denote numerator and
denominator of the displayed \(t\). Set
\[
        Q \equiv A_0 d^2+B_1(T)\,n d-C(T)\,n^2
                       \pmod M,\qquad \deg Q<3.
\]
A required condition is that the determinant of
multiplication by \(Q\) on the three-dimensional
monic quotient vanish. This is rational in the five
original scalar controls. The exact symbolic replay
binds the factored \(P_2,A_0,B_1,C\) formulas to
the prior degree-preserving calculation.

At a genuine guarded point with three distinct real
proper roots of \(M\), evaluation at those three roots
is an isomorphism. Hence the determinant vanishes
**if and only if at least one of the three permissible
fourth-last sites pays that true local marker**.
Earlier first-three and later \(v,z,y\) timing is
untouched; the other two cubic sites remain before it.
Any further raw placements/actual order still need
binding. Complex, repeated or nonproper roots cannot
be used just because a formal determinant vanishes.

At the fixed rational narrow scalar fixture the
computed remainder has degree two, its multiplication
determinant is nonzero and the denominators are live.
Thus none of the remaining three proper sites can
supply the fixed global cofactor in the fourth-last
slot at that fixture; this is an exact all-three
check, stronger than testing just the selected
\(U=-1/7\).

## Replay

Only new executable predecessor: the direct narrow
tail packet (patch SHA-256
05601be00a2d1e5a7ebd6cf2ba77b30aa4653bcfcc10a9c21fa849c6691dca9c).
Python 3, SymPy and python-flint are required.

    sha256sum -c SHA256SUMS
    python3 -B fifth.py | diff -u expected.txt -
