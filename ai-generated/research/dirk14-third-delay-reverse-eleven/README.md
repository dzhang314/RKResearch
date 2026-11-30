# Eleven paid DIRK14 reverse rows with three proper clocks before the signed repeat

This is another exact guarded ingress for the
[regular 8+12 fold](../dirk14-twenty-repeated-pair-gates/README.md).
Its literal chronology is \(0,1,r,u,z,1,v,w,t_1,t_2,t_3\).
It differs from both the original \(0,1,r,1,u,z\) and the
[later \(0,1,r,u,1,z\)](../dirk14-later-repeat-reverse-eleven/README.md)
entrances. The continuously independent early coordinates here
are \(r,u\), and the third proper clock \(z\) is forced by an
exact square. An eleven-row sample pays all twelve reverse
reads; scalar matching and an ordinary width-20 method are
not claimed.

Run with python-flint and SymPy:

    python3 -B symbolic.py
    python3 -B replay.py

The symbolic check uses exact rational functions in two
variables. The literal replay uses strict root, node and
pivot guards and separately encloses all 132 actual readings.

## Still-singleton third proper row

Keep \(g_1=1/6\) at the first physical 1, zero \(g\) on
the three distinct proper rows \(r,u,z\), and \(g_d=-1/6\)
at the second physical 1. Up through \(u\) use the first
four rows and exact \(h_u,P,Q,\lambda\) of the
[later-repeat entrance](../dirk14-later-repeat-reverse-eleven/README.md).
The additional \(z\) row is **not** a repeated row. Its
four positive-degree cardinals on \(1,r,u,z\) pay the scalar
reads through degree four and the single nonzero previous
\(g\)-tap fixes \(h_z\) by \(h_z=g_1\widehat A_{z,1}\).

More explicitly let \(L_3=Y(Y-r)(Y-u)\),
\(M_4=(Y-1)L_3\), and \(p_3\) be the interpolant of
\(h\) on the four previous distinct clocks, with \(h(1)=0\).
Use the coefficient map \(\mathcal T p=\lambda[Y^3]p+P[Y^4]p\).
Define
\[
 D=(1-r)(1-u)(1-Y)-g_1(\lambda([Y^2]L_3-Y)+P),
 \qquad N=g_1(J(YL_3)-Y JL_3).
\]
The exact \(g\) action gives \(h_z=N(z)/D(z)\). Assume
the scalar slope, clock gaps and \(h_z\) are live.
The marked read \(\widehat A h=hQ\) is evaluated using the
representative \(p_3+(h_z-p_3(z))M_4/M_4(z)\).
Multiply by \(M_4(z)D(z)^2\) and simplify. The complete
cleared polynomial is
\[
 \frac{Y^4(Y-r)^2(Y-u)^2(Y-1)(r-1)}
      {1200(r-2u)(2r-u)^2}
  \left((r^2-4ru+u^2)Y+ru(r+u)\right)^2 .
\]
The only guarded off-hull root is therefore
\(z=-ru(r+u)/(r^2-4ru+u^2)\), under the stated nonzero
denominator. Its marked amplitude has exact formula
\[
 h_z=-\frac{r^3u^3(r+u)^2(2r-u)(5r^2-14ru+5u^2)}
            {36(r-1)(r^2-4ru+u^2)^4}.
\]

Now add the opposing repeat at 1, using the same four
cardinals and the cubic and quartic \(g_d\) terms in the
scalar targets. Split the two actual columns at 1 by
\(\widehat A g=g/2+h\). The remaining \(h\) equation is
quadratic in the new repeated amplitude, so its selected
real root closes the full low system. Fit \(C,R\) on
the four nonzero \(h\) proper sites. From this point the
[moving low contact](../dirk13-14-moving-fifth-square/README.md)
and [high quotient identities](../dirk14-moving-high-two-gates/README.md)
apply because they use only the actual nine earlier reads,
the seven distinct early labels, and exact pair separator;
the chronology before them is not presumed.

## Fixed exact prefix

Take \(r=1/2,u=1/5,z=7/11,w=-1/12\) and select the
negative radical orientations for the repeated amplitude,
\(v,h_w,t_2\). Take \(t_3=2\) and the negative orientation
of the actual third-amplitude quadratic. The guarded result
has \(t_1\) near \(0.5930923564742\), \(t_2\) near
\(0.5708108720317\), and \(h_3\) near
\(-0.03610555807427\). Each actual lower-triangular row
is reconstructed against the physical features, with
its literal pivot checked. Earlier exact identities, not
enclosures merely containing zero, give the surplus reads.

## This variant still cannot drop both low cubics on the regular chart

A quadratic \(H\) numerator on ten proper labels would require
\(C,R\) both quadratic by the
[true rooted constraints](../dirk14-twenty-quadratic-numerator-exclusion/README.md#why-both-degree-drops-would-be-physically-necessary).
Here let \(C_0,R_0\) be the quadratics through \(r,u,z\)
before the repeat. At the repeat the extra \(C_3=0\)
constraint on the zero sampled polynomial \(M_4(Y)(Y-z)\)
is of the form \(h_d D_5=N_5\). The condition for
\(\widehat A(Yh)-\widehat A h\) relative to \(R_0-Q\)
is \(L_0+h_d L_1=0\); the duplicate column terms cancel
because their clock is 1. Thus the two drops imply
\(D_5L_0+N_5L_1=0\), without assuming \(D_5\ne0\).
The replay evaluates that exact expression as
\[
 \frac{(r-1)(u-1)[(r^2-4ru+u^2)(1-z)]^3}
 {30(r-2u)(2r-u)(r^2-4ru+u^2)(5r^2-14ru+5u^2)} .
\]
The last factor in the denominator is nonzero by the
displayed live \(h_z\), and all remaining factors are
guarded. Its vanishing forces \(z=1\), contrary to the
regular chronology. This only excludes a genuine quadratic
numerator on this chart, not the normal affine numerator
or a different repeated-node architecture.
