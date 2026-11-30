# An exact eleven-row reverse prefix with a later signed repeat for DIRK14

This gives a different guarded reverse entrance for the
[regular order-fourteen fold](../dirk14-twenty-repeated-pair-gates/README.md).
It places **two** distinct proper clocks before the second physical
copy of 1. Earlier proofs about the opening \(0,1,r,1,u,z\) do
not automatically apply. The new literal sample pays all twelve
reverse readings through eleven rows. It is not yet a complete
width-20 tableau: scalar quadrature and the literal outer fold
have not been matched to this prefix.

Run in the repository layout with SymPy and python-flint:

    python3 -B square.py
    python3 -B replay.py

The first replay is exact symbolic arithmetic over \(\mathbb Q(r,u)\).
The second uses the
[moving outward arithmetic](../dirk14-twenty-polar-root-diagnostic/README.md)
to independently enclose each of the 132 actual readings, including
all nonzero physical tap pivots. Equalities follow from the algebra
below and the earlier high-gate identities, not from intervals
merely containing zero.

## The postponed repeat is a different quadratic immersion

Use actual chronological clocks \(0,1,r,u,1,z,\ldots\) with
\(0,1,r,u,z\) distinct, and nonzero \(g\) exactly \(g_1=1/6\) on
the first copy of 1 and \(g_d=-1/6\) on the second. Normalize
the clock so the first proper trapezoid row has taps \(1/2,1/2\).
The \(r\) row pays the first three scalar moments at \(0,1,r\),
has the usual marked value \(h_r=r^3/[36(r-1)]\), and fixes
\(\lambda=3(r-1)(r-2)\).

At \(u\), write \(\ell_i(Y)=Y\prod_{j\ne i}(Y-y_j)/
(y_i\prod_{j\ne i}(y_i-y_j))\) for the three positive-degree
cardinals on \(y_i=1,r,u\). Its proper taps are
\(J\ell_i(u)+\lambda h_u[Y^3]\ell_i\), the zero tap gives
the true row sum, and the \(g\) action requires
\(h_u=g_1(J\ell_1(u)+\lambda h_u[Y^3]\ell_1)\).
Thus exactly
\[
 h_u=-\frac{u^3(2r-u)}{36(r-1)(r-2u)}.
\]
Let \(P,Q\) be the actual affine interpolants of the \(Y^4\)
error and \(Ah\), each divided by \(h\) at \(r,u\).

At the second physical row with clock 1, the zero sampled
polynomial \(M_4=Y(Y-1)(Y-r)(Y-u)\) pays its scalar quartic
read if and only if its actual marked amplitude is
\[
 h_d=-\frac{(2r-u)(10ru-5r-5u+3)}
        {18(r-1)D},\qquad
 D=r^2u+4r^2+ru^2-13ru+4u^2 .
\]
Indeed the constraint is
\(JM_4(1)+g_d([Y^2]M_4+(3/2)[Y^3]M_4+(9/5)[Y^4]M_4)
+h_d(\lambda[Y^3]M_4+P(1))=0\).
The aggregated proper tap on \(y_i\) comes from the same
cardinal, now with the cubic \(g_d\) contribution
\(g_d([Y^2]\ell_i+(3/2)[Y^3]\ell_i)\).
Split the tap at 1 by the prescribed \(\widehat A g=g/2+h\).
The exact remaining \(h\) error is
\[
  \widehat A h(1)_{\rm second}-h_d Q(1)
  =\frac{(u-1)\big((r+1)u^2+r(r-4)u+r^2\big)^2}
          {6(r-2u)D^2}.
\]
It follows that the true paid clock \(u\) is a root of this
unsquared quadratic on the guarded chart. The discriminant
is \(r^2(r^2-12r+12)\). Retain a distinct real root, nonzero
\(r-2u,D\) and all amplitude and interpolation guards.
For example \(r=1/2,u=1/6\) is rational and regular,
with \(h_r=-1/144\), \(h_u=5/3888\), and \(h_d=5/9\).

## The actual eleven-row sample

The \(z\) row uses the four positive-degree cardinals on
\(1,r,u,z\); its quartic primitive target uses \(P(z)h_z\).
Split the two physical columns at 1 by the real \(g\) action.
The remaining \(h\) action is a literal quadratic in \(h_z\).
The four nonzero proper \(h\) sites give the cubics \(C,R\).
At this stage every one of the nine low reads is exact, as
in the earlier ingress, though the actual chronological taps
differ. The
[moving fifth contact](../dirk13-14-moving-fifth-square/README.md)
depends only on these paid reads, the hull and pooled amplitude.
Its unsquared quadratic now gives \(v\) on this new chart,
and the sixth proper \(w\) amplitude uses the same literal
quadratic. The prior [sixth row formula](../dirk14-paid-high-reverse-eleven/README.md)
does not require replaying the old physical ordering.

The [moving high quotient](../dirk14-moving-high-two-gates/README.md)
uses only the paid first eight rows, their seven-site hull,
and their exact pair separator. Thus it applies unchanged to
this opening. Use \(z=-1/3,w=-1/12\) and the negative
quadratic orientations for \(u,h_z,v,h_w,t_2\), with \(r=1/2\).
The first high affine clock is near \(-0.660295537770799\);
the second is near \(-0.372853967261974\).
Use \(t_3=2\) and the negative quadratic in its amplitude for
the actual two-column quotient. Its amplitude is approximately
\(-2.49852643321820\). The polynomial roots, distinctness,
poles, nonzero amplitudes, and all three selected physical
late pivots are checked strictly. Matrices are reconstructed
in the actual order \(0,1,r,u,1,z,v,w,t_1,t_2,t_3\), not
by pretending the old and new chronologies are interchangeable.
