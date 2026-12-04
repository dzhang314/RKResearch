# An exceptional early prefix without the low anchor

The earlier low-moment veto uses a vector \(1+\alpha D+\beta H\)
that is zero at the early unit stage and divisible by \(1-C\)
on the eligible support, with the quotient of degree at most
four plus a multiple of \(D\). Here \(D\) is the common size-four
primitive defect, and \(H\) the size-five bush defect. We construct
a different exact real 12-stage prefix on which no such
origin-normalized vector exists. This removes that particular
obstruction; it does not establish a 16-, 17-, or 19-stage
continuation.

## Exceptional scale

In the preceding rational 12-row construction replace the scale
\(h=1/5\) by the real root in \((0.4527919,0.4527922)\) of an
explicit irreducible degree-five polynomial. Keep the relative
sixth clock \(w=3/2\) and the physical seventh and eighth clocks
\(0.41,0.53\). The exact checker builds the full strictly
lower-triangular tableau over the degree-five rational quotient
and replays the original and normalized rooted-tree identities,
including all 200 beta-3 conditions through tree order eight.

To determine the scale, interpolate \(D\) and \(H\) on the six
distinct nonunit support labels, using polynomials \(d\) and
\(h_5\), respectively. The polynomial \(d\) has degree at most
four. It vanishes at zero, and its moments \(\ell_4,\ell_5,\ell_6\)
vanish. A monic polynomial with these properties is
\[
d_0(X)=X^4-\frac{12}{11}X^3+\frac{18}{55}X^2-\frac4{165}X,
\qquad \frac{\ell_3(d_0)}{d_0(1)}=\frac1{58800}.
\]
The degree-five condition is
\(\ell_3(h_5)=h_5(1)/58800\).

For construction of this polynomial condition, the literal
six-row primitive tape at \(w=3/2\) gives the degree-five bush
polynomial before correction, up to a multiple of \(d\):
\[
   -X^5+\frac{45}{8}hX^4-\frac{65}{6}h^2X^3
           +\frac{15}{2}h^3X^2.
\]
The multiple of \(d\) has no effect on the condition. The
polynomial is already evaluated correctly at the origin and
at physical clocks 6–8. Its remaining correction is a linear
polynomial times
\(X(X-wh)(X-0.41)(X-0.53)\), determined by \(\ell_4(h_5)=
\ell_5(h_5)=0\). The checker derives the numerator of the
exceptional scale equation and confirms it by re-interpolating
the actual twelve-row rooted profiles at the selected root.

## Failure of the anchor on the actual support

Write \(D_*,H_*\) for the actual defects at the unit stage.
The exact replay gives
\[
   (D_*,H_*)=\sigma\,(d(1),h_5(1)),
   \qquad d(1)\ne0,\quad \sigma\ne1.
\]
In general, the beta-3 moments on this inlet determine
\(D_*=d(1)-\ell_3(d)/q_{3,*}\) and likewise for \(H_*\);
the exceptional moment equation makes the same scalar factor
work for both. In this example the factor is about \(-0.37278\).

Suppose the anchor existed here. On the six nonunit
clocks the equality to \((1-C)(p(C)1+\rho D)\)
would imply the polynomial identity
\(1+\alpha d+\beta h_5=(1-X)(p+\rho d)\):
its two sides have degree at most five and agree at six
separate points. At \(X=1\) this gives
\(\alpha d(1)+\beta h_5(1)=-1\).
But at the actual unit stage, zero of the anchor requires
\(\alpha D_*+\beta H_*=-1\).
Together they would give \(\sigma=1\), a contradiction.

The construction has a real exact early inlet in an exceptional
chart not covered by the origin-normalized anchor argument.
None of the higher shadow or ordinary endpoint conditions is
asserted.
