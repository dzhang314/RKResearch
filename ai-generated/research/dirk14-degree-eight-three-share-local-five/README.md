# Three shared proper clocks with a literal first off row and signed scalar rule

This is a positive **partial reverse bank** for a degree-eight
\(13+7\) measured-overlap design. It supplies five original
new rows (including the reverse origin), a true signed
degree-thirteen scalar rule on the physical old/new splitting,
and independent three-share high reads. It supplies **no old
tableau**, no sixth or seventh reversed row, and no ordinary
order-fourteen method or stage bound.

## Three literal shared rows and the first off receiver

Use raw reflected clocks in physical reverse order
\[
                       0,\ s,\ t,\ u,\ y,
       \qquad (s,t,u)=\frac{7}{60}(1,2,3).
\]
The three proper clock labels \(s,t,u\) are shared with
old evaluation sites; \(0,y\) are off the old measured hull.
Put \(y=(7/60)Y\), where \(Y\) is the real root of
\[
                    6Y^3-45Y^2+110Y-90=0
\]
in \((3.42991260250,3.42991260253)\).
The original primitive of \(T(T-1)(T-2)(T-3)\) is
\(T^2(6T^3-45T^2+110T-90)/30\).
Consequently the integral from zero to \(y\) on \(P_4\)
is paid by the **actual** cardinal taps at \(0,s,t,u\),
with precisely zero first off self. All four taps in that
row are strictly positive and individually live.

Let \(R_i\) be this actual first off tap on shared label
\(X_i\in\{s,t,u\}\).
The three common first defect heights are chosen proportional to
\[
      h_i=\frac{\nu}{R_i
                      \prod_{X_j\in\{s,t,u\},\,j\ne i}(X_i-X_j)}.
\]
Thus the two first off marked actions on \(h,Xh\)
vanish by the true three-site cofactor identities.
Choose the scale \(\nu\) to set \(h_s=-s^2/4\);
the first shared actual self is \(s/4\).
The original second defect is \((s/3)h\). Reconstruct
the second shared row from its two original scalar
defects, and use the original affine \(D_3/h\)
interpolation and first two defects to fix the three
proper taps on the third shared row. At every shared
stage the origin tap pays the actual sum.

The remaining third-shared \(Mh/h\) comparison is
affine in the free amplitude before fixing it.
For labels \(1,2,3,Y\) the amplitude coefficient
is exactly zero, and the actual normalized
remainder is
\[
 \frac{2Y^2(6Y^3-45Y^2+110Y-90)^2}
 {3(Y-3)(Y-2)(Y-1)
   (3Y^2-25Y+60)(3Y^2-20Y+30)(3Y^2-15Y+20)} .
\]
The original denominators are guarded by the three
literal live first-off taps and the distinct sites.
Thus the amplitude was not fitted to an almost zero
residual; the real primitive root closes this
comparison exactly.

The replay checks the actual five reverse rows
with scalar \(D_0,\ldots,D_4\) and marked \(Mh,M(Xh)\)
restrictions. In particular \(Mh\) and \(D_3\) have
their prescribed affine ratios on the genuine shared
coordinates and vanish at the first off. The
determinant of \((h,Xh,D_4)\) on the three shared
coordinates lies in
\((-1.927,-1.926)\cdot10^{-10}\) in the normalized
frame. This is a live grade-nine target, not a
claim that every future adjoint already has the
target support.

## Exact scalar rule with physical shared splits

Let \(P_4(T)=\prod_{\xi\in\{s,t,u,y\}}(T-\xi)\).
Solve the four actual equations
\[
       \int_0^1 T(1-T)T^jP_4(T)Q_4(T)\,dT=0,\quad
                      j=0,1,2,3
\]
for the monic quartic \(Q_4\). Its rational-in-\(Y\)
coefficient square pivots are live. Outward sign
and derivative checks earn four distinct real roots
approximately \(.04877066,.61155308,.79949253,.93701511\).
The ten distinct scalar sites are \(0,1\),
the four prescribed proper sites, and these four roots.
Their full scalar hull is \(-T(1-T)P_4Q_4\);
the four zero moments therefore give degree thirteen
for their cardinal-integral weights.
The replay independently checks all fourteen original
scalar moment values and a strict site gap exceeding .048.

Put the two smaller quartic roots in the two **future
new off slots**, and the two larger roots in the
**old-only measured slots**. The physical old origin
uses reflected site \(1\); the new origin uses
reflected site \(0\).
Split each of the three shared proper masses into
equal old and new physical halves.
The \(u\)-pool is strictly negative, all the other
site masses positive, and every physical half and
unshared mass is individually nonzero.
Using these actual signed weights transforms the
five normalized rows to the original weighted
transpose without any division by an erased weight.
The executable replays the raw original \(D_0,\ldots,D_4\)
and both first-off marked actions too.

The two future off clocks and their signed masses are
scalar data only. No actual old stage profiles or
later raw rows are assigned.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
