# The linear-shadow eight has no nearby nonmonomial deformation

This is a **local real rigidity** result in the
[actual after-return scalar-plus-eight
frame](../dirk14-raw-helper-one-pair-after-return-scalar-eight/README.md).
Keep the actual restored two-numerator low read budgets,
one pair already returned and one distinct raw helper
with a live \(H\), after five completed nonzero proper
scalar pools. The shadow is the actual combination of
\(H\) and adjusted \(D_3\) which vanishes at the helper
and has pooled numerator \(Y-w\). This concerns
deformations with all visited numerical sites distinct
away from the origin, the helper, and the old weighted
sites. It does not address remote nonmonomial components
or another restore frame.

Allow **all** of that actual numerical geometry to move.
Take its real quintic scalar shadow representative \(p\)
on the five effective proper sites and origin, so \(p(0)=0\).
The two true trap copies remain separate, with their
difference represented by the actual local \(G\).
Near the linear point a nonzero amplitude normalization
makes \(p=Y+\sum_{j=2}^5 c_jY^j\).
This normalization changes the common cardinal amplitude
and leaves the tests below unchanged. The actual helper
shadow input is zero.

## Four original necessary equations

Let \(\Phi_5\) be the monic hull of the five proper sites,
\(F=Y\Phi_5\), and \(e=[Y^5]p\).
Define \(S\) as the degree-at-most-four interpolation of
\(Jp/p\) at the five proper sites. The true direct shadow
numerator has degree at most two. Subtract its actual
scalar degree-five and \(G\) terms; the remaining
polynomial has degree at most three and vanishes at \(w\),
since the actual helper shadow input is zero. On the five
actual proper sites it equals \((Y-w)Jp/p\).
Consequently \(S\in P_2\).
Moreover the actual total direct cubic coefficient gives
\[
                         [Y^2]S+e C_3=0 ,
\]
where \(C_3\) is the cubic coefficient of the true degree-five
scalar response numerator. The genuine \(P_5\) scalar
comparisons at the first four proper completions determine
\(C_3\) analytically from their five-site hull (including
the origin), as in the physical after-return frame.
Only its value at the base linear shadow enters the
differential calculation.

For the shifted shadow the actual scalar representative is
\(k=(Y-w)p-eF\) of degree at most five, since \(F\) is zero
on the original weighted donors. The same lower-triangular
and helper-zero argument, now with the degree-three shifted
numerator, gives \(Jk/p\in P_2\) at the five sites.
Thus use the four necessary residuals:
\(S_4,S_3,S_2+e C_3\), and the quartic coefficient of
the interpolation of \(Jk/p\).
The fourth residual ignores the remaining genuine cubic
condition, which is unnecessary for this rigidity result.

All four selected residuals are real analytic in the
coefficients and the numerical geometry near any separated
linear point: their only denominators are the distinct
interpolation factors and live \(p\) values. At \(p=Y\)
they vanish for **every** nearby geometry, since
\(S=Y/2,\ e=0,\ Jk/p=Y^2/3-wY/2\).

## Exact shape Jacobian

Write \(A,B,C\) for the first three elementary symmetric
coefficients of the five actual proper \(Y\) labels.
For a coefficient variation
\(\delta p=\sum_{j=2}^5 d_jY^j\), the differential of
the interpolated \(Jp/p\) is the remainder of
\[
 -d_2Y^2/6-d_3Y^3/4-3d_4Y^4/10-d_5Y^5/3
\]
modulo \(\Phi_5\); this is the actual differentiation of
the primitive ratio at \(p=Y\).
The first three residual linearizations therefore give
\[
 d_4=-10 A d_5/9,\qquad d_3=4 B d_5/3,\qquad
              d_2=(6C_3-2C)d_5 .
\]
Geometry variation does not add terms to these
linearizations at the base, because the selected
residuals already vanish along the entire linear branch.

For the fourth residual, the actual differentiation is
\[
 \frac{J((Y-w)\delta p)-d_5 JF}{Y}
          -(Y^2/3-wY/2)\,\frac{\delta p}{Y}.
\]
The exact remainder calculation shows that its quartic
coefficient, after the preceding three equations, is
\[
                      \frac{5A^2-12B}{270}\,d_5 .
\]
It is independent of \(C_3,w\), not a sampled rank.
The real positivity is strict:
\[
    5A^2-12B=6\sum_i y_i^2-(\sum_i y_i)^2
            \ \ge\ \sum_i y_i^2>0
\]
for five real live proper labels. Hence the coefficient
Jacobian of these four actual residuals is invertible
at every separated linear point in this chart.

The implicit function theorem now gives a neighborhood of
the linear coefficient vector and the actual geometry in
which the only solution to these four residuals is
\(p=Y\): the identically linear solution is already present
for every nearby geometry, and uniqueness identifies it.
This excludes all nearby nonmonomial completions, not
merely analytic paths or a nonzero first derivative.
It does not exclude a nonmonomial component away from the
linear branch. Throughout the neighborhood, the
[monomial propagation
theorem](../dirk14-raw-helper-one-pair-monomial-cap/README.md)
still prevents a full completion of the linear shape.

Requires Python 3 and SymPy; no source imports.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
