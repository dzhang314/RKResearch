# The actual scalar ninth parameter is independent of the entire earlier hull

This is a **fixed scalar-kernel obstruction**, not a fixed-row fit or
a general real DIRK14 bound. On the
[certified nonzero-shift scalar kernel](../dirk14-diffuse-d2-quintic-nonzero-shift-scalar/README.md),
none of its three separated proper ninth receivers can satisfy the true
[grade-nine input gate](../dirk14-diffuse-d2-quintic-nonzero-shift-ninth-gate/README.md)
for **any** six earlier proper labels in the scoped chronology.
The positive
[eight actual rows](../dirk14-diffuse-d2-quintic-nonzero-shift-eight/README.md)
are unaffected. Changing the scalar kernel \(z,\eta,X_*,X_b\), the
grade-nine flag, physical support, or chronology stays outside scope.

## Exact synthetic division at a residual site

Let the seven matched physical proper sites have monic hull
\(S_7=(X-\eta t)\Phi_X\), and \(R_7\) be their monic residual
scalar hull, so the full hull is \(L=S_7R_7\).
With \(P(X)=M_X(X)-\lambda_{8,X}\Phi_X(X)\),
\(\lambda_{8,X}=\lambda_8/\eta\), one has \(\deg P\le6\).
The paid original scalar contacts are exactly equivalent to
\[
     \int_0^1 R_7 f =\Theta[X^{-1}]\frac{P f}{S_7}
                                        \qquad(f\in P_6).
\]
Let \(X_y\) be any residual root of \(R_7\), distinct
from the seven matched clocks. Polynomial division gives
\[
 Q_6(X)=\frac{S_7(X)-S_7(X_y)}{X-X_y}\in P_6,\qquad
 J_y=\int_0^1\frac{R_7(X)}{X-X_y}\,dX .
\]
The latter is an ordinary polynomial integral, not a pole evaluation,
since \(X_y\) is a true root of \(R_7\). The actual new cardinal
integral is
\[
 I_y=\int_0^1\frac{L(X)}{X-X_y}\,dX
                      =\int_0^1R_7 Q_6+S_7(X_y)J_y .
\]
Substitute the proved degree-six moment functional in the first
term and use \(Q_6/S_7=(1-S_7(X_y)/S_7)/(X-X_y)\).
The coefficient of \(X^{-1}\) of \(P/(X-X_y)\) is \(P(X_y)\).
The other term has numerator degree at most six and denominator
degree eight, so that coefficient is zero. Hence
\[
                    I_y=\Theta P(X_y)+S_7(X_y)J_y .
\]
Neither \(S_7(X_y)\) nor a candidate \(J_y\) was divided out.

Put \(y=X_y/\eta\), with monic scaling
\(M_X(X)=\eta^5M(X/\eta)\), \(\Phi_X(X)=\eta^6\Phi(X/\eta)\).
The true ninth parameter in the **same** cofactor normalization is
\[
 \lambda_y=
       \frac{M(y)-I_y/(\Theta\eta^5)}{\Phi(y)}
       =\lambda_8-\frac{\eta^2(y-t)}{\Theta}J_y .
\]
Here \(\Phi(y)\ne0\) is precisely that the new receiver is
separated. The previously identified affine cardinal compatibility
thus factors by \(\Phi(y)\): a wrong \(\lambda\) cannot be repaired
by moving early labels or their \(\ell_4\). Forcing that factor
to vanish would merge the new receiver clock with an earlier proper site.

## Exact comparison at all three original receivers

The independent outward replay checks the actual scalar
\(\lambda_y\) at the three eligible non-anchor orientations in
\[
                  (-67,-66),\qquad (170,171),\qquad (-117,-116).
\]
The same three actual receivers have exactly two possible original
quotient-gate \(\lambda\)'s each, in
\[
             (.8,.9),(46,47);\qquad
             (-3.2,-3.1),(12,13);\qquad
             (7,7.1),(100,101).
\]
The singular determinant case is excluded in the pinned original
gate, before the comparison. All intervals are disjoint with strict
margins. Thus not even one gate candidate matches the true scalar
parameter. This holds independently of both low head equations
and any as-yet-unrealized forward restore; the weights may be
signed in the specified live distinct scalar chart.

Requires Python 3, python-flint, and the pinned exact ninth gate
with its transitive scalar and old formula dependencies.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
