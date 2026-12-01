# Exact quadratic for the first shared reader and a collision-free next gate

This applies to the live, rank-two, clean-\(p\)-twin prefix of the
[published exterior first-reader root](../erk12-f8-clean-moving-first-t-root),
and permits moving its early \(s,u\).
It keeps the original physical chronology \(p_1,s,u,p_2,t\).
These are two projected receiving gates, not a statement of ordinary order.
The first-reader reduction does not assume positivity of scalar output weights
or an interior clock.
All labels used in an interpolation must be distinct, with the original
nonzero early and mesh denominators live.

## Two clock-independent primitives

Use the local units \(p=1\), with actual physical clock \(Y/\tau\).
Write \(y_0,y_1,y_2=1,s,u\), \(D(Y)=Y(Y-1)\) and \(G(Y)=Y^3-Y\).
The true early dirty and pure actions are \(d_i,P_i\).
Their weighted products \(g_i d_i,g_iP_i\) are affine in \(y_i\),
with \(g_i\) the unnormalized physical quadrature cofactor integrals.
The actual reader construction fixes \(g_t d_t,g_tP_t\) by these very
same affine extensions. For a genuine input \(f\) of the two tested
\(\ker\chi\) directions, write \(\Phi_i\) for its paid old contribution.
It is zero in the first direction and the fixed two-action combination
\((d_p+1/6)P_i-(P_p-1/4)d_i\) in the second.
Choose \(\alpha,\beta\) so \(\alpha D+\beta G\) has the two
values \(f(y_i)-\Phi_i\) at \(s,u\).
This two-by-two system has determinant \(D(s)D(u)(u-s)\).
Write \(q=f-\alpha D-\beta G\), with \(Jq(Y)=\int_0^Yq\).

By the original \(D,G\) raw-tap equations the compensated reader
response, through \(t\), is
\[
          -Jq(y_i)-\alpha d_i+\beta P_i .
\]
Thus the last two terms cancel *exactly* on multiplying by \(g_i\)
and testing against the quadratic interpolant from \(1,s,u\):
their original profiles are affine, not additional new readings.

For \(f=Y^2(Y-1)(Y-t)\) one gets
\(q=Z=Y(Y-1)(Y-s)(Y-u)\):
the needed subtraction is \(D(Y)[(s+u-t)Y-su]\).
For the exposed quadratic \(f=f_0\) on \(0,1,t\), one gets
\(q=H\), the unique cubic with \(H(0)=0\) and
\(H(y_i)=(d_p+1/6)P_i-(P_p-1/4)d_i\) at \(1,s,u\).
These polynomials are independent of the trial \(t\).
The third earlier input \(Y(Y-1)(Y-t)\) reduces to zero and
uses only the affine extensions, as expected of the absent-column direction.
For either \(U=Z,H\), set \(R_U\) to the quadratic through the
actual \(g_i JU(y_i)\) at \(1,s,u\). The two original equations are
\[
                     g_t JZ(t)=R_Z(t),\qquad
                     g_t JH(t)=R_H(t).
\]
The cofactor vector \((g_p,g_s,g_u)\) changes only by common nonzero
scale when the trial \(t\) changes in the physical quartic system:
\(g_i d_i\) is proportional to \(\tau-y_i\), and both sides are live.
Hence the preceding elimination uses a fixed projective \(R_Z,R_H\).

The degree-at-most-seven eliminand
\(R_H JZ-R_Z JH\) is divisible by
\(Y^2(Y-1)(Y-s)(Y-u)\).
The origin contributes twice because the two primitives start in
degree at least two. Each of \(1,s,u\) contributes its distinct
interpolation root. So every permissible \(t\) solves a polynomial
of degree at most two, calculated from the earlier \(s,u\) geometry.
This is a **necessary filter**, not a substitution for the two
individual equalities with the actual physical \(g_t\).
In particular if one primitive vanishes, its own interpolant must
vanish; if both vanish both interpolants must vanish separately.
The quotient can drop degree or vanish outright. No certification
or exclusion is inferred from an unguarded division by its leading
coefficient.

## Original next-reader compatibility without collision roots

For a next effective \(v\), either \(r\) itself or before \(r\), the
additional predecessor coefficient is the true \(v\leftarrow t\) tap.
After the same elimination of the \(s,u\) coefficients its new
contribution on \(q\) is proportional to \(q(t)-\Phi_t\) of that direction.
For \(Z\) this slope is \(Z(t)\), necessarily nonzero at the distinct
nonzero clocks of this chart. Form
\[
  q=H-\frac{H(t)-\Phi_t}{Z(t)}Z,\qquad P(X)=Jq(\tau X).
\]
This exact combination cancels the new tap. The two original next
equations are compatible if and only if the resulting one equation
holds: the \(Z\) direction gives the unique actual new tap, then this
combination checks the other. This assertion is only about these two
equations, not any additional original rooted requirements.

Let \(N(X)\) be the monic product of all ten actual physical
scalar clock factors, and put \(E_5(X)=\prod_{i=p,s,u,t,v}(X-x_i)\)
where \(x_i=y_i/\tau\).
From the first-reader equations the values \(g_i P(x_i)\) at the
first four of these coordinates lie on a quadratic.
The degree-four divided difference on all five labels is zero exactly
when the fifth value joins that same quadratic.
It is exactly the integral
\[
                    \int_0^1 P(X)\,\frac{N(X)}{E_5(X)}\,dX .
\]
Indeed \(g_i=\int_0^1 N(X)/(X-x_i)\,dX\) in monic normalization.
Interpolate \(P\) at the five distinct labels and integrate its
Lagrange formula times \(N/E_5\). The interpolation error
is a constant times \(E_5\), since \(\deg P\le5\).
That error integrates to zero by the actual nodal moment
\(\int_0^1 N=0\).
The displayed expression is a product of two degree-at-most-five
polynomials and has removed the four automatic collision factors.
It does **not** assert equations at a colliding stage.

## Replay and limited fibre checks

The verifier first reconstructs the two original residuals independently
on four exact rational trial clocks, verifying equality to these primitive
forms and the same monic quadratic quotient. It then uses the audited
outward box of the published first-\(t\) root. An independent physical
integral of the product above has strictly alternating signs across
its four available labels and agrees with the normalized original
quadratic difference in each case. These signs are of the *divided*
residual, not the earlier signed two-by-two determinant.
Finally, at this exact fixed \(s,u,\delta_u\) the second distinct
quadratic root is near local \(0.5444454010\).
The original quartic solve at that other clock has guarded pivots, and
both original first-\(t\) residuals are strictly nonzero.
This last test excludes the other first-\(t\) possibility at that
particular early geometry, not at varied \(s,u\).

Python 3 and python-flint; the pinned first-root sibling is required
(or give its directory by `RK_FIRST_T_PACKET`).

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
