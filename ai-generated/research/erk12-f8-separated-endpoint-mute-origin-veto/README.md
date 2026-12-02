# The separated-endpoint F8 with a genuinely mute reverse origin fails at the third scalar

This excludes order twelve in the separated-endpoint F8
topology with only one old Euler ear and an actually zero
receiving reverse \(T=0\) scalar. It is compatible with
the independent [exact 20-stage order-ten control](../erk12-f8-separated-endpoint-ten).
The veto uses original words through length four; it
does not use the fifth contact or a full-rank hypothesis
on a disputed donor matrix. An actual active receiving
origin is **not** included.

## Actual hypotheses

Take a real strict forward F8 with the genuine through-ten
eligible source spans specified in the
[separated-endpoint source proof](../erk12-f8-separated-endpoint-fifth-contact).
Use the signed transpose with the \(I-TE\) attachment,
eleven distinct real scalar labels including both endpoints,
and live cardinal numerators at the nine nonendpoints.
The genuine scalar \(T=0\) has an actual zero reverse row,
so no nonconstant word is observable from it. The scalar
\(T=1\) is a silent reverse donor. The only available old
reverse profiles are a true origin and its one Euler ear
at nonzero physical reverse clock \(a\). Equal signed copies
of each old history cause no new profile; their original
taps can be aggregated. The old histories precede the
scalar receivers. All literal folds used to obtain width
twenty are the original row folds, not clock aliases.
No positivity or interval ordering of labels is imposed,
and an early scalar can match the old Euler clock without
affecting this argument.

Use local \(Y=T/a\) and the corresponding reverse primitive
\(\mathcal L\); the old Euler clock is one. Let
\(d=\mathcal LY-Y^2/2,\ e=\mathcal LY^2-Y^3/3,\ f=\mathcal Ld\)
on the actual histories. The [true order-twelve degree tests](../erk12-f8-separated-endpoint-fifth-contact#actual-scalar-debts-and-the-extra-cofactor)
force quadratic honesty at every scalar nonendpoint.
The cubic cofactors after multiplication by \(\gamma_i/Y_i\)
are constant, and the quartic cofactors after that same
multiplication are affine. This uses true source ranks at
orders eight through ten, not the fixed mesh of the control.
Before any scalar receives, \(d\) is zero at the origins
and equals \(-1/2\) at the actual old Euler; the old \(f\)
is zero. These are the genuine physical predecessor values.

## The first two real nonzero scalars

Write \(s,t\) for the first two genuine nonendpoint
clocks in causal order. As the first can only pay its
quadratic moment from the old Euler, its actual Euler tap
is \(s^2/2\). It has \(f_s=-s^2/4\ne0\) and
\[
                 e_s/f_s=\ell=\frac{4s-6}{3}.
\]
The cubic cutoff gives \(f=(Y/\gamma)\,F\) with live
constant \(F\) and \(e=\ell f\) on all nine nonendpoints.
At \(t\), solve the two original equations for the true
taps \(x\) on the old Euler and \(y\) on the first scalar:
\[
 x+sy=t^2/2,\qquad (1+\ell/2)x+s^2y=t^3/3.
\]
The coefficient determinant is \(s^2/3\). This gives
\[
 x_t=\frac{t^2(3s-2t)}{2s},\qquad
 y_t=\frac{t^2(t-s)}{s^2},\qquad
 f_t=-\frac{t^2(3s-2t)}{4s}.
\]
In particular \(3s-2t\ne0\): \(f_t\) is nonzero by its
actual constant cofactor and live scalar ratio. The
opening scalar ratio is exactly
\(\gamma_t/\gamma_s=s^2/[t(3s-2t)]\).

The fourth cutoff makes
\((\mathcal L f)/f\) and
\((\mathcal L Y^3-Y^4/4)/f\) affine at the
nonendpoint sites. The first is
\[
                  \frac{s}{3s-2t}(Y-s)
\]
from the first two actual rows
(\(\mathcal L f(s)=0,\ \mathcal L f(t)=y_t f_s\)).
Call the second \(P(Y)\). Its unique affine interpolation
uses \(P(s)=s^2-2\) and
\(P(t)=(x_t+s^3y_t-t^4/4)/f_t\).
No real fourth read has been substituted by a nominal
defect unsupported on these literal stages.

## Original third-row inconsistency

At the next real distinct nonendpoint \(w\), the only
effective nonorigin channels are the actual old Euler and
the actual two earlier scalars \(s,t\). Origins, including
the mute separate scalar, have zero in every nonconstant
input relevant here. For the three real taps the four
equations \(d_w=0\), \(e_w=\ell f_w\),
\(\mathcal L f(w)=k(w-s)f_w\) and
\(\mathcal L Y^3(w)-w^4/4=P(w)f_w\) have
augmented matrix
\[
 \begin{pmatrix}
 1&s&t&w^2/2\\
 2s/3&s^2&t^2&w^3/3\\
 k(w-s)/2&f_s&f_t&0\\
 1+P(w)/2&s^3&t^3&w^4/4
 \end{pmatrix},\qquad k=s/(3s-2t).
\]
Its exact determinant before any donor-pivot division is
\[
           \frac{s^2tw^2(s-t)(s-w)(t-w)^2}{8(3s-2t)} .
\]
It is nonzero for live nonzero distinct original scalar
clocks, even when the first three rows' donor determinant
vanishes. No real sign assumption, rational-height cutoff,
or numerical test enters the contradiction.

`SYMPY_GROUND_TYPES=flint python3 -B verify.py | cmp - verify.log`
and `sha256sum -c MANIFEST.sha256` reproduce the exact
rational-function identities.
