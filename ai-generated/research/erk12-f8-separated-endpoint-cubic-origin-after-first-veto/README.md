# A quadratically honest cubic origin after the first scalar still fails at the third nonzero row

This closes the distinct one-old nonzero-history,
ten-active-scalar separated-F8 chart when the genuine
reverse \(T=0\) receiver is immediately after the first
nonzero scalar and every active scalar is quadratically
honest. The origin's actual cubic defect is live and
the scalar cubic span genuinely has rank two. It is
not the earlier mute-origin obstruction and does not
close the chronology with two nonzero predecessors
before the active zero, or a nonzero scalar quadratic
mode. No overall 20-stage stage-count claim follows.

## Literal scope and the original cubic ratio

Use the actual active separated F8 bottom spaces and
real signed physical fold assumptions of the
[fifth contact theorem](../erk12-f8-separated-endpoint-fifth-contact).
There are eleven distinct scalar labels including
both endpoints, hence ten genuine active non-\(1\)
reverse labels. The actual nonconstant old histories
before the scalars are only a true Euler at local
clock 1, and signed copies of the true origin/Euler,
which can be aggregated on readable old inputs.
Use local \(Y\) and real reverse primitive \(\mathcal L\).
Assume the genuine quadratic defects
\(d=\mathcal LY-Y^2/2\) vanish on all active scalar
sites. The real order-twelve cutoff gives affine
scalar cofactors for the original cubics
\(e=\mathcal LY^2-Y^3/3,\ f=\mathcal Ld\),
and quadratic scalar cofactors for fourth words.
The scalar ratios \(\gamma_i\) are live; take
\(\gamma_s=1\) and \(R_i=1/\gamma_i\).
The active zero occurs after the first nonzero \(s\);
its literal tap into \(s\) is nonzero, say \(v\).

At the true first \(s\) all quadratic honesty comes
from the actual old Euler tap \(s^2/2\).
Thus \(f_s=-s^2/4,\ e_s=s^2(3-2s)/6\).
At zero the old Euler tap is \(-sv\), so
\(f_0=sv/2\ne0,\ e_0=s(s-1)v\).
The original cubic function
\[
                     e-2(s-1)f-\tfrac23d
\]
vanishes on the true old Euler and origin, and on
actual scalar zero. At \(s\) its value is \(s^3/6\).
Its affine cofactor is therefore \((s^2/6)Y\).
It follows that \(Y R\), extended by zero on both
readable old histories, is a **genuine** cubic
input combination. It is independent of the
actual \(f\) profile because \(f_0\ne0\).

Let \(t\) be the next nonzero scalar. In the original
\(Y,Y^2,d\) inputs, active zero contributes nothing.
By the true linear \(Y\) reading, the \(Y^2\) and \(d\)
readings satisfy
\(e_t-2(s-1)f_t=s t^2/2-t^3/3\).
Comparing with the genuine cubic combination gives
\[
                           \gamma_t=\frac{s^2}{t(3s-2t)} .
\]
The original equation forbids \(3s-2t=0\) because
\(s,t\) and scalar cofactors are live. No comparison
to an unverified nonconstant derivative is used.

## Two actual fourth words at the third nonzero receiver

At the next distinct nonzero scalar \(w\) and its prior
readable nonorigin donors, consider \(g=\mathcal LY^3-Y^4/4\)
and \(h=\mathcal L(YR)\). The active zero has vanishing
\(Y,Y^2,Y^3,d,YR\). On the other three donors, old Euler
and actual \(s,t\), the literal relation
\(Y^3=(s+t)Y^2-stY-2(1-s)(1-t)d\) holds.
For the true \(YR\) input on the same donors, one has
\[
 YR=A Y+B Y^2+2(A+B)d,\qquad
 A=2t/s,\qquad B=(s-2t)/s^2 .
\]
Indeed \(R_s=1\) and \(R_t=t(3s-2t)/s^2\), and the
\(d\)-correction makes the value zero on the real old
Euler. No tap into actual zero affects either of these
two identities, though it may affect other fourth words.

Consequently the original scalar fourth cofactors
of \(g,h\), after subtracting explicitly affine terms
from already paid \(e,f\), must be the quadratic
interpolants of \(\gamma_i G(Y_i)\) and
\(\gamma_i H(Y_i)\) on \(0,s,t\), where
\[
 \begin{split}
    G(Y)&=(s+t)Y^3/3-stY^2/2-Y^4/4,\\
    H(Y)&=A Y^2/2+B Y^3/3.
 \end{split}
\]
The identities are equally valid on those earlier
receiving rows due to actual chronology. Denote the
two interpolants \(P_G,P_H\).
At \(w\), the two original requirements
\(\gamma_w G(w)=P_G(w)\), \(\gamma_w H(w)=P_H(w)\)
give the undivided cross
\[
                G(w)P_H(w)-H(w)P_G(w)
                     =\frac{s\,w^3(s-w)(t-w)^2}{4(3s-2t)} .
\]
It is nonzero for the true nonzero/distinct scalar
abscissae. This argument does not divide by either
fourth read, any donor determinant, or an old/actual
clock difference. It covers all signed/exterior
label choices in this precise chronology.

`SYMPY_GROUND_TYPES=flint python3 -B verify.py | cmp - verify.log`
and `sha256sum -c MANIFEST.sha256` check the original
small interpolation identity in characteristic zero.
