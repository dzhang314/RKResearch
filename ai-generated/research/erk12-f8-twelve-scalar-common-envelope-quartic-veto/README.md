# The shared affine defect envelope cannot pay the original quartic stage

Keep the
[twelve-label, two-old-pair Euler relay](../erk12-f8-twelve-scalar-euler-relay-nine),
with canonical F8, all ten distinct real nonendpoint labels and
live actual cardinal masses, and earlier old \(a\) at the same
physical reverse clock as the final scalar \(L\). There is no
rough twin; the old origin is available and the scalar endpoint
columns are silent. Normalize \(Y=T/a\), so the old Euler donor
has local clock one. The intermediate singleton rows strictly
read the old donors and genuinely earlier singleton rows.

Assume the **shared** cofactor envelope of the
[separate linear rank note](../erk12-f8-twelve-scalar-euler-relay-rank)
in its original quadratic, cubic and quartic portions:
\(H=d=\mathcal LY-Y^2/2=D/g\) on the actual scalar labels, with
\(D\) affine and \(H_a=-1/2\). Actual cubic excesses of
\(\mathcal LY^2,\mathcal LH\) are \(H\) times affine functions.
Actual quartic excesses of \(\mathcal LY^3,\mathcal L(YH)\)
are \(H\) times quadratics. The \(L\) row and the old \(a\)
have the same actual low values. Then these original quartic
payments are impossible. This does not exclude an additional
independent cubic cofactor outside the shared envelope, another
chronology, or general width twenty. The exact cubic/order-nine
control itself is not contradicted.

## Live first cubic solve

Let \(s,u,t\) be the first three genuine singleton labels after
the earlier Euler donor, and let \(A=H_s\). They are distinct
nonzero clocks distinct from one. The only nonorigin tap at \(s\)
is \(r=s^2/2+A\). If \(A=0\), the actual cubic
\(\mathcal LH(s)=-r/2\ne0\) contradicts the required shared envelope.
Thus \(A\ne0\). The genuine affine cubic target functions are
\[
 E(Y)=\frac23+\frac{Y-1}{s-1}
             \left(\frac{r-s^3/3}{A}-\frac23\right),\qquad
 F(Y)=-\frac{Y-1}{s-1}\frac{r}{2A}.
\]
At \(u\), the two nonorigin taps \(x,b\) into old \(a\) and
\(s\) must satisfy
\[
 x+s b=u^2/2+H_u,\quad x+s^2 b=u^3/3+H_uE(u),\quad
 -x/2+A b=H_uF(u).
\]
Use the first two live equations to eliminate \(x,b\). The
last one is affine in \(H_u\) with rational numerator \(n+dH_u\).
The exact resultant in \(A\) of \(n,d\), up to sign, is
\(48s^6u^5(s-1)^4(s-u)(u-1)^2\), a live product.
Thus an original compatible row cannot have \(d=0\).
It has \(H_u=-n/d\). Moreover \(H_u=0\) would require its
original \(\mathcal LH,\mathcal L(YH)\) both zero. Their
input matrix on the only two nonorigin taps is invertible
(\(H_a=-1/2,A\ne0,s\ne1\)), forcing \(x=b=0\) and
contradicting \(\mathcal LY(u)=u^2/2\).
Thus \(H_u\ne0\), and the numerator factor
\(N=-4Au+6A+3s^2-2su\) is live because
\(n=-Au^2(s-1)N\).

## The genuine rank-loss possibilities

If \(2A+s^2=0\), then \(E(Y)=2Y/3\) and \(F(Y)=0\).
On the old donor and \(s\), \(H=-Y^2/2\). Strict induction
over the remaining actual singleton rows now gives
\(\mathcal LH=-\mathcal LY^2/2=0\), so the true cubic pure
payment gives \(H_y=-y^2/2\) at every subsequent nonendpoint.
The final \(L\) has the same old \(H\). If \(2A+s=0\), then
\(F(Y)=(Y-1)/2\). In this case the same strict induction
using \(\mathcal LH=-\mathcal LY/2\) gives \(H_y=-y/2\)
on every actual nonendpoint.

Both cases contradict the actual continuous cardinal rule.
Indeed \(g_i y_i^j\) would be affine at all ten labels
(\(j=2\) or \(1\) respectively). Multiplying by \(a^j\) and
applying the ten-node leading-coefficient identity would give
\(\int_0^1 T(T-1)T^j\,dT=0\). The actual values are
\(-1/20\) and \(-1/12\), respectively. Only exact scalar
interpolation is used; discrete masses need not be positive.

## The two undivided quartic equations

On the literal prior three donors \(1,s,u\) the original
nonorigin \(Y,Y^2,H\) frame has determinant
\[
                 \frac{u(2A+s)(2A+s^2)^2(s-u)(u-1)}{2d},
\]
which is live by the prior dispatch. The \(t\) row therefore
has a unique affine-in-\(H_t\) solution of the three cubic
targets. The two quartic polynomials are uniquely interpolated
from the actual normalized values of \(\mathcal LY^3-Y^4/4\)
and \(\mathcal L(YH)\) at \(1,s,u\), where \(H\) is live.
Substituting the affine \(t\) row in these two original tests
gives two affine equations in \(H_t\). Their undivided
cross determinant is
\[
               -\frac{t^2(2A+s^2)(s-t)(t-1)(t-u)^2}{4N}.
\]
It is nonzero under the actual distinct clocks and the
previous guards. No division by \(H_t\) or by a potentially
zero individual quartic coefficient is used at this final
step. This is the claimed scoped structural obstruction.

## Reproduce

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
Python 3 and SymPy; the original equations and exact
characteristic-zero determinants are regenerated.
