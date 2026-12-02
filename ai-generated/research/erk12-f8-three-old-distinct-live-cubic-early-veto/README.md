# A live rank-one scalar cubic with one old correction fails the second scalar

This is a distinct local obstruction in the
[three-old eleven-distinct no-twin topology](../erk12-f8-three-old-distinct-first-two).
It does not assume cubic honesty. Use actual old clocks
\(0,u,1\), \(u\ne0,1\), with the older \(u\) raw row Euler
and the later old \(1\) **quadratically honest** from the
older \(u\) and origin, as in the first-two gate.
The two old signed pairs at these nonorigin clocks agree
internally. Both endpoint and negative columns are silent.
Use local reverse clock \(Y\), with genuine distinct nonzero
first two scalar labels \(s,t\), different from both real
later old-clock scalar mates. In particular \(s,t\ne1\),
\(s\ne t\), and \(u\ne0\).
The raw later old row being genuinely quadratic-dirty is
outside the argument.

Assume on all actual scalar nonendpoints \(d=\mathcal LY-Y^2/2\)
is zero. The actual \(\mathcal Ld=H\) is not scalar zero and
its scalar cofactor is the sole genuine cubic direction.
The scalar quartic rank is two, with its true cofactor
space spanned by that of \(H\) and its true clock prefix.
Assume there is **no second pure old correction through
four**: any actual nominal-zero combination of those
words with zero scalar cofactor has zero actual value
at the raw later old \(1\). No condition is imposed on
a silent endpoint receiving value. The older old-\(u\)
direction \(d\) is a genuine pure old response on all
readable histories. There is no fifth premise and no
full tableau or unrestricted bound asserted.

## Obtain the exact old ratio and the first scalar

At raw old \(u\), \(d=-u^2/2\) and \(H=0\).
At raw old \(1\), \(d=0\) and \(H=-u/4\ne0\),
from its actual \(1/(2u)\) tap into the older row.
On scalars the rank-one cubic gives
\[
           \mathcal LY^2-Y^3/3=\xi H .
\]
The same combination minus \(\xi H\) is scalar zero.
By the no-second-correction premise it vanishes at
raw old \(1\), whose actual pure deviation is
\(u/2-1/3\). Thus \(\xi=-2+4/(3u)\).
This is an earned scalar relation; the older raw
\(u\) value need not satisfy it.

At the first real scalar the only nonzero-clock
donors are those old \(u,1\).
Write their true taps \(\alpha_s,\beta_s\).
Since \(H_s=-u^2\alpha_s/2\), the original two
honesty/defect equations give
\[
 \alpha_s=\frac{s^2(3-2s)}{2u},\quad
 \beta_s=s^2(s-1),\quad H_s=\frac{u s^2(2s-3)}4 .
\]
The two real quartic deviations are
\(\mathcal L H=H F(Y)\) and
\(\mathcal LY^3-Y^4/4=H Q(Y)\) on scalars,
where \(F,Q\) are affine, by the true rank-two premise.
The zero \(H_s=0\) would force \(s=3/2\), but
then the genuine \(\mathcal L H(s)=\beta_s(-u/4)
=-9u/32\) is nonzero. It is ruled out before
any division by \(H_s\).

For the old \(1\), the actual \(H\) and its genuine
\(YH\) have the same value \(H_1=-u/4\).
The trace on the two-dimensional scalar direction
therefore acts by evaluation of the affine quotient
at one times \(H_1\), as proved by the absence of a
second pure old correction. Consequently the normalized
quartic targets at that actual old row are
\(F(1)=0,\ Q(1)=1/u-2u\), using the literal old taps.
Their values at the real first scalar are from its
true two taps, so
\[
 F(Y)=-\frac{Y-1}{2s-3},\qquad
 Q(s)=\frac{\alpha_s u^3+\beta_s-s^4/4}{H_s}.
\]
The distinct \(s,1\) and the live \(H_s\) justify
the affine interpolants; no real scalar \(L\)
is substituted for the older value.

## Actual two affine equations at the next scalar

Write \(h=H_t\), with no nonzero requirement.
Its old-\(u\) tap is \(\alpha=-2h/u^2\).
The actual remaining two nonzero-clock taps
\(b,c\) at old \(1\) and \(s\) must solve
\[
 b+sc=t^2/2+2h/u,\qquad
 b+s^2c=t^3/3+4h/(3u).
\]
Their determinant is \(s(s-1)\ne0\).
The other true quartic equations are
\[
 bH_1+cH_s=h F(t),\qquad
 \alpha u^3+b+s^3c=t^4/4+h Q(t).
\]
After eliminating just \(b,c\) with the two actual
equations above, their residuals have live denominators
\(12(2s-3)\) and \(12u(2s-3)\).
The undivided affine numerators are
\[
\begin{split}
 C_0&=-4(2s^2-s-3t)h+
        t^2u(2s-3)(2st-3s-t),\\
 C_1&=-4(4s^2-3st-5s+3t)h+
        t^2u(2s-3)(4st-6s-3t^2+4t).
\end{split}
\]
Their exact undivided degree-one resultant is
\[
 \operatorname{Res}_{h}(C_0,C_1)
     =-36\,t^2u(s-t)^2(2s-3)(t-1).
\]
It is nonzero by the origin, distinctness and
separate honest-first guards. No individual
\(h\)-coefficient, or \(h\) itself, is divided.
Therefore the true second scalar cannot exist,
even if \(H_t\) could have been zero.

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
Python 3 and SymPy. The symbolic replay regenerates
the original two residuals and guards, and checks the
undivided resultant in both forms.
