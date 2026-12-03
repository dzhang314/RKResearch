# The canceled fourth-clock denominator at a true double pole

Keep the real restored three-copy fold and the
[projective fourth double-pole setting](../dirk14-three-copy-diffuse-projective-double-pole-cap/README.md):
actual \(a_2,a_4\ne0\), distinct earlier physical labels \(0,1,r,u\)
with live weights, separated fourth proper \(v\), and original
\(J_0(v)=S_0(v)=0\). Also retain the unmatched height guards
\[
                   (r-6t)(r^2-6t)(r^3-6t)\ne0,
                    \qquad t=G_r/w_r .
\]
This leaf takes **\(V_7=0\)**, where \(V_7\) is the denominator
factor of the rationalized fourth clock \(-b_4/(2a_4)\).
There is still a finite actual \(v\), because the original
\(a_4\ne0\); a pole of rationalized coefficients need not be a
pole of the measured root. No assumption on the fourth weight
or the conjugate third height is made.

The result is \(\delta=0\), so the already verified projective
obstruction excludes the sixth reverse row. This does not
address matched heights or a changed old bank.

## Guarded scaled norms

Write \(k=G_u/w_u\) for the actual live third height, and retain
\[
                 J=J_0(v)/v^3,\qquad S=kS_0(v)/v,\qquad D=k\delta/v .
\]
They are original finite values, the first two because \(v\)
is physically separated, the third by its separate projective
denominator check. Their generic quadratic coefficient expressions
are in the basis \(1,k\). Let the bar denote the algebraic
involution \(k\mapsto-\ell-k\) for the monic third quadratic
\(k^2+\ell k+c\). It does not identify a second physical stage.

Although raw \(\overline J,\overline S\) need not be finite,
the exact identities
\[
 J\,V_7^2\overline J=V_7^2\operatorname{Norm}(J),\qquad
 S\,V_7\overline S=V_7\operatorname{Norm}(S)
\]
have finite coefficients: the scaled conjugates and scaled
norms use only original guarded denominators. The executable
checks this directly. Thus at the actual physical zeros, both
scaled norms vanish, without requiring a finite value of
either *unscaled* conjugate. Their reduced numerator factors
outside the clock/height guards are
\[
                  C_7 J_7,\qquad C_7 R_9
\]
respectively, where \(C_7,J_7,R_9\) are the exact normalized
factors in the [common pole proof](../dirk14-three-copy-diffuse-common-pole-factor-cap/README.md).
If \(C_7\ne0\), the three polynomials \(V_7,J_7,R_9\)
must all vanish. The gcd of their three pairwise \(u\)-resultants
has only the factor \(r^3-6t\), impossible by the original chart
guard. Therefore \(C_7=0\).

## Original orientation without rationalized division

For each \(J,S,D\), take the same two finite polynomial
coefficient numerators and common denominator as in the common
pole proof. Both denominators for \(J,S\) have a factor \(V_7\).
The identities expressing the coefficient-pair values as the
common denominator times the **original finite** \(J,S\) values
specialize after clearing original denominators, not by dividing
by the common coefficient denominators. Thus both cleared pairs
kill the actual \((1,k)\) when \(V_7=0\).

The two exact coefficient crosses with \(D\) are divisible by
\(C_7\) by the preceding common-factor proof, with no \(V_7\)
in that polynomial assertion. If either cleared pair is
nonzero at the actual \(r,t,u\), these crosses force the cleared
\(D\) pair to kill the same \((1,k)\). If both pairs are zero,
the same four resultant equations and the same rank-zero proof
force both \(D\) coefficients zero. That part of the earlier
proof uses only the already retained \(r,u\) separation and the
three unmatched height factors. In either case the common
denominator of \(D\) uses only original physical factors and is
live, so \(D=\delta=0\). The original projected live/erased
dispatcher now applies unchanged.

## Exact replay

The executable pins and reruns
`5f1cddaa` for the common coefficient crosses and rank-zero
case, independently rechecking the two scaled norm denominators,
their numerator factors, and the three-way resultant gate.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python -B replay.py | diff -u expected.txt -
