# The odd trace closes the relaxed center moment at first radius squared 3/7

Strengthens the
[two-moment double-center cap](../dirk14-seven-old-late-origin-center-moment-cap/README.md):
drop its extra even late-center moment entirely. Keep the same
7+13 fold, two zero-mass first-forward raw helpers, exact size-six
restores, \(D_0=0\), actual \(D_1=d=(w_*/2)e_*\) at the last live
origin, and the max-child-seven order-fourteen family. The proper
forward chronology is still the pair \(U=\pm\sqrt{3/7}\), the early
center, the six arms of a monic cubic \(P(U^2)\), and the later
center, where \(U=2(1-c)-1\). Assume strict distinct proper arm
sites with live cardinal-integral weights, apart from the
intentional center repeat. The origin and center splits can
vary. There is no assumption on the order of the later arms and
no prescribed tie or support for \(D_2\).

## Scalar and fourth contact reduce the geometry to one parameter

Write \(P(Y)=Y^3-sY^2+tY+\gamma\) and \(A(Y)=Y(Y-1)(Y-3/7)\).
Scalar precision thirteen gives \(I(AP)=0\) with \(I(Y^m)=1/(2m+1)\).
It forces \(t=10s/11-105/143\), regardless of \(\gamma\).
The true chronology-forced fourth contact from the preceding
cap still applies: if the first arm's square is \(R\), then
\(I(Y(Y-1)^3 P(Y)/(Y-R))=0\). That derivation used the two
primitives of \(z_0,z_1\), not the placement of the even center
numerator. The scalar and chronology equations give
\[
 s=\frac{143R^2+39R-90}{143R-91},\qquad P(Y)=(Y-R)
 \big(Y^2+(R-s)Y+R^2-sR+t\big).
\]
At \(R=7/11\) the original equation has residual \(-80/1573\)
and has no solution. Thus this denominator is genuinely live.

## The still-odd support read forces both densities to vanish

Let \(h=N^\top d\). Exact ordinary order twelve would imply
\(h,D_2\perp Z_9\). With the same two actual test vectors
\(z_0=(1-U^2)U(U^2-3/7)\) and \(z_1=Uz_0\) with zero helper
coordinates, causality and the seven retained adjoint moments
force fixed outputs \(Y_j=Nz_j\) on the final six arms and
later center. The even output at the late center need not be
zero. However \(z_1\) is still even of integral zero, so
\(Y_1\) is odd on the paired arms and zero at the later center,
by reflection of the seven-site cardinals.

After pooling the physical center pair, each of \(h,D_2\)
has proper density \(a+bU\) over the nine distinct proper
sites, since it annihilates \(B_2P_6\). The reciprocal
cardinal factors \(\mu_i\) are even on the arms. The true
unary and one-leaf-padded readouts force
\[
 v^\top Y_1=(Uv)^\top Y_1=0
 \quad\text{for }v=h,D_2.
\]
The polynomial and helper parts of those residuals lie in
the already-paid shallow shell. The two equations have
values \(bT\) and \(aT\), respectively, with the *same*
odd trace \(T\) on the actual arm columns.

Its quadratic-quotient trace calculation is the second
displayed trace in the previous cap. Over the rational
function field in \(R\) it gives the cross-multiplied identity
\[
 (6292R^2-5720R+580)T=429(11R-7).
\]
This identity extends to every guarded specialization:
one can write the trace using the inverse of multiplication
by \(7P'\Theta\) modulo the monic cubic, where
\(\Theta(v)=I(A P(Y)/(Y-v))\). The determinant is live at
every specialization with simple roots and live scalar
cardinals; take the adjugate instead of dividing by a
specialized Euclidean pivot. Only \(R=7/11\) was divided
out in writing \(P\), and is already excluded before
division. In particular a zero prefactor on the left
cannot create a missing case: the right side is nonzero.

Thus \(T\ne0\) and both covectors vanish on the noncenter
proper sites. At the last such site with reverse clock
\(0<y<1\), \(h_y=0\) removes the late origin tap. The true
\(D_0,D_1,D_2\) in this column would then integrate every
quadratic on self and the later center \(X=1/2\), impossible
for \((X-y)(X-1/2)\), whose integral is
\(y^2(1/4-y/6)\ne0\). Moving the first pair square away
from \(3/7\), or changing the chronology/localization,
is not addressed by this argument.

    python3 -B replay.py | diff -u expected.txt -
    sha256sum -c SHA256SUMS
