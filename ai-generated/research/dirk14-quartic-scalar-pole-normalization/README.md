# Factor the old Lobatto and late height poles out of the quartic scalar solve

This is an exact **scalar regularization**, not a new reverse
row or width claim. It applies inside the separated
[eight-old quartic decoder](../dirk14-eight-old-quartic-moving-boole/README.md),
including the
[opposite signed old normalization](../dirk14-eight-old-quartic-opposite-a/README.md).
It gives a normalized replacement for a determinant that
vanishes automatically on a forbidden scalar pole. It
also isolates a separate normalization for vanishing
prescribed heights. It does not classify physical charts
that deliberately change the support or use a vertical
instead of diffuse height.

## Actual old moment factor

Let $B=(X-X_b)(X-X_*)$ with distinct numerical old sites
$X_b=1-s$, $X_*=1-as$, $0<a<1$ and $s\ne0$.
Let $\mu=X(1-X)$ and $W=-\mu B$. Write $G_j$ for
the monic shifted $(1,1)$ Jacobi polynomials and $N_j$ for
their positive squared norms under $\mu\,dX$. Keep the
actual signed $4\times4$ Gram matrix of $W$ live.
The monic $L_0\in P_4$ with $\int W L_0P_3=0$ is then
unique. Its product $B L_0$ has the exact form
\[
   B L_0=G_6+c_5G_5+c_4G_4 .
\]
This follows from orthogonality through degree three.
The $2\times2$ evaluation matrix for $G_5,G_4$ at
$(X_b,X_*)$ is invertible iff the signed Gram is live:
a vector in its kernel is such a polynomial divisible
by $B$, with quotient in $P_3$ annihilated by that Gram;
conversely multiply a nonzero signed Gram kernel by $B$.
Denote this evaluation determinant by $D$.

At the actual old Jacobi equation put $g=G_6(s)$ and
$\kappa=\rho/a$, so $G_6(X_b)=g$ and
$G_6(X_*)=\kappa g$ by reflection. Solving those two
literal evaluation rows gives $c_4=g\widehat c_4$,
$c_5=g\widehat c_5$, where
\[
 \widehat c_4=\frac{G_5(X_*)-\kappa G_5(X_b)}D,\qquad
 \widehat c_5=\frac{\kappa G_4(X_b)-G_4(X_*)}D .
\]
Thus the two genuine scalar constants
$C_j=-\int_0^1 W L_0 X^{4+j}$ satisfy
$C_j=g\widehat C_j$ for $j=0,1$, with
\[
 \widehat C_0=N_4\widehat c_4,\qquad
 \widehat C_1=N_5\widehat c_5+(5/2)N_4\widehat c_4 .
\]
The $5/2$ is the $X^4$ coefficient in $X^5-G_5$.
The two hatted constants cannot vanish together, since
their invertible evaluation system has RHS $(-1,-\kappa)$.
No division by the potentially small $g$ was used to
construct them. A live free-height amplitude $\alpha$
on the customary first pivot still requires the relevant
hatted constant and coefficient to be live; a polar first
pivot must be handled by the original two equations.

If $C_0=C_1=0$, then $c_4=c_5=0$, so the scalar old/filler
hull $W L_0$ is exactly $X(X-1)G_6$. Conversely if both
old sites are distinct roots of $G_6$, the same formula
holds. Both old orientation feet then vanish. The
eight Lobatto numerical sites are combined with the five
prescribed early proper labels before any weight division.
If those latter labels are distinct and off the Lobatto
support, their true scalar cardinal numerators are all
zero by the exact $G_6$ moments. Equivalently degree
thirteen quadrature gives the Lobatto weights and zero
on all five extra labels. Thus this old-foot pole is
not an all-live scalar attachment.

These signed Gram matrices can in fact stay invertible
at the excluded poles: at each root of $G_6$ the
three-term recurrence gives $G_4=(X-1/2)G_5/\beta_5$ with
$\beta_5>0$, and $G_5$ is nonzero there. Any two distinct
such roots therefore have $D\ne0$. With $0<a<1$ and
positive $s$, the common-foot zeros are exactly the
fifteen choices of a smaller $as$ root and bigger $s$ root
among the six positive $G_6$ roots, before applying any
further constraint on the moving old bank. All the poles
are excluded by the actual $g$ guard in the live chart.

## Joint height normalization, without following either false zero

For the five prescribed proper late normalized labels
$Y_i$ let $E_Y$ be their monic hull, $h_i$ their actual
nonzero pooled heights, and $\eta\ne0$ the late scale.
Their scalar cofactor moments are
\[
 m_j=\eta^j\sum_i\frac{Y_i^{j+1}}{h_iE_Y'(Y_i)}.
\]
Write $\Pi=\prod_i h_i$ and form the polynomially cleared
$\widetilde m_j=\Pi m_j$ by replacing each $1/h_i$ with
$\prod_{k\ne i}h_k$ in the sum. Let $\widetilde V\in P_3$
be determined by the same four live signed Gram rows
with right side $\widetilde m_0,\ldots,\widetilde m_3$.
Set
$\widetilde A_j=\int W\widetilde V X^{4+j}
                   -\widetilde m_{4+j}$, $j=0,1$.
On the actual live-foot, nonzero-height sheet put
$\gamma=\alpha/(g\Pi)$. The original six scalar equations
are exactly
\[
  L=L_0+g\gamma\,\widetilde V,\quad
  \alpha=g\Pi\gamma,\qquad
  \gamma\widetilde A_0=\widehat C_0,\quad
  \gamma\widetilde A_1=\widehat C_1.
\]
Thus solve
$\widehat C_1\widetilde A_0-\widehat C_0\widetilde A_1=0$
with a live normalized pivot. The raw scalar determinant
was $g/\Pi$ times this expression on the legal sheet.
This cancellation is exact and does not excuse testing
the actual $g$ and five individual $h_i$. In particular
it avoids confusing a zero $g$ amplitude or a very small
one-site height with a genuine scalar match.

If precisely one prescribed height tends to zero,
the cleared moment sequence becomes a one-site sequence
at that early label. This follows immediately from its
explicit product coefficients. The original live diffuse
cofactor construction cannot use this limit as a stage
with nonzero $U$ and all original individual weights
live. Multiple simultaneous zero heights and a genuinely
modified support are outside this statement. The
normalized residual alone is not a certificate of a
complete or separated physically real continuation.

## Replay

The exact rational replay checks both signed geometry
specializations, the Jacobi moment identities and moments
after height clearing, and all six real root brackets
behind the old-foot pair statement. The specializations
are not Runge–Kutta tableau claims.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
