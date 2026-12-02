# A four-atom scalar reduction for the quartic-height wider-W9 family

This identifies the true scalar compatibility degrees
of freedom of the
[moving zero-self eighth family](../dirk14-wide-w9-moving-zero-self-family/README.md).
The cofactor equations in the guarded quartic shape
depend on a single normalized shape parameter and a
physical scalar scale, not on the choice of the
remaining five proper donor labels. This is an exact
reduction, not itself a scalar solution, later row,
or order/width bound.

## True shape normalization

In shape units take the quartic-height polynomial
monic by scaling all heights together:
$p(Y)=Yq(Y)$, $q=Y^3+A Y^2+B Y+C$.
Assume the nonzero $A,C$ chart and its live proper
reads. Let $V$ be the quadratic primitive ratio with
live leading coefficient $a$, and retain the earlier
five proper hull together with the origin, $M_6$,
from the original paid seventh. Then
\[
 Jp-pV=-aM_6,\qquad J(Yp)-pW=B_1 M_6 .
\]
Here $W$ is the actual cubic fit and $B_1$ affine.
Eliminate $M_6$ using $J(Yp)=YJp-J^2p$ to obtain
\[
 J^2p=L Jp-pD,\qquad
 L=Y-B_1/(-a),\qquad D=W-(Y-L)V .
\]
Thus the remainders of $Jp/Y,YJp/Y,J^2p/Y$ modulo
the monic cubic $q$ are linearly dependent.
Their three-by-three determinant is exactly
\[
 -C^2(9A^2C-AB^2-18BC)/21600 .
\]
Rescale $Y$ by the nonzero $-A$ to make $A=-1$.
We now denote the coefficient of $Y$ in the
normalized $q$ by $b$. Necessarily
\[
 C=-b^2/[9(1-2b)],\quad
 L=\frac{54bY-b-15Y}{9(16b-5)},\quad
 D=\frac{Y(12bY-b-3Y)}{18(16b-5)} .
\]
For $L$ the two lower coefficient rows of the
first two remainders have determinant
$b^4(16b-5)/(32400(2b-1)^2)$: with the stated
guards this affine $L$ is unique, not merely
one solution found independently of the actual
row quotients. The given $D$ then satisfies
the polynomial identity coefficientwise.
This normalized denominator chart keeps the
exceptional $A=0$, vanishing minors and
unpaid denominator strata outside the claim.

The actual return test $B_1V-(-a)W$ is $aD$.
Its chosen nonzero root is
$\theta=b/[3(4b-1)]$, with live $V(\theta)$ and
separation from the origin and five fixed proper
donors. The actual returning contracted height
is $h_\theta=Jp(\theta)/V(\theta)$; elsewhere
the earlier prescribed heights equal $p(Y)$.
The five proper labels still obey $M_6$ and the
original first-two true height ratio; they are
not arbitrary data. In particular one may
propose $u=kr$ by the actual scalar ratio
$(2k-1)p(kr)-k^3(2-k)p(r)=0$, choose the
quadratic leading coefficient in $V$ from a
guarded real geometry, and recover the other
labels as the remaining roots of $M_6$.
Those donor root, height and chronology
checks are separate from the scalar reduction.

In the regular projected ninth chart, the
degree-six pooled representative after the
return is $p+\delta M_6$, $\delta\ne0$, and the
early monic hull is $(Y-\theta)M_6$. Hence the
shifted midpoint (the $m$ of the original
projected quotient) is exactly $\theta$:
the quartic has no degree-five coefficient.
The shifted numerator is then
$f=-(Y-\theta)p$. Thus the true first regular
contact quotient has the root $t$ of
$Y-L(Y)-\theta$, with prescribed height
$-f(t)/(t-\theta)=p(t)$. In this chart it is
\[
      t=b(22b-7)/[15(3b-1)(4b-1)] .
\]
This is a proposed regular target, not a paid
ninth by normalized moment algebra alone.

## Exact cofactor reduction without splitting the cubic

Let $n=6$ for the eight-row prefix, and $n=7$
only after adjoining the proposed regular
target $t,p(t)$. Let $E$ be the hull of the
$n$ proper shape labels; thus
\[
 E=(Y-\theta)M_6/Y
       \quad \hbox{or}\quad
 E=(Y-\theta)(Y-t)M_6/Y .
\]
The actual labels are distinct and nonzero,
and live heights include $h_\theta$.
Define $D_n=(Y-\theta)Jp$ or
$(Y-\theta)(Y-t)Jp$, respectively.
Guard that $D_n$ is a unit modulo $q$
and that $p(\theta),Jp(\theta)$ are nonzero.
For $n=7$ also guard $t,\theta-t,p(t)$ and
distinctness from the earlier donors.

For a test polynomial $f$ of degree at most
$n$, first temporarily use height $p(\theta)$
also at the special label. The two coprime
monic hulls $q,E$ give
$f=qF_1+E F_2$ with $\deg F_1<n$, $\deg F_2<3$,
by their complementary polynomial remainders.
In the degree-$n+2$ coefficient,
$[Y^{n-1}]F_1+[Y^2]F_2=0$. By ordinary leading
cardinal interpolation on the distinct prescribed
proper labels, the first coefficient is exactly
$\sum_i f(Y_i)/(q(Y_i)E'(Y_i))$.
Modulo $q$, $E=-D_n/(aY)$: $Y$ is a unit
there and $M_6=-Jp/a$ modulo $q$.
It follows that the temporary scalar sum equals
\[
 a[Y^2]\operatorname{rem}_q(Y f/D_n).
\]
This CRT proof does not require any splitting,
reality, or simplicity of the roots of $q$.
When these roots are simple it is equivalently
the usual three algebraic-pole sum.

Now substitute the **true** returning height.
Since $pV-Jp=aM_6$, the correction at $\theta$
is exactly
\[
 \frac{\theta(1/h_\theta-1/p(\theta))}
      {E'(\theta)} f(\theta)
 =
 \frac{a\theta^2 f(\theta)}
      {p(\theta)Jp(\theta)}
 \quad\hbox{or the same divided by }\theta-t .
\]
Thus the true sum is $a$ times the four-atom
functional written using remainders. For
$f=Y^j$ call the normalization $\widetilde m_j$.
With physical labels $X_i=\zeta Y_i$ and all
actual heights having the same live scale
$\gamma$ relative to these shape heights, the
seven/eight actual inverse Jacobi equations
use $\zeta^j\widetilde m_j$, with the constant
cofactor amplitude rescaled by
$a/(\gamma\zeta^{n-2})$. The monic $K_5$ or
$K_4$ and the pure vanishing equations thus
depend only on $(b,\zeta)$, not the input
distribution into the original V quadratic
coefficient or remaining chronological donors.

The executable records the exact unit-resultant
and $p(\theta),Jp(\theta)$ factorizations,
including simple versus repeated cubic guards.
No singular divisor is discarded. It also
checks each actual normalized discrete sum for
$n=6,7$ in the original exact degree-nine field.
The seventh matched numeric height in the
$n=7$ replay is only the formal regular target
for this arithmetic identity. Root assignments,
genuine scalar masses, old orientation and
remaining regular/projected guards still need
separate proof on any proposed real scalar root.

## Replay

SymPy exact rational functions and algebraic fields,
with the original 80-read field source manifest-pinned.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
