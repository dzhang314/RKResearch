# A moving unsquared fifth-clock gate for the DIRK13/14 repeated-pair prefix

This proves a symbolic reduction of the first exterior read in the
[repeated-pair reverse prefix](../dirk13-eighteen-repeated-pair-real/README.md).
It applies to moving guarded early clocks and does not require the
original, substantially expanded constant-parameter factorization.
It neither produces a new order-fourteen tableau nor changes an upper
bound. In the original exact quadratic field it gives exactly the same
monic fifth-clock polynomial and reproduces the entire cleared numerator.

Run with SymPy:

    python3 -B check.py

An optional argument selects a different research directory with the
predecessor source. The script verifies the two moving fourth-row surplus
reads over the one-variable rational function field and then reproduces
the frozen quadratic-field example coefficientwise. The generic
perfect-square argument itself is below.

## Guarded moving early reverse rows

Take six physical rows in reverse order with normalized clock labels
$0,1,r,1,u,z$, with
$$u=-r(r+1)/(r^2-4r+1).$$
Use the predecessor formulas for $g,h_r,h_d,h_u,\lambda$ and for the
first pair, retaining the equal nonzero opposite $g$ values $1/6,-1/6$.
Define $P,Q$ as the two literal affine interpolants on $r,1$ of the
fourth scalar defect divided by $h$, and of $\widehat A h/h$.
At $u$ the actual taps on the three distinct nonzero labels $1,r,u$
are the primitive of each positive-degree cardinal plus $\lambda h_u$
times its coefficient of $Y^3$. Split the two taps at 1 by
$\widehat A g=g/2+h$. The two surplus readings, for $Y^4$ and $h$,
are the exact identities in the first part of the replay. The remaining
constant-input tap is the literal row-sum correction at zero.

At $z$ do the same with four positive-degree cardinals on $1,r,u,z$,
paying the degree-four defect $h_z P(z)$ and $\widehat A g=g/2+h$.
The remaining $\widehat A h=h_z Q(z)$ equation is a literal quadratic
in $h_z$, since the new row is affine in that amplitude. Select a
real branch after guarding the coefficient, discriminant and
amplitude. Use the four nonzero $h$ sites to fit the two cubics $C,R$
for the $Y^5,Yh$ reads. All nine early reads now hold exactly, with
the same scalar coefficients and local $g$ convention as the source.
At the first copy and zero row the two new cubic corrections vanish
because $h=0$. These statements require all the displayed rational
denominators and distinctness/branch guards; no genericity claim
is made at their complement.

## Exact fifth contact using three short divisions

Let $M$ be the monic hull of the five distinct early labels, and
$p$ the degree-four interpolant of the actual co-site-corrected
profile $h+\kappa g$, with $\kappa=-h_d/(g_2-g_1)$. It has
$p(0)=0$, and is nonzero at every proper early label, with $p(1)=h_d/2$.
Let $J$ be the zero-constant primitive, and $\mathcal T$ the
coefficient map on degree at most five from the scalar reads:
$$
 \mathcal T f=\lambda [Y^3]f+P[Y^4]f+C[Y^5]f .
$$
Write
$$
 V=Q+\kappa-\mathcal T p=\alpha Y+\beta,\qquad
 W=R+\kappa-\mathcal T(Yp).
$$
The following divisions are exact:
$$
 Jp-pV=a_0 M,\qquad
 J(Yp)-pW=M b_1,\qquad JM+p\mathcal T M=M c_2 .
$$
Indeed, on the available early prefix $p$ represents $h+\kappa g$,
$Yp$ represents $Yh+\kappa g$, and $M$ is identically zero. On each
single proper label the actual paid reads give the equality directly.
At 1 take the mean of the two actual row equalities, to cancel $g$;
at zero every term vanishes. Degree bounds give $a_0$ constant,
$b_1,c_2$ of degree at most two. Assume $a_0\ne0$.

Set $A=YV-W$ and $B=b_1-Y a_0$. Subtracting $Y$ times the first
read from the second gives $J(Yp)-YJp+pA=MB$. At a new proper
clock $v$ with $M(v)A(v)\ne0$, the two remaining actual
chronological reads, after the seven scalar and $g$ equations,
are consequently equivalent to
$$
 \eta=-B(v)/A(v),\quad h_v=p(v)+\eta M(v),\quad
 a_0+\eta(c_2(v)-V(v))+\eta^2\mathcal T M(v)=0 .
$$
Here $\eta$ is the coefficient of $M$ in the representative of
$h+\kappa g$ on the enlarged prefix; the representative of $Yh+\kappa g$
is $Yp+\eta v M$ by nodal reduction. At the prospective row
there is no $g$ contribution. The two checked identities are
therefore its **actual** surplus equations, not only output moments.

Integrate the first short division. Since $J^2p=YJp-J(Yp)$,
$$
 a_0 JM=(Y-\beta)Jp-(1+\alpha)J(Yp).
$$
Substitute the three divisions. The product of $p$ and
$$
 (Y-\beta)V-(1+\alpha)W+a_0\mathcal T M
$$
is then divisible by $M$. But $M/Y$ has degree four and is
coprime to $p$, while this displayed bracket has degree at most
three. Hence the bracket vanishes, and the other side gives
$$
 a_0\mathcal T M=V^2-(1+\alpha)A,\qquad
 a_0(c_2-V)=-2a_0 V-(1+\alpha)B.
$$
The last fifth-row scalar equation, multiplied by $a_0 A(v)^2$,
is exactly
$$
                         (a_0 A(v)+B(v)V(v))^2=0.
$$
This is an identity before choosing a root. It explains why a blind
sign search on the *cleared original* equation cannot isolate this
branch. The unsquared polynomial has degree at most three and
vanishes at zero: differentiating the first two short divisions at
zero gives $a_0 M'(0)=-p'(0)V(0)$ and
$b_1(0)M'(0)=-p'(0)W(0)$, so their cancellation proves the zero.
Thus one solves a polynomial of degree at most two, retaining
the hard guards on $A,M,h_v$ and any pivot later consumed at $w$.
In the named predecessor branch its monic value is exactly the
published $q_5$.

This derivation frees the two actual opening parameters $r,z$
for the later geometric search, with a small exact regular-chart
certificate instead of a two-parameter expansion of the
degree-sixteen numerator. No sampled near-squares substitute
for the identity.
