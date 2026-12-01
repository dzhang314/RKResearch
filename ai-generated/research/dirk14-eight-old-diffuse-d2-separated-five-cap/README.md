# Uniform fifth-separated-clock cap for restored diffuse D2

Keep the real [restored eight-old/twelve-live-late frame](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md)
through its rank-four theorem, including the regular old bank,
literal restore, two distinct proper old overlaps, no late row
at the old endpoint $X=1$, all twelve late weights individually
live, and true $D_0=D_1=0$. Take $H=D_2$ with **nonzero pooled off
projection**. Suppose the first six physical reverse rows have
distinct clocks, starting at the origin, followed by five
different nonzero clocks. The fifth proper row is impossible in
an ordinary order-fourteen completion. Its clock can be an old
overlap and its height is not assumed live. The first four
proper clocks may have either sign and either old overlap may
occur anywhere. No optimal width assertion for general DIRK
tableaux is made.

The actual restored rank and nine supporting off sites give
$W_8=HP_3$, $W_9=HP_2$, $W_{10}=HP_1$, $W_{11}=HP_0$,
where here $P_j$ denotes polynomials of degree at most $j$.
The genuine six scalar and three marked actions of the
lower-triangular weighted reverse matrix are, for $h=H/w$,

$$
 \widehat A X^j=\frac{X^{j+1}}{j+1}+hT_j(X)\quad(0\le j\le5),
 \qquad \widehat A(X^j h)=hR_j(X)\quad(0\le j\le2).
$$

Their degree bounds are as in the [after-three cap](../dirk14-eight-old-diffuse-d2-three-before-return-cap/README.md):
$T_0=T_1=0$, $T_2=1$, $\deg T_j\le j-2$ for $j\ge3$,
and $\deg R_j\le j+1$.
The first origin has zero self and height. The first four proper
heights are all live, also at overlaps: a first zero at proper
row $k\le4$ would, by the first $k-1$ true marks and distinct
Vandermonde, kill all earlier nonorigin taps. Only origin and
self would remain, forcing the trapezoid and height $X^3/6\ne0$.

## A rational cubic chart covering every separated true third row

Normalize the first proper clock to $1$ by scaling rows and
heights by the first and third powers (also valid for negative
physical clock). Write the earlier clocks as $0,1,r,z$ and let

$$
 L_3(t)=\frac{a t+b t^2+c t^3}{6},\quad a+b+c=1,\qquad
 C=t(t-1)(t-r)(t-z)
$$

interpolate their true heights. The sum of coefficients follows
from the first actual trapezoid's height $1/6$. Let
$JP(x)=\int_0^x P(t)\,dt$,
$K_m(P)(x)=\sum_{j=2}^m [t^j]P\,T_j(x)$ for $P\in P_m$.
The actual first mark on the first four rows yields

$$
    J L_3+L_3 F=k C,\qquad
    F=K_3(L_3)-R_0=f+gt,\qquad k=c(1/4+g)/6.
$$

If $k=0$, the lowest nonzero coefficient gives $f=0$.
Comparing the subsequent coefficients in $J L_3=-g t L_3$
gives $L_3=\lambda t^m$ with $1\le m\le3$ and $\lambda\ne0$.
At the first three proper sites, the original marks for $j=0,1$
then give the polynomial identities
$R_j(X)=X^{j+1}/(m+j+1)+\lambda T_{m+j}(X)$, by the true
scalar actions and their degree bounds. A deviation at the
fourth proper clock $x$ forces the same self tap to equal
$x/(m+1)$ and $x/(m+2)$: only the candidate's own input
differs from the monomial. So the fourth height is monomial
too. Now the $j=2$ read gives the same polynomial identity
on the first four proper sites, by degree three. At any first
later deviation at a nonzero clock, $j=1,2$ again force two
different diagonal taps. This argument tolerates an origin
return of arbitrary height, since $X^j$ kills it for $j=1,2$.
Thus the original $H\perp BP_7$ test with $X B^2$, in physical
coordinates, is a nonzero constant times
$\int_0^1 X^{m+1} B(X)^2\,dX$ by the original signed scalar rule.
This degree-at-most-ten test is strictly positive apart from the
nonzero scale, regardless of discrete weight signs. It excludes
the $k=0$ branch.

For $k\ne0$, $F(1)=-6JL_3(1)$ and
$F(r)=-JL_3(r)/L_3(r)$ fix $f,g$ exactly.
Comparing the coefficient of $t$ gives
$z=-a f/(6kr)$, so $a,f,c$ are live. This parametrization by
$r,a,b$ covers **every** original separated third row, not
just a discriminant choice or a nonzero third scalar pivot.
Write

$$
 D=6a^2+6ab-6a+b^2,\qquad
 A=9a^2+9ab-9a+2b^2,\qquad
 E=24a^2+24ab-24a+5b^2 .
$$

The exact height identity
$-186624 k^2 L_3(r)L_3(z)=r c A a^2 z$ proves $A\ne0$.
Here the capital $A$ is a scalar shape coefficient, not a matrix.

## The actual fourth condition without division by a polar slope

On the preceding clock hull, true scalar execution of $C$
and the difference of the second mark from $X$ times the
first give

$$
 JC+L_3 Q=C R,\qquad b_0+L_3 B_1=C M,\qquad
 Q=K_4(C),\quad b_0=-J^2 L_3.
$$

$Q,B_1$ are quadratic, $R,M$ affine. Here
$B_1=K_4(tL_3)-tK_4(L_3)-R_1+tR_0$ as an output
polynomial. Thus $B_1$ is also the quadratic interpolant
of $-b_0/L_3$ at $1,r,z$, whose heights are live.
For $\alpha=1-g$, integration by parts of the first-mark
quotient yields
$\alpha b_0=F J L_3-k JC$.
At the three live nonzero prior contacts this implies
$\alpha B_1=F^2-kQ$ by degree two, and then
$\alpha M=k(F-R)$ by the two quotients.

At the true fourth proper clock $w$, let
$\theta=(h_w-L_3(w))/C(w)$. Distinctness makes $C(w)$ live.
The first marked input is represented by $L=L_3+\theta C$;
the actual second-minus-$w$-times-first input equals
$(t-w)L_3$ on all its donors, including the new self.
The two real equations are therefore

$$
 k+\theta(F+R)+\theta^2 Q=0,\qquad M+\theta B_1=0
$$

at $w$. Multiply the first by $k$, the second by
$\alpha\theta$, and add, using the preceding identities.
The result is $(k+\theta F(w))^2=0$.
Thus $\theta=-k/F(w)$ and $F(w),\theta$ are live even at
the **polar** slope $\alpha=0$. Multiplication of the
second marked equation by $F(w)$ also gives
$(kB_1-FM)(w)=0$. The source directly verifies the
unscaled identity

$$
   kB_1-FM=\frac{k}{10 A}\, t(ab-Dt).
$$

It is not obtained by specializing a divided polar
formula. Hence $D w=ab$. If $D=0$, then $b=0$ since
$a\ne0$, and $D=6a(a-1)$ forces $a=1$, contradicting
$c\ne0$. Thus $D,b$ are live and $w=ab/D$.
The final required guard is $E\ne0$, from the exact
original fourth height relation
$72F(w)D^4 L(w)=-A E a^3 b^2$ and $L(w)=h_w\ne0$.
No new pivot is assumed.

## Fifth actual marked difference determinant

Use $C_5=(t-w)C$ and $L_1=tL-\theta C_5\in P_4$,
the actual $Xh$ interpolant on the prior donor labels.
At a separated candidate clock $x$ with unspecified
actual height $h_x$, the original marked differences
are the second minus $x$ times the first and the
third minus $x$ times the second. The corresponding
donor inputs are exactly $(t-x)L$ and $(t-x)L_1$.
They agree at the new row because both self inputs
vanish. These polynomials have degree at most five,
so their execution is known from the true scalar
actions. The two necessary equations are

$$
        -J^2 L(x)+h_x \mu(x)=0,\qquad
        -J^2 L_1(x)+h_x \nu(x)=0.
$$

Their coefficient polynomials $\mu,\nu$ have degree
at most three: $K_5(tL)-xK_5(L)-R_1+xR_0$ for
the first, and $K_5(tL_1)-xK_5(L_1)-R_2+xR_1$ for
the second. At each of the four earlier proper rows
the same literal input representations hold, so
$\mu,\nu$ are the unique cubics interpolating
$J^2L/L$ and $J^2L_1/L$ there. On those four sites
$L$ is the actual live height. This obtains the two
true coefficient polynomials without introducing
any independent high read.

Eliminate the fifth height **without division**:
the required determinant is

$$
 (J^2L_1)\mu-(J^2L)\nu
 =-\frac{\theta D^2}{60 A E}\,
     x^3(x-1)(x-r)(x-z)(x-w)^3 .
$$

The exact replay builds the actual rational cubic
chart and proves this identity by polynomial division.
The coefficient is nonzero by the earned guards.
All remaining factors are collisions with prior
chronological clocks. This excludes any fifth proper
row, including a pure height-zero overlap. It does not
exclude a repeat at this next row by itself.

## Replay

Run python3 -B replay.py with SymPy. Compare
expected.txt and run sha256sum -c SHA256SUMS.
The exact rational replay is standalone.
If python-flint is available, setting
SYMPY_GROUND_TYPES=flint is recommended.
