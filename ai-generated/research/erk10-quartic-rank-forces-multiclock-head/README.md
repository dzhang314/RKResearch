# Quartic rank four forces a multiclock leading reverse row

**Theorem.** In a strict explicit fourteen-stage order-ten tableau over
a characteristic-zero field, if $f_4=4$ then the true leading
$h=2bYA-bY^2$ cannot have single-clock support. This includes every
live rank of $BF_4$; no pooled nonzero measure, ghost count,
defect sign, or distinct-abscissa premise is used.

The key extra identity is $N((y-1)R)=\omega(y)R$ on the true
linear reverse tail. It prevents even the unequal same-clock
second state that the ordinary singleton entrance permits.
Use the [width-fourteen equality](../ERK10-FOURTEEN-STAGE-EQUALITY.md)
and [full-row spectral rigidity](../erk10-full-row-clock-rigidity/README.md).

## Exact fourth reverse room pays the extra test

Suppose $h$ has just one numerical mark, necessarily $c_{13}$
by the sharp true penultimate output. Put $v=hA$ as a row, so
$V_2=\langle h,v\rangle,\ V_3=\langle h,v,Cv\rangle$.
By full-row rigidity the image of $v$ modulo $Kh$ has nonzero
components at at least three clock labels. Thus $h,v,Cv,C^2v$
are independent. They all annihilate $E_4$ and have terminal
coordinate zero. The terminal-zero part of $\operatorname{Ann}(E_4)$
has dimension four: $\dim E_4=5+f_4=9$ and the true physical
terminal indicator is not in $E_4$ (its $E_5$ model has degree
exactly five). Consequently this part is precisely
\[
                      \langle h,v,Cv,C^2v\rangle .                \tag{1}
\]
In particular it contains $vY A$: $v$ annihilates $E_6$,
and $YA E_4\subset E_6$. The exact $vA$ is in $V_3$; its
coefficient along $h$ vanishes because both actual $v$ and its
advance are zero at reverse first nonterminal row 13, where
$h$ is nonzero. These facts hold at every zero-weight index.
They use neither forward nor reverse point exactness to grade five.

## True linear reverse normalization, including base-zero stages

Reverse the literal order and use any nonzero diagonal scales
$\Delta_i$, with $\Delta_i=b_i$ on true lives. In this paragraph
use $y=1-c$, $\ell=\Delta^{-1}b$, $u=\Delta^{-1}h/2$, and
let $M$ denote the normalized transpose. The true recurrences,
from the paid integration-by-parts outputs and (1), are
\[
\begin{aligned}
 M(y\ell)&=y^2\ell/2+u,\\
 M(y^2\ell)&=y^3\ell/3+\gamma u+\delta v',\\
 M(y^3\ell)&=y^4\ell/4+\gamma' u+v'P_1(y),\\
 v'&=Mu,\qquad Mv'=\nu_1(y)v',\qquad
 M(yv')\in Ku+v'\mathcal P_2(y),
\end{aligned}
\]
where $P_1,\nu_1$ are affine. The transpose remains strict.
True origin 14 has $y=0,u=v'=0$. Penultimate physical 13 has
$y=a\ne0,\ell=1$, $u_*=-a^2/2\ne0$, and $v'_*=0$.
At every later carrier $i$ at $a$ perform the actual triangular
shear $T=I+\sum_i(u_i/u_*)E_{i,*}$ on the linear test bank
($T^{-1}=I-\sum_i(u_i/u_*)E_{i,*}$). Replace $M$ by
$T^{-1}MT$ and all columns by $T^{-1}$ of themselves.
It commutes with the clock, makes $u$ supported only on
its first physical carrier, and preserves strictness and
the test equations. It need not preserve the ordinary base
values at same-clock peers: that is allowed. No value of
$\ell$ at a different mark changes. In particular the shear
is invertible even when $u_i=u_*$; do not divide by a
difference of carrier amplitudes.

Now remove the first two physical rows from these power
and $v'$ tests. The terminal has all these inputs zero;
the first carrier contribution to $M(y^j\ell)$ is
$a^j M e_*$, with $M e_*=-2v'/a^2$; the first carrier
value of $v'$ is zero. The resulting strict tail $N$ has
\[
 N(y\ell)=y^2\ell/2-R_0,\quad
 N(y^2\ell)=y^3\ell/3+\kappa R_0,\quad
 N(y^3\ell)=y^4\ell/4+R_0\widetilde\alpha_1(y),
\]
with $R_0=-2v'/a$. Also $N R_0=R_0\widetilde\nu_1(y)$ and
$N(yR_0)=R_0\widetilde\omega_2(y)$ by (1). The tilde functions
have the indicated degree bounds. Diagonal similarity on
the tail makes each nonzero $\ell$ equal to 1, without
changing zero-base entries, clocks, or strictness.

An initial tail site whose inputs $y^j\ell,R_0$ all vanish
has no effect on the tests. At the earliest nonzero such
state, earlier inputs vanish and $0=y^2\ell/2-R_0$, so
it must be an ordinary site with ordinary $\ell=1$,
nonzero clock $t$, $R_0=t^2/2$. The second power equation
there calibrates $\kappa=-2t/3$. Normalize $y$ by $t$,
$N$ by $t$, and $R_0$ by $t^2$. Renaming the normalized
variables, the five strict tests are
\[
\begin{gathered}
 N(y\ell)=y^2\ell/2-R,\qquad N(y^2\ell)=y^3\ell/3-2R/3,\\
 N(y^3\ell)=y^4\ell/4+\alpha(y)R,\quad
 NR=\nu(y)R,\quad N((y-1)R)=\omega(y)R ,                         \tag{2}
\end{gathered}
\]
with $\alpha,\nu$ affine, $\omega$ quadratic or less.
The first nonzero tail state is $(\ell,y,R)=(1,1,1/2)$.
All reasoning below uses only these five input/output tests.

## The extra quadratic test stops the tail after two states

Until the next new effective input, the only preceding
nonzero input is the first state, allowing any copies of
it to contribute to a single summed tap. At a candidate
the first two equations of (2) give
$R=y^2(3-2y)\ell/2$. If $y\ell=0$, every tested input
is zero. If $y=1$ and $\ell=1$, the tested inputs agree with
the first state. Thus the second new state has
$\ell=1,y=q\ne0,1$, with $R_q=q^2(3-2q)/2$.
If $3-2q=0$, the fourth equation has zero right side yet
its only tap times $1/2$ is $q^2/4\ne0$. Therefore
$R_q\ne0$. Calibrating the third and fourth equations
at the first two states gives
\[
           \nu(y)=\frac{y-1}{3-2q},\qquad
           \alpha(y)=-\frac12-\frac{q-1}{2}\nu(y).
\]
The fifth equation gives $\omega(1)=\omega(q)=0$,
since its input is zero at the first state, and each
of those two physical outputs is strictly causal.

Consider a candidate next state. Its previous nonzero
inputs are only the two retained states; if there are
equal tested copies, add their coefficients into taps
from these earlier retained donors. The first four
equations are therefore
\[
\begin{aligned}
 A+qB+R&=y^2\ell/2,& A+q^2 B+2R/3&=y^3\ell/3,\\
 A+q^3B-\alpha(y)R&=y^4\ell/4,&
 A/2+R_q B-\nu(y)R&=0.
\end{aligned}                                                    \tag{3}
\]
For ordinary $y\ne0$ ($\ell=1$) their augmented determinant is
\[
             \frac{q y^2(y-q)^2(q-1)(y-1)}{4(3-2q)} .
\]
Thus $y=1$ or $q$. The fifth equation at either root
$\omega(y)=0$ forces $B(q-1)R_q=0$, hence $B=0$.
Then the first two equations give the same old state
with that label. No new state occurs.

For a row with zero ordinary power inputs ($\ell=0$ or $y=0$),
if $R=0$ every tested input is zero. If $R\ne0$, subtract
the first two equations to obtain $3q(q-1)B=R$.
The third and the fourth then give
$3\alpha(y)=q-2$, $3\nu(y)=-(q+1)$.
Inserting them into the affine relation between $\alpha,\nu$
yields $q(q-2)=0$. Since $q\ne0$, this means $q=2$, and
the value of $\nu$ gives $y=2$ also. The fifth equation
now again forces $B(q-1)R_q=0$, contradicting $B\ne0$.
This explicitly covers a genuinely nonzero masked state,
not just one of the ordinary-repeat cases.

Thus there can be at most two distinct nonzero ordinary
tail labels. But true scalar quadrature through degree nine
has at least five distinct live labels, by nonsingularity
of the rational degree-four Hilbert moment matrix.
Only the true reverse origin label 0 and the carrier label
$a$ could have ordinary states removed by the shear or tail
cut. Therefore at least three other distinct nonzero
ordinary tail labels remain, impossible. No concluded
state equality has been used to change the forward tableau
or to assert ordinary reverse order.

QuarticSingletonHead.lean verifies the cleared determinant,
masked equations and repeated-state algebra over arbitrary
commutative rings. The matrix encodings, paid rank and
literal chronological transfer above are mathematical.
