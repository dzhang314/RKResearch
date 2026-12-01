# The zero-pooled one-disjoint-repeat branch also fails in the real 12+8 fold

Keep exactly the old hypotheses and new multiplicities of the
[one-disjoint-repeat frame](../dirk14-degree-seven-c2-one-disjoint-repeat-frame/README.md).
This is the remaining case in which the two physical repeat weights
are individually live and **opposite**. It is a theorem only for this
specific 20-stage 12+8 degree-seven decoder fold, with all seven new
numerical labels disjoint from the five old pure labels. Together with
the frame's nonzero-pool theorem, it closes every chronology and
weight split of a single disjoint pair. It does not exclude new/old
overlaps, two new repeated labels, or zero individual new weights.

## Actual zero-pool return and an auxiliary frame on the six off rows

Use the original reverse matrix and original vector equations proved
in the preceding frame. Normalize the first off clock to $1$ as
there. The two copies have nonzero clock $s\ne1$ and reverse indices
$a<b$. The first physical row is $a$ and the first off is before
$b$. Write $h_b\ne0$ for the returned height. The vertical input $u$
is $1$ on **both** copies, zero on the six off rows.

At the returned row the true $Au=h+\delta u$ says its total tap at
clock $s$ is $h_b+\delta$, where $\delta$ is the original first
head self coefficient. With $p\in P_5$ the original scalar action at
$b$ is $\delta p(s)+h_bK(p)(s)$, since $u_b=1$ cancels its primitive.
Let $x_1=1,x_2,\ldots,x_n$ be the distinct off clocks **preceding**
$b$. The chronology is physical, not sorted by numerical clock.
Put $\theta_i=A_{bi}/h_b$. The true equation is

$$
 K(p)(s)=p(s)+\sum_{i=1}^n \theta_i p(x_i).
 \tag{1}
$$

If $n=1$, taking $1,t$ in (1) forces $\theta_1=-1$
and $s=1$, a collision. Adjacency, $n=0$, is already
excluded by the frame (also (1) fails on $1$).
If $n=2$, write $x_2=r$ and take $p=(t-1)(t-r)$.
Then $p(s)=K(p)(s)=\mu=(1-s)(1-3s)/3$, so $r=1/3$
by $s\ne1$. On the second off row itself the only donors
are the first head, clock $1$, and self $r$. The original
test with this same quadratic gives
$Jp(r)+h_r(\mu-p(s))=0$, because the true first head tap
is $h_r$ before the return. But $Jp(r)=r^2(3-r)/6\ne0$
at $r=1/3$. Thus $n\ge3$.

For any off row, even after the return, the total physical tap
at the two head copies is $h_i$ by $Au=h+\delta u$.
Create an auxiliary lower-triangular matrix $A^\circ$ only
on the first head and all off rows. Replace the head by a
zero row at origin. Remove the combined head tap at clock
$s$ on an off row and put $(1-s)h_i$ into origin and
$s h_i$ into the first off clock $1$, already available
including its own row. All other off entries are unchanged.
Use the constants and output-polynomial operators

$$
 \Xi(p)=(1-s)p(0)+sp(1)-p(s),\qquad
 \sigma=(1-s)/3,\qquad \widetilde h=\sigma h,
 \qquad
 \mathcal K(p)=(K(p)+\Xi(p))/\sigma,\qquad
 \mathcal R_j=R_j+sh_1 .
$$

In $A^\circ$ give the new origin height zero. The physical
height $\widetilde h_b$ remains a separate scaled number, not
a row of $A^\circ$. The actual six scalar actions on every
auxiliary row are $A^\circ p=Jp+\widetilde h\mathcal K(p)$,
where $\mathcal K(1)=\mathcal K(t)=0$,
$\mathcal K(t^2)=1$, and $\deg\mathcal K(t^i)\le i-2$ for
$3\le i\le5$. In particular $\widetilde h$ is the true
auxiliary cubic height on the off rows. For its true marked
actions, the only nonmatching piece of original data is the
actual tap to the later physical copy, which carries the
nonzero height $\widetilde h_b$. On any off row $i$,

$$
 \widetilde h_i\mathcal R_j(x_i)
  = \{A^\circ(X^j\widetilde h)\}_i
    + T_i s^j,\qquad T_i=A_{ib}\widetilde h_b,\quad 0\le j\le2 .
 \tag{2}
$$

Here $X^j$ denotes the normalized clock power on this
auxiliary block. The term $s h_1$ in $\mathcal R_j$ is
exactly the added tap to the inherited first off height
at clock $1$; the new origin height and the old first
head height are both zero. Thus $T_i=0$ before the
return by actual triangularity, and the auxiliary rows
there satisfy precisely the local monogenic conditions of
the [separated fifth calculation](../dirk14-eight-old-diffuse-d2-separated-five-cap/README.md).

The original returned scalar equation (1) becomes

$$
 \sigma\mathcal K(p)(s)=(1-s)p(0)+sp(1)+\sum_{i=1}^n\theta_i p(x_i).
 \tag{3}
$$

In particular $\mathcal K(p)(s)=0$ for any $p\in P_5$
vanishing on $\{0,x_1,\ldots,x_n\}$. If $L_j\in P_5$
interpolates the earlier off inputs $x_i^j\widetilde h_i$
and has $L_j(0)=0$, then (3) and the actual returned mark give

$$
 A_{bb}s^j=\mathcal R_j(s)-\mathcal K(L_j)(s).
 \tag{4}
$$

Indeed divide the original mark on $b$ by
$\widetilde h_b=\sigma h_b\ne0$: the preceding off sum
is $\sum_i\theta_i L_j(x_i)/\sigma$, which is
$\mathcal K(L_j)(s)-s h_1$, because $L_j(1)=\sigma h_1$.
The first head contributes zero. Equation (4) preserves
the original later self coefficient; it never divides by
the pooled weight.

## Excluding the monomial pre-return branch

For $n\ge3$ let $L$ be the cubic interpolating the
first three live proper auxiliary heights and the origin.
For $C=t(t-1)(t-r)(t-z)$, where $r=x_2,z=x_3$, the
first mark gives

$$
 JL+LF=\chi C,\qquad F=f+gt=\mathcal K(L)-\mathcal R_0 .
 \tag{5}
$$

If $\chi=0$, comparing the lowest nonzero coefficient
first gives $f=0$, then every nonzero coefficient
of $L$ requires the same value of $-g=1/(d+1)$ for
its degree $d$. Thus $L=\ell t^d$ with
$\ell\ne0, 1\le d\le3$. On the first three off rows
the two true marks for $j=0,1$ then force the
polynomial identities
$\mathcal R_j=t^{j+1}/(d+j+1)+\ell\mathcal K(t^{d+j})$:
their degrees are at most $j+1$, so the three live
distinct values suffice. At a first later off
deviation before $b$, all other donor heights are
monomial by chronology. In the $j$-th mark only
the self input can differ, which would require its
actual auxiliary self read to equal $x/(d+j+1)$.
The two values for $j=0,1$ disagree because $x\ne0$.
Hence all preceding off heights are monomial.
Use $L_j=\ell t^{d+j}$ in (4) for these same two
true marks. They now require the same returned
self coefficient to be both $s/(d+1)$ and
$s/(d+2)$, impossible at $s\ne0$.

## Regular case with four preceding off rows

If $\chi\ne0$, there are at most four prior off rows:
five would contradict the separated fifth theorem
directly, using the genuine earlier auxiliary actions.
Suppose there are four, with last one at $w$. Use the
actual interpolants $L,L_1\in P_4$ of their height and
clock times height (both zero at origin) in the last
part of the separated local calculation. Here its
notation $L$ includes the fourth-height correction
to the prior cubic; $L_1=tL-\theta C_5$ with the
five-site hull $C_5$. In particular $tL$ and $L_1$
give identical earlier inputs. The two published
centered marked coefficient cubics are

$$
 \mu=\mathcal K(tL)-X\mathcal K(L)-\mathcal R_1+X\mathcal R_0,\qquad
 \nu=\mathcal K(tL_1)-X\mathcal K(L_1)-\mathcal R_2+X\mathcal R_1.
$$

Equations (3) and (4) with $L,tL,L_1,tL_1$ give
$\mu(s)=\nu(s)=0$ by eliminating the *same* physical
self, since all these donor polynomials have
degree at most five. But the genuine separated fifth
determinant
$(J^2L_1)\mu-(J^2L)\nu$ is a nonzero constant times
$X^3(X-1)(X-r)(X-z)(X-w)^3$. All of its factors are
live at $s$. No claim about an auxiliary row at $s$
or about the height it would have is made here.

## Regular case with three preceding off rows

Keep $L,C,F,\chi$ from (5). Introduce the true output
polynomials

$$
\begin{aligned}
 Q&=\mathcal K(C),\qquad Q_5=\mathcal K(tC),\\
 B_1&=\mathcal K(tL)-X\mathcal K(L)-\mathcal R_1+X\mathcal R_0,\\
 B_2&=\mathcal K(t^2L)-X\mathcal K(tL)-\mathcal R_2+X\mathcal R_1 .
\end{aligned}
$$

The first pair vanish at $s$ by (3);
the latter pair vanish at $s$ by (4) with
$L,tL,t^2L$, all in $P_5$.
Use the exact undivided fourth-contact identities
from the separated calculation:

$$
 (1-g) B_1=F^2-\chi Q,\qquad
 \chi B_1-FM=\frac{\chi}{10 A_*}X(ab-DX).
 \tag{6}
$$

Here $L=(at+bt^2+ct^3)/6$, $a+b+c=1$,
$D=6a^2+6ab-6a+b^2$, $A_*=9a^2+9ab-9a+2b^2$,
and $M=(-J^2L+LB_1)/C$. In this regular
chart $a,c,A_*$ are nonzero by the previous true
first-mark quotient and the three distinct live
heights. The first identity in (6) at $s$ gives
$F(s)^2=0$, hence $F(s)=0$ over the reals,
without any assumption on $1-g$. The second
then gives $Ds=ab$ because $\chi,s,A_*$ are
live. If $D=0$, then $b=0$ since $a\ne0$, and
$D=6a(a-1)$ makes $a=1$, contradictory to
$c\ne0$. Thus $s$ is the forced fourth
separated proper clock $w=ab/D$. At this point
no such actual auxiliary row has been assumed.
Also $F=g(X-s)$ by its affine form.

There is a first off row *after* the return, since
there are six off rows total and three before.
Let its clock be $y$. It is distinct from $0,1,r,z,s$.
In $A^\circ$ the previous available donors are exactly
$0,1,r,z$. The scalar tests $C,tC$ therefore see
only self and give the exact centered equation

$$
 \widetilde h_y\,U(y)=J^2 C(y),\qquad U=Q_5-XQ .
 \tag{7}
$$

Indeed $J(tC)-XJC=-J^2 C$, so the scalar linear
combination cancels the same self. For the marks
subtract $y$ times mark zero from mark one, and
$y$ times mark one from mark two. The corresponding
auxiliary inputs are represented by $(t-y)L$ and
$(t-y)tL$ on all available donors, including the
new self whose multiplier is zero regardless of
its height. From (2) the two exact equations are

$$
\begin{aligned}
 -J^2L(y)+\widetilde h_y B_1(y)+T_y(s-y)&=0,\\
 -J^2(tL)(y)+\widetilde h_y B_2(y)+sT_y(s-y)&=0.
\end{aligned}
$$

Subtracting $s$ times the first from the second
gives $\widetilde h_y V(y)=J^2((t-s)L)(y)$ with
$V=B_2-sB_1$. The original individual tap $T_y$
has not been discarded in obtaining this equation.

The polynomials $U,V$ have degree at most three
and vanish at $s$. On each earlier live clock
$x=1,r,z$, the same true scalar and centered mark
tests (there $T=0$) give

$$
 \widetilde h_x U(x)=J^2C(x),\qquad
 \widetilde h_x V(x)=J^2((t-s)L)(x),\qquad
 \widetilde h_x B_1(x)=J^2L(x).
$$

By (5), double integration gives
$J^3L+gJ^2((t-s)L)=\chi J^2C$. Integration by parts
also gives $J^2((t-s)L)=(X-s)J^2L-2J^3L$.
Combining, and interpolating at the three previous
live heights and the distinct fourth label $s$,
gives the exact polynomial identity

$$
 (1-2g)V=(X-s)B_1-2\chi U.
 \tag{8}
$$

The right and left have degree at most three, so
these four values suffice. There is no division
by $1-2g$. Use (7), the second centered equation,
and the same integration identity at $y$ in (8).
Since $y-s\ne0$, this gives
$\widetilde h_y B_1(y)=J^2L(y)$. The **first**
original centered mark now forces $T_y=0$.
In particular its actual tap into the returned
physical copy vanishes, because $\widetilde h_b\ne0$.

Thus $y$ is a genuine fourth separated proper row
of the auxiliary monogenic flag, with all six
scalar and all three marked actions intact.
The undivided fourth-contact theorem requires
$y=ab/D=s$, contradicting that it is an off label.
This completes the three-prior regular branch,
and all zero-pool possibilities.

## Replay

The arithmetic script checks the original early returns,
the original-to-auxiliary scalar and marked identities,
and the exact integration identities and their undivided
combination. The separated fourth and fifth factors and their
guards are the already pinned exact symbolic result
`b54bd6d7`; the physical rooted/adjoint transfer
is the sibling one-disjoint-repeat frame.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
