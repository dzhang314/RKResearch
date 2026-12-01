# No two-disjoint-pair order-fourteen completion in the real 12+8 decoder fold

Use exactly the old fold and new hypotheses of the
[two-disjoint-pair frame](../dirk14-degree-seven-c2-two-disjoint-pairs-frame/README.md).
In particular all eight new physical weights are individually
nonzero, the numerical multiplicities are $2,2,1,1,1,1$, and
their six numerical clocks are disjoint from the five pure
old copies. This excludes all chronologies and both zero
and nonzero pair pools in that scope. It includes both the
mixed and the purely first-head $W_{12}$ lines. Other
multiplicities, overlaps, individual zero weights, and a
different old decoder or old ranks are not covered.

## A local narrower-degree lemma

Consider a lower-triangular auxiliary reverse bank with zero
origin row, then distinct nonzero proper clocks, whose true
scalar and marked actions are

$$
 A^\circ p=Jp+h\mathcal K(p),\quad p\in P_5,\qquad
 A^\circ(X^jh)=h\mathcal R_j(X),\quad j=0,1 .
$$

Here $h$ is the actual cubic primitive discrepancy,
$\mathcal K(1)=\mathcal K(t)=0$, $\mathcal K(t^2)=1$,
$\mathcal K(t^3)$ is constant, $\mathcal K(t^4)$ affine,
$\mathcal K(t^5)$ quadratic, and $\deg\mathcal R_j\le j+1$.
All proper $h$ values are live. No third marked action is
part of this lemma. Normalize the first proper clock to $1$;
the first two primitive equations give its self $1/2$, its
height $1/6$, and $\mathcal K(t^3)=3/2$.

At the second proper clock $r$, the actual test
$C_3=t(t-1)(t-r)$ vanishes on every available donor.
Since $\mathcal K(C_3)=1/2-r$, we obtain

$$
 h_r=\frac{r^3(2-r)}{6(2r-1)} .
 \tag{1}
$$

At $r=1/2$ the primitive $JC_3(r)=r^3(2-r)/12$
is nonzero, so the denominator is live. Also $r\ne2$
by live height and $r\ne0,1$ by distinctness.

If there is a third proper clock $z$, let
$L=(at+bt^2+ct^3)/6$ be the polynomial interpolating the
origin and the first three proper heights. Then $a+b+c=1$.
For $C=t(t-1)(t-r)(t-z)$ the actual first mark gives
$JL+LF=kC$, where $F=\mathcal K(L)-\mathcal R_0=f+gt$.
If $k=0$, coefficient comparison forces
$L=t^m/6$ with $m=1,2,3$. Equation (1) for $m=1$ would
give $(r-1)(r^2-r+1)=0$; for $m=3$ it gives $r=1$.
The real branch $m=2$ can only have $r=-1$. Now
$Q=\mathcal K(C)$ has its values $-JC/L$ at the three
actual earlier contacts, but the quadratic interpolant
at $1,-1,z$ is $(3zt^2+8t-18z)/10$. Its quadratic
coefficient is live. This contradicts that $Q$ is
affine: its degree-five-action inputs are not needed,
since $C$ has degree four.

Thus the chart is regular, $k\ne0$. The original first
mark quotient of the
[separated fourth/fifth calculation](../dirk14-eight-old-diffuse-d2-separated-five-cap/README.md)
gives $a,c\ne0$ and

$$
 F(1)=-6JL(1),\quad F(r)=-JL(r)/L(r),\quad
 k=c(1/4+g)/6,\quad z=-af/(6kr).
$$

These formulas divide only by the actual guards just
proved. Equation (1) gives
$b=-(2ar^2+ar-a-3r^2)/(r(2r-1))$.
The exact degree-two coefficient of the interpolation
of $Q$ at $1,r,z$ satisfies the **cleared** identity

$$
 5(r-2)(-2ar+a+r^2+r)U\,[t^2]Q=-6r P^2,
 \qquad
 P=(2r-1)(r^2-4r+1)a+3r^2(r+1),
 \tag{2}
$$

where
$U=8a^2r^4-28a^2r^3+30a^2r^2-13a^2r+2a^2
-6ar^4-3ar^3+3ar^2+18r^4$.
This is checked against Lagrange interpolation with the
actual nonzero heights and pairwise distinct clocks.
The multiplying factors on the left need not be assumed
nonzero to infer $P=0$ from the affine $Q$. If
$r^2-4r+1=0$, the remaining part $3r^2(r+1)$ is nonzero
since $r\ne0$ and $r=-1$ does not annul that quadratic.
Consequently the cleared equation determines
$a=-3r^2(r+1)/((2r-1)(r^2-4r+1))$.
Substituting in the same true quotient yields the exact
identity

$$
 D z=ab,\qquad D=6a^2+6ab-6a+b^2 .
 \tag{3}
$$

The replay proves (3) without dividing by $D$. It is
nonzero: if $D=0$, then $ab=0$, hence $b=0$ since
$a\ne0$; $D=6a(a-1)$ would give $a=1,c=0$.
The undivided separated **fourth** calculation uses
only the first two marks (not a third) and forces any
fourth separated clock $w$ to have $Dw=ab$, also at
its polar slope. Thus $w=z$ is required and no genuine
fourth row exists.

The same data disallow a certain **functional** at
a new label $y\ne0$ different from all previous proper
clocks. Suppose it is supported on the already paid
origin and proper clocks, agrees with
$p\mapsto\mathcal K(p)(y)$ on $P_5$, and for the actual
interpolants of the marked donor values satisfies

$$
 \mathcal R_j(y)-\mathcal K(L_j)(y)=d\,y^j,\qquad j=0,1 ,
 \tag{4}
$$

where $L_j(0)=0$ and $L_j$ gives $X^j h$ on those
earlier donors. The scalar functional annihilates
every paid polynomial vanishing on those donors.
If there are exactly two prior proper rows, this gives
$\mathcal K(C_3)(y)=1/2-r=0$, contradicting (1)'s live
denominator. If three, use $L_0=L,L_1=tL$ in (4),
and use $C$ in the scalar equation. Thus
$Q(y)=0$ and
$B_1(y)=0$ for
$B_1=\mathcal K(tL)-X\mathcal K(L)-\mathcal R_1+X\mathcal R_0$.
The undivided fourth identities are

$$
 (1-g)B_1=F^2-kQ,\qquad
 kB_1-FM=\frac{k}{10A_*}X(ab-DX),\quad
 A_*=9a^2+9ab-9a+2b^2\ne0 .
$$

The guard on $A_*$ is from the actual three regular
contacts in that same calculation. At $y$, the first
equation gives $F(y)=0$ over the reals and the second
gives $Dy=ab$. This contradicts (3) and $y\ne z$.
Neither identity requires dividing by a polar slope.
We will obtain exactly (4), with the actual later self
as $d$, when the first zero pool is reached.

## Literal tap replacement before any zero-pooled return

Use the original $A,u_s,u_t,H,h,K,R_j$ from the
two-pair frame. Choose real constants $\alpha_s,\alpha_t$,
not both zero, so that the two actual weighted
$wA u_q$ are $\alpha_q H$ modulo the vertical axes.
This is possible in both rank-one cases. In the
mixed case both constants are live, in the pure
first-head case $\alpha_s=0$ and $\alpha_t\ne0$.
Therefore at singleton rows $A u_q=\alpha_q h$
and over a pair with numerical clock $y$,
$\sum_{i\in y}w_i(Au_q)_i=\alpha_q\overline H_y$.
These are actual marked tap sum equations.

Both first physical pair heads occur before the
first singleton in the reversed chronology. Normalize
this first singleton to clock $1$. All proper clocks
remain nonzero and distinct as actual labels; all
scalar and marked degrees rescale accordingly.
Call the two head labels in these units still $s,t$.
For any scalar polynomial $p$, set the fixed
redistribution functional

$$
 \Xi(p)=c_0 p(0)+c_1p(1)-\alpha_s p(s)-\alpha_t p(t),
 \qquad c_1=\alpha_s s+\alpha_t t,\quad
 c_0=\alpha_s+\alpha_t-c_1 .
$$

Keep every singleton row and insert a virtual row
at a returned label with **nonzero** pool in its
actual return chronology. Replace the first two
heads by a single zero row at origin. At a
singleton start with the row's total actual tap
at each numerical label; use its pre-rescaling
height $g_i=h_i$. At a nonzero-pool return $y$
start with the actual weighted average of the
two physical rows on each numerical donor,
divided by $\overline w_y$, with height
$g_y=\overline H_y/\overline w_y$.
The first copy has no prior singleton donors and
all donors of both copies are available at the
return. In either kind of virtual row, subtract
$\alpha_q g_i$ from the combined tap at label
$q=s,t$ and place $c_0 g_i,c_1 g_i$ at origin
and the first singleton. By the original scalar
and pair-mark laws, the scalar action is then
$Jp+g_i(K(p)+\Xi(p))$.

For explicit causal and marked verification,
at an actual row let $W_q$ be its combined tap
at $q$, and $L_q=A u_q$ there. If the pool of
$q$ is nonzero, put $m_q=\overline w_q/w_{q_2}$.
The exact original later-copy tap is

$$
                   A_{i,q_2}=(W_q-L_q)/m_q .
$$

This identity also holds under the weighted
averaging at any nonzero-pool output row.
The earlier copy has true height zero by the
choice of $H$. The later copy has actual height
$h_{q_2}=\overline H_q/w_{q_2}$, so the remaining
tap $W_q-L_q$ times the virtual height $g_q$
is exactly the original later-copy marked
contribution; this also holds for a returned
row's actual self. If the later copy is not yet
available, then $W_q=L_q$ because the only
earlier input at $q$ has $u_q=1$. This last fact
uses no division, so also applies if an eventual
zero-pool return has not yet occurred. Thus
every retap is lower triangular, with the first
singleton available even at its own row.

Since $\Xi$ kills $1,t$, on the first singleton
the new actual origin/self two-tap row is the
trapezoid. Its new cubic discrepancy is $1/6$,
and the original singleton had pure cubic
primitive because $D_2$ is vertical. Therefore
$\sigma=\Xi(t^2)\ne0$, and the new true
auxiliary height on every row is $\widetilde h=\sigma g$.
All proper values are live by the full cofactor.
The six scalar laws have precisely the narrower
degrees in the local lemma, with
$\mathcal K=(K+\Xi)/\sigma$. The two marked laws
hold with $\mathcal R_j=R_j+c_1g_1$: replacement
of the effective tap into the zero-height first
copies has no marked contribution except the
added first-singleton tap at clock $1$, giving
the constant $c_1g_1$ for both marks. This
derives the narrower local flag in actual
chronology, not just at pooled scalar nodes.

If both pools are nonzero, the operation gives
six distinct live proper auxiliary rows (four
singletons and two virtual returns). The local
fourth obstruction already contradicts this.

## The first zero-pooled return

Otherwise stop at the **first** actual zero-pooled
return, of label $y$. All earlier auxiliary rows
have just been constructed, including any earlier
nonzero-pool return. By the exact early chronology
of the frame there are at least two prior singleton
rows. By the local fourth obstruction there are at
most three prior proper auxiliary rows in total.
The labels $y,0$ and all previous proper labels are
distinct.

Use the **unnormalized** pool of the two actual
physical $y$ rows now, with their original signed
weights. Its scalar read is $\overline H_y K(p)(y)$
because $\overline w_y=0$ and both vertical
directions sum to zero within each family. Its
true $u_q$ marked read is $\alpha_q\overline H_y$.
Do the same literal tap subtraction at each head
and add $c_0\overline H_y,c_1\overline H_y$
into origin and the first singleton. For every
other available nonzero virtual donor, the
previous tap identity applies with these
unnormalized sums too. For the zero-pooled
label $y$ itself, $u_y=1$ on both of its physical
copies, hence its combined scalar tap is exactly
$\alpha_y\overline H_y$ and none of it remains
after retapping. The first copy of any as yet
unreturned label similarly leaves nothing.

The resulting scalar functional is supported
only on the earlier auxiliary labels, and its
action is $\overline H_y\sigma\mathcal K(p)(y)$.
Both factors are live. In particular the unit
functional in the narrow local lemma is obtained
without using $\overline w_y$ as a divisor.
For any marked donor interpolant $L_j$ of the
previous $\widetilde h X^j$ values with
$L_j(0)=0$, the same remaining taps represent
the earlier original marks exactly, except for
the added first-singleton shift $c_1g_1$.
The true missing marked part at $y$ is not zero:
the earlier copy has height zero, while the
later copy's own original self $d=A_{y_2,y_2}$
contributes, after original weighting, exactly
$\sigma\overline H_y d\,y^j$.
Divide by $\sigma\overline H_y\ne0$ to get (4).
These are the actual two marked equations, not
a virtual self assigned to a zero-mass stage.

The local functional obstruction now applies
at either two or three prior proper rows and
excludes this first zero pool. The nonzero and
zero alternatives together complete the scoped
exclusion.

## Replay

The exact Python/SymPy receipt checks the retap identities,
the cleared collinearity, the third-clock identity, and both
monomial and functional tests. The original unpadded reads
and causal support arguments are in the proof. Use the
[two-disjoint-pair frame](../dirk14-degree-seven-c2-two-disjoint-pairs-frame/README.md)
first, and the separated fourth identities at public
`b54bd6d7`.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
