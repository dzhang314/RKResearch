# The sole internal ghost with one invariant core direction

**Scope.** Let a strict real eighteen-stage tableau have true ordinary
rooted order at least twelve, exactly one zero output at an internal
position $g$, and $f_6=6$. If its maximal clock-invariant core of $F_5$
has dimension one, then necessarily $g=2$ and $d=Ac-c^2/2$ is a nonzero
multiple of the physical axis $e_2$. Moreover this whole subcase is
impossible when $b^T A=b^T(I-C)$ and $\dim L_5=5$. Nonzero first
backward residual or minimal backward rank four remain open here.
Other core sizes, $f_6=7$, and multiple ghosts are not covered.

Use grade = size minus one, as in the
[pure ghost ingress](../erk12-eighteen-pure-ghost-ingress/README.md).
That ingress gives $f_5=5$ and the genuine $e_g\in F_5$.
By clock invariance the assumed one-dimensional maximal core is
$U=\mathbb R e_g$. True pure growth and the degree-five outgoing
Hermite gain show $F_6=F_5+CF_5$ (there is one new dimension and
$F_5$ cannot be invariant). The usual rank-one clock decomposition
with head $w$ now gives
\[
 F_5=U+wP_3(c),\qquad F_6=U+wP_4(c).
\]
Take the gauge $w_g=0$. There are at least five effective labels,
i.e. labels with nonzero physical $w$ away from the literal ghost.
At every such physical head read its own actual weight is nonzero.
Do not identify any live row of clock $c_g$ with the ghost axis.

## 1. The actual ghost correction excludes a quadratic head

As $d,Cd,C^2d,C^3d\in F_5$, successive clock comparison puts
$d$ in $U+\mathbb R w$ (compare polynomials of degree at most
four on the at least five effective labels). Suppose it is a
head rather than in $U$. Then $F_6=U+dP_4(c)$, and the true
$d^2,Cd^2$ through $F_5$ give
\[
                        d^2=\alpha e_g+G(c)d,\qquad \deg G\le2 .
\]
There are actual live head reads, so $G\ne0$. At any live row
with $d_i\ne0$ this gives $G(c_i)=d_i$.

There must be a live row with $c_i\ne0,d_i=0$; otherwise the
exact paid ordinary scalar test would give
$\int_0^1 XG(X)^2\,dX=b^T C G(c)d=0$.
It uses only the just-proved matching reads, the zero ghost
weight, and the actual grade-two pure $d$. Choose the earliest
such physical row. In the three true degree-at-most-five inputs
\[
                       C^k(G(c)-d),\qquad k=1,2,3 ,
\]
subtract their actual ghost coordinate by the genuine
$e_g\in F_5$. This does not shift any scalar model.
All prior physical reads vanish: live predecessors
are either at clock zero or matching, and the only ghost
was literally cleared. By strictness the three advances
at the receiving row are zero. There all $F_6$ vanish
because $d_i=(e_g)_i=0$. Thus
$\int_0^{c_i} X^kG(X)\,dX=0$ for $k=1,2,3$.
Rescaling the nonzero $c_i$ gives the ordinary fixed
nonsingular size-three $X$-Gram, a contradiction.
The receiving clock need not be positive; rescaling is an
algebraic substitution and the fixed Gram is on $[0,1]$.

This proves $d\in U$. The actual $d_2=-c_2^2/2\ne0$
(literal origin duplication otherwise) pins $g=2$.
In this branch the axis $e_2$ is actually grade two.
The genuine cubic $v=Ae_2$ is nonzero already at row 3:
if $A_{32}=0$, true $d_3=0$ would give $c_3=0$ and
$A_{31}=0$, another literal origin duplicate.
In fact $A_{32}c_2=c_3^2/2\ne0$.

## 2. The full live terminal forces at least eleven head labels

Now assume also $b^T A=b^T(1-C)$ and $\dim L_5=5$.
The physical last output is live and therefore $c_{18}=1$.
The true $E_6$ has dimension thirteen, so $L_5=\operatorname{Ann}(E_6)$.
Every backward row in $L_5$ vanishes at the actual terminal
because $A e_{18}=0$ and $(1-C)e_{18}=0$. Hence $e_{18}\in E_6$.
Its product with each true $F_5$ is paid and shows that
$F_5$, and consequently $F_6=F_5+CF_5$, vanish on the
literal terminal. The actual origin is zero on all pures as well.

The true scalar model of $e_{18}$ is
$f=XD$, where $D=L_6'/42$ (the fixed normalized Lobatto derivative).
Its literal endpoint reads give $f(0)=0,f(1)=1$ and the
five paid tests $(1-X)X^j$ for $0\le j\le4$ give the
$X(1-X)$ orthogonality for $f/X$. This is a genuine grade-six
marker independently of any positive lower endpoint. Write
\[
                     f(c)=e_{18}+\beta e_2+w q(c),
                     \qquad \deg q\le4 .
\]

The correctly paid head moments are $b^T C^k w=0$ for
$0\le k\le9$ and $b^T C^k w^2=0$ for $0\le k\le7$.
The first use the grade-five $wP_3$ and scalar grade
six; the second use two of those genuine heads and
one extra clock. Let $N$ be the number of effective
labels and $M_1,M_2$ the first and square ordinary
head pools at those labels. If $M_1=M_2=0$ at any
effective label $\lambda$, its nonzero numerical row
$(Bw)|_\lambda$ really annihilates $E_6$: its scalar,
head, and literal ghost-axis tests vanish on that
fibre. This argument needs no nondegenerate global $B$.
Different such rows are physically disjoint.

If $N\le8$, both sets of pools vanish everywhere by
Vandermonde, giving at least $N$ independent localized
annihilators in the full rank-five room. Since $N\ge5$,
$N=5$ and the entire $\operatorname{Ann}(E_6)$ would
be $C$-invariant. This is impossible by the outgoing
degree-five backward Hermite gain: that invariant
rank-five room, its actual advance, and its paid
primitive residuals go into $\operatorname{Ann}(E_5)$,
of rank seven, but require three new directions.
The six ordinary reflected scalar rows are independent
modulo $\operatorname{Ann}(E_6)$ by the paid Hilbert
tests, as in the pure ghost ingress. No use is made of
a nonsingular diagonal weight at the ghost. This part did not use
terminal membership or any backward-rank equality, so $N\ge9$ in
the scope of the first paragraph even without later alignment.

If $N=9$ or 10, the first pools still vanish. The square
pools are not all zero since otherwise there would again
be $N>5$ disjoint annihilators. Ordinary interpolation
of the square moments writes them as $S(\lambda)/H'(\lambda)$
on their monic hull $H$, with $\deg S\le N-9\le1$.
Thus at most one square pool is zero. Pair the actual
marker relation locally with $Bw$; its terminal and
ghost terms vanish, and its scalar read pairs to zero
because $M_1=0$. Hence $q(\lambda)M_2(\lambda)=0$.
There are more than four nonzero squares, so $q=0$.
Then all actual head-active labels would be zeros of
the fixed $f=XD$, of which there are at most six.
This contradiction proves **$N\ge11$**.

## 3. A terminal factor contradicts a true primitive

The genuine cubic $v=Ae_2$ and its two first clock
advances imply $v=w R(c)$ with $R$ nonzero of degree
at most one. Its core coefficient vanishes at row 2
by strictness. Its true square is $v^2=w P(c)$ with
$\deg P\le4$, again with zero ghost read.
On each actual head mark $w R^2=P$ and $f=wq$.
These give the true polynomial identity
\[
                          fR^2=Pq
\]
since the two sides have degree at most eight and
match at $N\ge11$ distinct labels. Both $P,q$ are nonzero.
This does not divide by $R$ on physical reads where it vanishes.

If $R$ is constant, take the head read $w$ fitted by
$P/R^2\mid f$. Otherwise rescale $R,v,P$ so $R$ is monic affine,
and write $s=\operatorname{ord}_R f\in\{0,1\}$,
$a=\operatorname{ord}_R P$, $c=\operatorname{ord}_R q$.
Then $a+c=s+2$. If $a\le s$, take the actual head
read $wR^2$ fitted by $P\mid f$. If $a=s+1$,
take $wR$ fitted by $P/R\mid f$; at the root of $R$
there is either no head (when $s=0$, by actual $f=wq$)
or both fitted sides are zero (when $s=1$).
If $a=s+2$, then $q$ is nonzero at that root and
the actual relation $f=wq$ fits $w$ by $P/R^2\mid f$
there as well. These exhaust the possibilities.
In all cases we have a nonzero factor $P_*\mid f$ of
degree at most four fitted by an actual head read
$w_*$, with both $w_*,Cw_*$ in the real $F_5$ bank.

Choose $M=X$ if $P_*(0)\ne0$, and $M=1$ otherwise.
The actual grade-five input $M(c)(P_*(c)-w_*)$
with its literal ghost read subtracted by $e_2$ has
nonzero model $M P_*$, so it has a first nonzero
physical read by grade-five separation. That row is
off head and ghost and has nonzero numerical clock $x$.
It is either the actual terminal at 1 or a nonzero
root of $D$ by the true terminal marker relation.
Also $P_*(x)\ne0$. All $F_6$ vanish there, and
strictness gives the genuine scalar contradiction
\[
                           J[M P_*](x)=0.
\]
The [independently checked fixed omitted-factor gate](../erk12-eighteen-six-pure-surplus/README.md#2-low-degree-multipliers-and-a-one-primitive-fixed-factor-gate)
excludes precisely this for every degree-at-most-four
factor of $XD$, including factors containing $X$.
That scalar gate is independent of the six-pure
tableau hypotheses of its source: it is the fixed
five-root divisor test at the split prime 181.

The rooted proof is written. Its three-by-three Gram
and fixed factor data are independently exact; the
packet adds no native proof of the full width bound.

