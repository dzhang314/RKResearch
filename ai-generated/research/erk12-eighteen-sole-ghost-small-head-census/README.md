# Exact small-head census for the last sole-ghost ERK12 room

**Scope.** Real width eighteen, order twelve, one internal ghost,
and remaining \(g=2,d=d_2e_2,f_6=7,f_4=4,f_3=2\).
If the number of distinct effective living head labels is at most
ten, necessarily there are exactly five head labels:
four true opposite-weight pairs of uniform nonzero head and one
head-effective **triple** at a fixed interior Lobatto root.
There are six dormant singleton rows at the other six Lobatto
labels (including the actual endpoints). The triple has true
nonzero scalar mass and three distinct nonzero head amplitudes,
with zero first and square head moments. Its clock is the sole
root of the actual affine column factor of \(Ae_2\).
This is a geometric reduction, not a closure of the triple
case or the larger-head case.

Use the [sole ghost live-defect reduction](../erk12-eighteen-sole-ghost-seven-live-defect/README.md),
[quartic entrance](../erk12-eighteen-sole-ghost-three-quartics/README.md)
and [dormant Hankel exit](../erk12-eighteen-sole-ghost-dormant-hankel/README.md).
The flags are
\[
 F_4=\mathbb R e_2+wP_2,\quad F_5=\mathbb R e_2+wP_3,\quad
 F_6\supset\mathbb R e_2+wP_4,\quad
 \operatorname{Ann}(E_6)=BwP_3 .
\]
The first two follow also by genuine clock shifts into \(F_5\)
and their dimensions. The genuine \(v=Ae_2\) is grade three,
and \(v_2=0=w_2\). On the living rows
\(v=wR(c)\), \(\deg R\le1\), by the same two-shift comparison.
Here \(R\ne0\): in the real first three physical rows
\(c_2\ne0\) and \(c_2 A_{32}=c_3^2/2\) with \(c_3\ne0\).
A zero \(c_3\) would make the literal row a duplicate of the
origin, contrary to the established stage floor.
Write \(N\ge5\) for the number of distinct living effective
head labels. The literal endpoint head reads vanish; the
sole ghost and both those endpoints are not counted as head.

## 1. Full local rank and exact small moments

There is no nonzero \(\operatorname{Ann}(E_6)\) row supported on
a single numerical clock: its head polynomial of degree at most
three would have to vanish on at least \(N-1\ge4\) other labels.
Consequently any group of living rows at one clock, or subset
of it, has full physical restriction rank in \(E_6\). In
particular distinct physical rows may not have identical
\(E_6\) reads at that clock, even where other dormant or
ghost rows share it.

The true moments \(bC^kw=0\) for \(0\le k\le9\) arise by
using \(wP_3\) through grade five and at most six additional
clock marks. For \(N\le10\) this gives zero first head pool
on every label. As physical head weights are individually
nonzero, each effective label has at least two head rows.
There are only seventeen living physical rows, with two
literal dormant endpoints, so \(N\le7\).
The \(0\le k\le7\) square head moments (two true \(F_5\)
head factors plus at most one additional mark) now make
every local square pool zero too.

## 2. The actual cubic column square is in the six-dimensional base

Suppose \(v^2\notin\mathbb R e_2+wP_4\). Then
\(F_6=\mathbb R e_2+wP_4+\mathbb R v^2\). On a single
living clock its numerical \(E_6\) rows depend only on the
values of \(1,w,w^2R^2\). If \(R\) vanishes there, that is a
rank at most two bank. An effective label with at most two
nonzero-head living rows cannot have its first and square
head moments zero: equal reads would be identical \(E_6\)
rows and unequal reads give an invertible two-by-two
weighted moment system. Thus \(R\) is nonzero at every
effective label. With \(R\ne0\) the local rank is at most
three, and the same moments force precisely three distinct
nonzero physical amplitudes at each head label. Therefore
\(3N+2\le17\), i.e. \(N=5\).

But the genuinely paid products
\[
                  b\bigl(v\,(w p_2(c))\,(w q_2(c))\bigr)=0,
                  \qquad p_2,q_2\in P_2
\]
have cost \(3+4+4=11\). Their numerical form on the head is
the third local pool times \(R p_2q_2\).
The products \(p_2q_2\) span \(P_4\); \(R\) is nonzero at all
five head labels, so Vandermonde forces the third head pool
zero at each. Three distinct nonzero amplitudes with all
first, second, and third moments zero would have all three
physical weights zero by an invertible Vandermonde.
This contradicts liveness. Thus \(v^2\) lies in the base.

## 3. Geometry of the sole exceptional fibre

Write \(v^2=wS_4(c)\) with \(\deg S_4\le4\); its possible
ghost coefficient is zero by the literal ghost reads.
On head labels with \(R\ne0\), the nonzero head value is
\(S_4/R^2\), independent of the physical peer. The zero
first pool then gives zero ordinary pool, and at least
two head rows. It has at most two such rows by full
local rank: the constant, the uniform head, and the
single other \(F_6\) direction have rank at most two
on the nonzero-head subcohort. Therefore it is a genuine
opposed pair.

If there is no effective root of \(R\), or the nonzero
head has a uniform read at that root too, all head pools
cancel as ordinary weights. The dormant scalar quadrature
must have seven distinct labels including 0 and 1, by
the degree-ten positive endpoint square. Counting at
least \(2N+7\) living rows then forces precisely five
pairs and seven distinct dormant rows at the seven
Lobatto labels. The previous dormant Hankel obstruction
applies to this geometry, independently of \(f_3=3\).

Otherwise \(\rho\), the unique root of \(R\), is an effective
clock with nonuniform head. There are at most three living
rows there, since \(1,w\) and the one extra \(F_6\) direction
span their reads. With nonuniform head and zero first and
square pools there must be exactly three distinct nonzero
head reads: otherwise the pooled weights of the two
different nonzero amplitudes both vanish, forcing a
singleton physical weight zero. Three distinct nonzero
amplitudes with both moments zero have nonzero ordinary
pool by the full quadratic Vandermonde. There are no
further living peers at \(\rho\); in particular \(\rho\)
is distinct from the two literal endpoints.

After canceling the \(N-1\) ordinary head pairs, the scalar
rule is supported on the dormant rows and this one triple
as one numerical pooled weight. This rule has at least
seven distinct labels including 0 and 1, but there are
at most \(17-2(N-1)-3+1=17-2N\) such labels. Thus \(N=5\)
and all six dormant clocks are distinct, none equaling
the exceptional clock. The real seven-clock scalar rule
is the fixed Lobatto rule by the standard endpoint hull
orthogonality argument. This forces \(\rho\) to be a fixed
interior root of \(D\) and the ordinary triple mass exactly
the positive mass at that root. No physical row of this
triple has been merged, and neither a new smaller tableau
nor a reverse through higher rooted grades is asserted.

In this exact geometry the literal endpoint models in \(E_6\)
are normalized and neither has an extra sixth-grade head
coefficient. Indeed at each of the four regular pairs the
unique extra \(F_6\) direction must distinguish the two
physical reads, by the full local rank. Both endpoint axes
are identically zero across those two rows, so their scalar
models, uniform head correction and ghost correction leave
no coefficient of that extra direction. Thus their \(F_6\)
remainders are in the six-dimensional base, which vanishes
at the terminal; the separated anchored endpoint formulas
give \(b_1=b_{18}=1/42\) and models \((X-1)D,XD\).
This last step does not assert the actual endpoint-pair lift
at grade five.
