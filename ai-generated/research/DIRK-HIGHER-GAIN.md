# A shared third-and-higher rank obstruction for triangular word order

**Written theorem.** Fix \(k\ge3\) and put
\[
         N\coloneqq 2k^2+k-2,\qquad m\coloneqq N-1.
\]
In either [word filtration](DIRK-LINEAR-WORD-BOUND.md#pairing-the-two-filtrations)
of a lower triangular method over a field with \(p!\ne0\),
\[
 \dim F_{j+1}-\dim F_j\ge k
       \qquad(p\ge2m,\quad m\le j\le p-m).
\]
No endpoint, sign, clock or primitive-diagonal restriction is used.
This is a written argument, not a Lean certificate.

If the rank increased by less than \(k\), the old rank count
would have only one unit of slack. We will show that this forces
two intervals of rows on which a rational matrix of consecutive
powers gains at least three degrees in total. Yet the clock and
primitive recurrences together allow at most two.

## Reduction to two intervals

Write \(g\coloneqq k-1\), so \(m=2g^2+5g\).
Apply the [isolated-origin compression](DIRK-LINEAR-WORD-BOUND.md#one-rank-step-with-no-physical-endpoint-assumption)
with \(N\) columns. For independence we need only degrees through
\(m\): a polynomial in the kernel has zero constant term, and testing
its remaining coefficients against the opposite powers
\(0,\ldots,m-1\) uses \(j+m-1\le p-1\). The shifted Cauchy
denominators are at most \(2m\). The error equations through
degree \(m+1\) are paid by \(m+1\le j+1\).

Suppose the gain is at most \(g\). After the isolated virtual row
zero, write \(X,B,W\) for the physical diagonal clock, lower
triangular primitive and common error space. The physical columns
\(p_1,\ldots,p_m\), in ordinary powers, form a basis, with
\[
  p_1\in\operatorname{im}X+W,\qquad
  p_{a+1}-Xp_a\in W\ (1\le a<m),\qquad
  (a+1)Bp_a-Xp_a\in W\ (1\le a\le m).
\]
The number of zero clocks is at most \(g\), since on these rows
every input is a restriction of a vector in \(W\).

For a prefix of \(i\) physical rows, subscript \(i\) denotes that
restriction or leading block. Let \(P_i\) be a full-row-rank
matrix with kernel \(W_i\), and put
\[
             T_i\coloneqq P_i X_i,\qquad D_i\coloneqq P_i B_i .
\]
Any row killing both \(X_i,W_i\) kills all inputs. Thus \(T_i\)
has full row rank, and then so does \(D_i\) by the primitive
equation.

Use the [anchored count](ANCHORED-CHRONOLOGICAL-RANK.md)
with the virtual origin included. The error space has dimension
\(g\): any smaller dimension would violate the old bound at
\(k-1\). In the notation of that proof,
\[
  N-k=2g+1+2\sum_{i=1}^{2g+1}\min(i,g,2g+1-i)-1 .
\]
The \(2g+1\) level entries cost at most one each, and the sum
bounds the interval costs. Missing a level also forfeits its full
interval cost. Hence levels \(g,g+1\) both occur, each gaining
at least \(2g-1\) in \(\kappa\), and at least one gaining \(2g\).
For either interval of cuts from \(a\) to \(c\),
\[
  2g-1\le d_c-d_a=(d_c-s)+(s-d_a),\qquad
                      d_c-s\le s-d_a\le g .
\]
Thus \(s-d_a=g\). At the start of level \(g\) this gives
\(\dim(S\cap E)=s-g=d_a\le\kappa_a\), so \(L_a\subset C\).
Since \(f_a=g\), these rows have rank \(g\) on \(W\).
The prefix through physical row \(b=a-1=\kappa_a+g\le g^2+g\)
therefore sees all of \(W\); the inequality sums the entry and
interval costs through the start of level \(g\).
The physical restrictions of \(L_a\) are the rows of \(D_b\):
their source rows in \(R\) annihilate \(W\), with the virtual
entry canceling the constant term without affecting the primitive
image. Extending annihilating rows by zeros now gives
\[
          \dim W_i=\operatorname{rank}(D_i|_{W_i})=g
                       \qquad(i\ge b).
\]
In particular \(P_i\) is injective on \(\ker D_i\).

From this point on \(\kappa\) grows at every cut. Thus the two
central intervals \(I,J\) of physical rows start at \(b+1\)
and \(\max I+2\) respectively. Each is full (length \(2g\))
or short (length \(2g-1\)), and at least one is full. Their
last index is \(\ell=\max J\le g^2+5g+1\), with strict
inequality if an interval is short.

For either interval \(L\), put \(B_L=B[L,L]\) and \(X_L=X[L,L]\).
The [clock-fiber argument](ANCHORED-CHRONOLOGICAL-RANK.md#how-much-can-repeated-clocks-cost)
puts \(U|_L\) in the row image of \(B_L\) and \(V|_L\) in its
row kernel. Their dimensions are \(d_c-s=|L|-g\) and
\(s-d_a=g\), so both inclusions are equalities. The space
\(U|_L\) splits by clocks. On a fiber of size \(d\) its component
lies in both the kernel and image of right multiplication by
\(B_L\) on rows supported on that fiber. Thus its dimension
is at most \(\lfloor d/2\rfloor\), with equality since the bounds
sum to at most \(\lfloor|L|/2\rfloor=|L|-g\).

Hence the **column** kernel of \(B_L\), the annihilator of
\(U|_L\), is clock-invariant, of dimension \(g\), with
\(\lceil d/2\rceil\) dimensions per fiber. Extending it by zeros
on earlier rows gives all of \(\ker D_{\max L}\), by dimension.
On a full interval all fiber sizes are even, so the row kernel
and image on each fiber both equal the corresponding component
of \(U|_L\). On such an interval \(B_L\) preserves each clock fiber and
\[
                 X_L B_L=B_L X_L,\qquad
                 \ker B_L=\operatorname{im}B_L .
\]

## An invertible rational transfer

Write \(T,D,P\) for the matrices at prefix \(\ell\), and set
\(H=\ker T\cap\ker D,\ h=\dim H\).
Since the first \(b\) rows already see all of \(W\), \(H\)
is exactly the zero-clock part of \(\ker B_J\), extended by
zeros. Thus \(h\le\lceil g/2\rceil<g\), and
\(h\le\lfloor g/2\rfloor\) if \(J\) is full.

Over \(\mathbb F(n)\), define
\(K_i(n)\coloneqq\ker(T_i-nD_i)\) for \(i\ge b\).
These spaces have dimension \(g\), and \(P_i\) is injective on
each, using the leading ranks of \(D_i\) and its restriction to
\(W_i\). Write \(K=K_\ell\). We seek a chain
\[
   r_a\in K(n+a)\ (0\le a\le t),\qquad
   P r_{a+1}=T r_a\ (0\le a<t),\qquad r_0\notin H .
\]
Use \(t=g\) except at \(g=2,h=1\), when \(t=1\).

Restrict only the initial state to a fixed complement of \(H\);
subtracting its \(H\)-component affects no equation.
The \(t(\ell-g)\) constant shift rows are independent since \(P\)
has full row rank and every later state is unrestricted.
Extend them in any way to a square system of \((t+1)\ell-h\)
rows. This uses \(\ell+tg-h\) primitive rows. In the
determinant there are two losses of \(g-h\):

* At zero the first state can be any vector in \(\ker T\)
  in the chosen complement, with all later states zero.
* At infinity divide every primitive row by \(n\).
  The limiting kernel contains \((u,X_\ell u,\ldots,X_\ell^t u)\)
  for \(u\in\ker D\) in the complement, by clock invariance.

Both losses follow by putting constant independent vectors of the
indicated kernel into a constant change of columns. Thus after
removing \(n^{g-h}\) the remaining degree is at most
\(\ell+tg-2g+h\). At \(n=2,\ldots,m-t+1\), the successive inputs
\(p_{n-1},\ldots,p_{n+t-1}\) solve the system after truncation
and initial projection. We count the nonzero solutions.

**Ordinary case \(t=g\).** No three consecutive inputs vanish
through \(\ell\): otherwise on these inputs the clock and
primitive equations are exact, since their errors vanish through
\(b\). The latter two inputs then start at the same nonzero
clock, forcing two different values on the primitive diagonal
there. Thus all \(m-g\) starts give nonzero solutions, using the
last three states if \(g\ge3\) and all three if \(g=2,h=0\).
The residual degree is at most \(m-2g+h<m-g\)
if \(\ell\le g^2+5g\). Otherwise \(J\) is full and the bound
is \(m+1-2g+h\), still below \(m-g\) for \(g\ge3\) or \(h=0\).

**Two-state case \(g=2,\ h=1\).** Here \(m=18,\ \ell\le15\)
and the residual degree is at most \(\ell-1\). Of 17 starts,
each vanishing projected pair has its first column restricting
into \(H\) and its second restricting to zero through \(\ell\).
The union of all \(r\) such pairs therefore consists of
independent columns in a space of dimension \(19-\ell\).

* If \(\ell=15\), \(J\) is full, so \(H\ne0\) requires a
  zero-clock pair in \(J\). Thus two consecutive columns cannot
  vanish through row 15: their exact relations on the remaining
  nonzero clocks would conflict. Hence the pairs cannot overlap
  and \(2r\le4\).
* If \(\ell\le14\), three successive vanishing pairs are impossible
  by the three-input argument applied to their second columns.
  Each run has length one or two, so the union has at least
  \(3r/2\) columns. Thus \(3r/2\le19-\ell\).

In both cases \(17-r>\ell-1\). These counts force every such
determinant to vanish identically. Since the constant shift rows
are independent, there is a nonzero rational solution. It cannot
start with zero by injectivity of \(P\) on the successive kernels.

No predecessor can map to a **nonzero** element of \(H\):
if \(u\in K(n)\) and \(Tu=Pv\) with \(v\in H\), then through
the end of \(I\) the predecessor is killed by \(T_i,D_i\).
It therefore vanishes through \(b\). Hence \(X_\ell u=v\)
exactly, since their difference is in \(W_\ell\), and \(v\)
is supported only at clock zero. Thus \(v=0\).

Let \(\sigma\) denote the shift \(n\mapsto n+1\). Put
\[
       S_0\coloneqq K(n),\qquad
       S_{a+1}\coloneqq\{u\in K(n):Tu\in P\sigma S_a\}.
\]
These spaces decrease, contain \(H\), and by the chain just
proved \(\dim S_t\ge h+1\). Since \(t\ge g-h\), one
inclusion is equality and the sequence stabilizes, say at \(S\).
The linear map
\(M=(P|_{\sigma S})^{-1}T:S\to\sigma S\) has kernel \(H\).
Its image misses \(H\) except at zero by the predecessor
observation. Thus \(S_*\coloneqq\sigma^{-1}(\operatorname{im} M)\)
is a nonzero complement of \(H\) in \(S\), and
\(T S_*=P\sigma S_*\). For a rational basis matrix \(R\) of
\(S_*\) there is an invertible rational matrix \(G\) with
\[
                   P R(n+1)G(n)=T R(n).
\]

## A nonzero clock allows at most two degrees

Write \(R_{\le i}\) for its first \(i\) rows and \(R_a\) here
for an individual row. Every prefix \(i\ge b\) retains full
column rank. Indeed the transfer and pencil restrict to each
prefix since annihilating rows extend by zeros. Hence
\(\operatorname{rank}T_i R_{\le i}=\operatorname{rank}R_{\le i}\)
by injectivity of \(P_i\) on \(K_i(n+1)\) and invertibility of
\(G\). If rank drops on deleting row \(i>b\), the last axis
lies in the column space of \(R_{\le i}\). Its pencil equation
forces \(X_{ii}=B_{ii}=0\), because \(P_i e_i\ne0\),
contradicting that rank equality.

Use a basis with \(R_{\le b}\) regular and of full rank at
infinity: turn a row minor of maximal growth there into the
identity by right multiplication, using Cramer's rule for the rest. The transfer matrix
changes accordingly, remaining rational and invertible.
The value of \(R_{\le b}\) at infinity lies columnwise in
\(\ker D_b\). Thus \(P_b R_{\le b}(n+1)\) has full rank at
infinity, and the transfer shows \(G\) is regular there.

Work modulo rational rows regular at infinity, as a vector space
over \(\mathbb F\). The map
\[
                        \mathcal D f=f(n+1)G(n)
\]
is well-defined and linear over this field. The rows of \(R\)
span a finite-dimensional subspace there, on which \(\mathcal D\)
is diagonalizable: each row class is zero or an eigenvector with
eigenvalue \(x_a=X_{aa}\). Indeed \(R(n+1)G-X_\ell R\) has
columns in \(W_\ell\) and is regular through \(b\), hence regular
everywhere. The same reasoning makes
\(B_\ell R-z X_\ell R\) regular, where \(z=1/n\).
Thus for every proper clock \(x_a\ne0\), the class of \(zR_a\)
belongs to **that same span**, by the primitive equation.

For such a row,
\[
    (\mathcal D-x_a)(zR_a)
             \equiv -x_a\frac{z^2}{1+z}R_a .
\]
Each further application of \(\mathcal D-x_a\) raises the
vanishing order of the scalar factor by at least one, since
the shift sends \(z\) to \(z/(1+z)\). Thus a power of
\(\mathcal D-x_a\) annihilates this class. Diagonalizability
forces the first application already to give zero. Hence every
row at a nonzero clock grows at most as \(n^2\).

## The two intervals force at least three degrees

For \(L=I\) or \(J\) let \(c=\min L-1\) and let \(R_L\)
be the corresponding rows. Write \(E\) for any constant linear
map from the first \(c\) rows to the block, agreeing on \(W_c\)
with the restriction of the unique lift in \(W\). Canceling the
pencil error with this map gives
\[
 (X_L-nB_L)R_L=(C+nA)R_{\le c},\qquad
 C=E X_c,\quad A=B[L,1{:}c]-E B_c ,
\]
where \(1{:}c\) includes row \(c\).
The map \(A\) on \(\ker D_c\) is injective modulo
\(\operatorname{im} B_L\). Otherwise for \(0\ne u\in\ker D_c\)
choose \(v\) with \(B_L v=-Au\). Then the primitive of \((u,v)\)
is the lift of \(B_c u\in W_c\) through this block, so
\((u,v)\in\ker D_{\max L}\). But that kernel is supported on
\(L\), a contradiction.

Let \(d\) be the largest degree at infinity of \(R_{\le c}\).
Its nonzero leading matrix lies columnwise in \(\ker D_c\).
In the quotient by \(\operatorname{im}B_L\) the block equation
therefore forces degree \(d+1\) for the class of \(X_LR_L\).
So at least one row at a nonzero clock has degree at least \(d+1\).

On a full interval \(\ker B_L=\operatorname{im}B_L\), and applying
\(B_L\) to the block equation gives
\[
           X_L B_L R_L=B_L(C+nA)R_{\le c}
\]
of degree exactly \(d+1\). Thus some row of \(B_L R_L\)
at a nonzero clock has degree \(d+1\). On that row the original
block equation forces degree \(d+2\) for \(R_L\) itself.
Starting with \(d=0\) through row \(b\), both intervals force at
least one additional degree, and at least one forces two.
Thus the second interval produces degree at least three at a
nonzero clock, contradicting the upper bound.

## The resulting uniform floors

Use \(d_1=3,\ d_2=6,\ d_k=2k^2+k-2\) for every \(k\ge3\)
in the [balanced count](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends).
The [cumulative treatment at grade six](DIRK-EARLY-GAINS.md#count)
is unchanged. A method over a nonzero commutative unital ring
has \(p!\) a unit by the tall word; reducing modulo any maximal
ideal now gives the same stage floor over the ring. The floors
at orders 38, 39, 40, 70, 128 and 256 are
**81, 85, 88, 196, 480 and 1,340** for these thresholds.
The [grade-eighteen proof](DIRK-THIRD-GAIN-18.md#consequence-for-the-stage-floor)
lowers the third threshold by one further grade, giving
**83, 87, 90, 198, 482 and 1,342** at the same orders.

### Consequence for the uniform stage count

For comparison, the longer bank \(N=2k^2+k-1\) leaves no slack,
so both intervals are full. This yields the same local gain with
that larger threshold. Using just those thresholds gives **192, 474 and 1,330** at orders 70, 128 and 256.
Relative to that count, each improved layer first adds one stage at
order \(2d_k\), and two at every higher order. The
[exact count check](dirk-higher-rank-count.py) verifies the
arithmetic, not the rank argument.

The [two-slack continuation](DIRK-SUPPORTED-TWO-SLACK.md)
uses a common dead-kernel quotient to rule out the supported
central intervals. The [grade-thirty-three proof](DIRK-FOURTH-GAIN-33.md) also eliminates the
first-deficient interval for the fourth gain, giving 1,344 stages at
order 256. The [general first-deficient proof](DIRK-ALL-FIRST-DEFICIENT.md)
eliminates that interval for every higher gain, giving 1,350 at order 256.
