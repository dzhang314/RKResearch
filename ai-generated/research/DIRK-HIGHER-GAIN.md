# A shared third-and-higher rank obstruction for triangular word order

**Written theorem.** Fix \(k\ge3\), let
\(N\coloneqq 2k^2+k-1\), and put \(m\coloneqq N-1\).
In either [word filtration](DIRK-LINEAR-WORD-BOUND.md#pairing-the-two-filtrations)
of a lower triangular method over a field with \(p!\ne0\), we prove
\[
 \dim F_{j+1}-\dim F_j\ge k
       \qquad (p\ge2m,\ m\le j\le p-m).
\]
No endpoint, sign, clock or primitive-diagonal restriction is used.
This is a written argument, not a Lean certificate.

The key point is that equality in the old rank count forces **two**
intervals where a rational vector of consecutive powers would
gain two degrees. But the primitive and the clock recurrences
together allow only two degrees in total at nonzero clocks.

## Reduction to two intervals

Write \(g\coloneqq k-1\), so \(m=2g^2+5g+1\).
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
with the virtual origin included, in the weak case. In its
notation the old bound is attained:
\[
 N-k=2g+1+2\sum_{i=1}^{2g+1}\min(i,g,2g+1-i).
\]
Thus \(\dim W=g\), all levels occur, and every level attains both
its unit entry cost and its full interval cost. Level \(g\)
starts at \(\kappa_a=g^2\). At that cut \(s-d_a=g\), so
\(\dim(S\cap E)=s-g=d_a\le\kappa_a\). Thus \(L_a\subset C\);
\(f_a=g\) says its rows have rank \(g\) on \(W\).
The last physical row of this prefix is therefore
\(b\coloneqq a-1=g^2+g\), since \(\kappa_a=a-g-1\).
The physical restrictions of \(L_a\) are the rows of \(D_b\):
their source rows in \(R\) annihilate \(W\), with the virtual
entry canceling the constant term without affecting the primitive
image. Extending annihilating rows by zeros now gives
\[
          \dim W_i=\operatorname{rank}(D_i|_{W_i})=g
                       \qquad(i\ge b).
\]
In particular \(P_i\) is injective on \(\ker D_i\).

From this point on \(\kappa\) grows at every cut. Levels \(g\)
and \(g+1\) therefore give the physical intervals
\[
       I=\{b+1,\ldots,b+2g\},\qquad
       J=\{b+2g+2,\ldots,\ell\},\qquad \ell=g^2+5g+1 .
\]
For either interval \(L\) put \(B_L=B[L,L]\) and \(X_L=X[L,L]\).
By the [clock-fiber argument](ANCHORED-CHRONOLOGICAL-RANK.md#how-much-can-repeated-clocks-cost),
\(U|_L\) has dimension \(g\) and splits by clocks. On a fiber
of size \(d\) its component lies in both the kernel and the image
of right multiplication by \(B_L\) on rows supported on that
fiber. Its dimension is therefore at most \(\lfloor d/2\rfloor\).
Equality in total requires every \(d\) even, each component of
dimension \(d/2\), equal to both that kernel and that image.
In particular \(B_L\) preserves each clock fiber and
\[
                 X_L B_L=B_L X_L,\qquad
                 \ker B_L=\operatorname{im}B_L,\quad
                 \operatorname{rank}B_L=g .
\]
Here and below the unqualified kernel and image are on columns.
For \(i=\max L\), extending \(\ker B_L\) by zeros on earlier
rows gives all of \(\ker D_i\), by dimension. In particular
the latter is clock-invariant and supported on \(L\).

## An invertible rational transfer

Write \(T,D,P\) for the matrices at prefix \(\ell\), and set
\(H\coloneqq\ker T\cap\ker D,\ h\coloneqq\dim H\).
Since the prefix through \(b\) already sees all of \(W\), \(H\)
is exactly the zero-clock part of \(\ker B_J\), extended by zeros.
Thus \(h\le\lfloor g/2\rfloor<g\).

Over \(\mathbb F(n)\), define
\(K_i(n)\coloneqq\ker(T_i-nD_i)\) for \(i\ge b\).
These spaces have dimension \(g\), and \(P_i\) is injective on
each, using the leading ranks of \(D_i\) and its restriction to
\(W_i\). Write \(K=K_\ell\). We claim there is a chain
\[
   r_a\in K(n+a)\ (0\le a\le g),\qquad
   P r_{a+1}=T r_a\ (0\le a<g),\qquad r_0\notin H .
\]
Restrict only the initial state to a fixed complement of \(H\);
subtracting its \(H\)-component affects no equation.
The \(g(\ell-g)\) constant shift rows are independent since \(P\)
has full row rank and every later state is unrestricted.
Extend them in any way to a square system of \((g+1)\ell-h\)
rows. This uses \(\ell+g^2-h=m-h\) primitive rows. In the
determinant there are two losses of \(g-h\):

* At zero the first state can be any vector in \(\ker T\)
  in the chosen complement, with all later states zero.
* At infinity divide every primitive row by \(n\).
  The limiting kernel contains \((u,X_\ell u,\ldots,X_\ell^g u)\)
  for \(u\in\ker D\) in the complement, by clock invariance.

Both losses follow by putting constant independent vectors of the
indicated kernel into a constant change of columns. Thus after
removing \(n^{g-h}\) the remaining degree is at most
\(m-2g+h<m-g\). At \(n=2,\ldots,m-g+1\), the successive inputs
\(p_{n-1},\ldots,p_{n+g-1}\) give a nonzero solution after truncation
and initial projection. Indeed, if the last \(g\ge3\) states
all truncated to zero, on three consecutive such inputs the clock
and primitive equations would be exact on the entire physical
space: the errors vanish through \(b\). The latter two inputs
are then positive clock powers of the first. They begin at the
same nonzero clock and impose different primitive ratios there.
For \(g=2\), if \(h=0\) use all three states, and if \(h=1\)
all clocks after \(\ell\) are nonzero so the last two suffice.
Thus all these determinants vanish identically. Injectivity of
\(P\) on consecutive kernels rules out a nonzero solution starting
with zero. This proves the claim.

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
proved \(\dim S_g\ge h+1\). Since \(\dim S_0=g\), the sequence
stabilizes by then, say at \(S\). The linear map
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
identity, using Cramer's rule for the rest. The transfer matrix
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

## Each interval forces two more degrees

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
As \(\ker B_L=\operatorname{im} B_L\), applying \(B_L\)
to the block equation now gives
\[
           X_L B_L R_L=B_L(C+nA)R_{\le c}
\]
of degree exactly \(d+1\). Thus some row of \(B_L R_L\)
at a nonzero clock has degree \(d+1\). On that row the original
block equation forces degree \(d+2\) for \(R_L\) itself.
Starting with \(d=0\) through row \(b\), the first interval
therefore forces degree at least two, and the second at least
four at a nonzero clock, contradicting the preceding bound.

## Consequence for the uniform stage count

Use \(d_1=3,\ d_2=6\) and \(d_k=2k^2+k-1\) for every
\(k\ge3\) in the [balanced two-sided count](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends).
The cumulative treatment at grade six is unchanged. Compared with
the isolated third-rank theorem, each \(k\ge4\) now adds one
stage to the lower bound at order \(2d_k\), and two at every
order above \(2d_k\). These gains count separate layers.
For example, the floors at orders 70, 128, and 256 are
**192, 474, and 1,330**. The [exact count check](dirk-higher-rank-count.py)
verifies the arithmetic, not the rank argument.

The local proof applies over every field with \(p!\ne0\).
For a method over a nonzero commutative unital ring, reduce the
tableau and the word identities modulo any maximal ideal; \(p!\)
is a unit whenever such a method exists. This gives the same
stage floor over the ring, without asserting ranks for its modules.

## Saving a second column with one unit of slack

Replace \(N\) there by \(2k^2+k-2\), so that
\(g=k-1\ge2\) and \(m=N-1=2g^2+5g\).
The same local conclusion holds in either word filtration:
\[
 \dim F_{j+1}-\dim F_j\ge k
       \qquad(p!\ne0,\quad p\ge2m,\quad m\le j\le p-m).
\]
The isolated-origin compression is unchanged: it tests the
positive powers through \(m\) with opposite grades through \(m-1\)
and uses degree \(m+1\) only in the errors. This is a written
argument, not a Lean certificate.

### Only one interval can be short

Assuming a gain at most \(g\), the old anchored count now has
at most **one unit of slack**:
\[
  N-k=2g+1+2\sum_{i=1}^{2g+1}\min(i,g,2g+1-i)-1.
\]
The error space has dimension \(g\), since even a dimension less
would violate the old bound at \(k-1\). In the count, entry
increments cost at most one each, and each missing positive level
loses its full interval cost as well. Thus both central levels
\(g,g+1\) occur. Each has \(\kappa\)-increase at least \(2g-1\),
and at most one is short of \(2g\).

At either central level,
\[
  2g-1\le d_c-d_a=(d_c-s)+(s-d_a),\qquad
               d_c-s\le s-d_a\le g ,
\]
so \(s-d_a=g\). At the start of level \(g\) this gives exactly
the same \(L_a\subset C\) and rank assertions as before:
the prefix through \(b=a-1=\kappa_a+g\le g^2+g\) sees all of
\(W\), and \(\operatorname{rank}(D_i|_{W_i})=g\) for \(i\ge b\).
After that point \(\kappa\) grows at every cut, so \(I,J\)
have lengths \(2g\) or \(2g-1\), separated by one row.
Their last index is \(\ell\le g^2+5g+1\), with the stronger
\(\ell\le g^2+5g\) if an interval is short.

### What survives on a short interval

Here \(\dim U|_L=g-1\) and \(\dim V|_L=g\).
The [clock-fiber proof](ANCHORED-CHRONOLOGICAL-RANK.md#how-much-can-repeated-clocks-cost)
puts \(U|_L\) in the row image of \(B_L\) and \(V|_L\) in its
row kernel. Hence both inclusions are equalities by rank-nullity.
In particular the **column** kernel of \(B_L\) is the annihilator
of \(U|_L\); it is clock-invariant of dimension \(g\).
Since \(U|_L\) has dimension \(g-1\) on \(2g-1\) coordinates,
its component on each clock fiber of size \(d\) has dimension
exactly \(\lfloor d/2\rfloor\) (the upper bounds sum to at most
\(g-1\)). The column kernel on the zero clock therefore has
dimension at most \(\lceil g/2\rceil\).

Thus on **both** intervals \(\ker D_{\max L}\) is the extended
column kernel of \(B_L\), supported on \(L\) and clock-invariant,
as required for the rational transfer. In particular
\(h=\dim H\le\lceil g/2\rceil\), with
\(h\le\lfloor g/2\rfloor\) if \(J\) is full. In all cases \(h<g\).

### The determinant still has enough roots

For the same chain of \(g+1\) states, the degree after the two
endpoint losses is bounded by
\[
          \ell+g^2-h-2(g-h)=\ell+g^2-2g+h .
\]
There are \(m-g\) available roots. Unless \(g=2,\ h=1\),
the previous nonvanishing argument still applies: for \(g\ge3\)
the final three states suffice, and with \(h=0\) the entire
chain is available. With \(\ell\le g^2+5g\), the degree is at most
\(m-2g+h<m-g\). Otherwise \(J\) is full and the bound is
\(m+1-2g+h\), still strictly below \(m-g\) for \(g\ge3\)
or \(h=0\).

**Two-state case \(g=2,\ h=1\).**
Here \(m=18,\ \ell\le15\). Only a single transition out of a
state not in \(H\) is needed: then \(S_1\) contains \(H\) strictly,
so \(S_1=K(n)\) and the descending flag is already stable.
Take the two-state pencil with the same initial complement.
Its degree after both endpoint losses is at most
\[
             \ell+2-1-2=\ell-1.
\]
There are 17 starts. Each vanishing projected pair has its
first column restricting into \(H\) and its second column
restricting to zero through \(\ell\). Thus the union of all
\(r\) such pairs consists of independent columns in a space
of dimension \(19-\ell\).

If \(\ell=15\), both intervals are full, so the nonzero \(H\)
requires a zero-clock pair in \(J\). No two consecutive columns
can vanish through row 15: their exact clock and primitive
relations on the remaining proper clocks would conflict. Hence
vanishing pairs cannot overlap, giving \(2r\le4\).

If \(\ell\le14\), three successive vanishing pairs are impossible:
their three second columns would all vanish through \(\ell\),
contrary to the usual three-input argument. Thus each run of
vanishing pairs has length one or two, and their union has
at least \(3r/2\) columns. Hence \(3r/2\le19-\ell\).
In both cases \(17-r>\ell-1\), so the required chain exists.

### Degree growth

The no-predecessor argument, stable-image construction,
prefix normalization and upper bound of two degrees at a
nonzero clock are unchanged. One full interval forces growth
by two as before. For a short interval use the same block equation
\[
               (X_L-nB_L)R_L=(C+nA)R_{\le c}.
\]
The lifting argument used only that \(\ker D_{\max L}\)
is supported on \(L\), so \(A\) is still injective on
\(\ker D_c\) modulo \(\operatorname{im}B_L\).
If \(d\) is the degree through \(c\), the right side therefore
has degree \(d+1\) even in that quotient. The left side there
is just \(X_L R_L\), so some nonzero-clock row has degree at
least \(d+1\). Two intervals force growth by at least three
in total, contradicting the upper bound.

### The resulting uniform floors

Now use \(d_k=2k^2+k-2\) for all \(k\ge3\), with the first two
thresholds unchanged. Relative to the count above, each such layer
adds one stage at order \(2d_k\) and two at every higher order.
The first change is at order 38; the floors at orders 38, 39, 40,
70, 128, and 256 are **81, 85, 88, 196, 480, and 1,340**.
These are written, all-ring word-stage bounds by the same residue-field
argument. The [count check](dirk-higher-rank-count.py) includes this
second threshold improvement.
