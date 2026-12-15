# Two repeated-clock intervals force the third DIRK rank gain

**Written argument.** For either [word filtration](DIRK-LINEAR-WORD-BOUND.md#pairing-the-two-filtrations)
of a lower triangular method over a field with \(p!\ne0\), we prove
\[
     \dim F_{j+1}-\dim F_j\ \ge 3
       \qquad(p\ge38,\quad19\le j\le p-19).
\]
No sign, nonzero-diagonal, distinct-clock or physical endpoint
hypothesis is imposed. This covers ordinary rooted order as well.
Passing to one maximal residue field gives the corresponding stage
count over every nonzero commutative unital ring admitting the method.
This is not a Lean verification.

The previous local estimate required 21 columns. With 20 columns,
failure of the third gain would force equality in every step of the
rank count. In particular, two separate intervals of four rows would
each consist of two repeated-clock pairs. We use three consecutive
powers to show that these intervals share a clock. This requires four
occurrences of that clock, although only three are possible.

## The equality case of the anchored count

Apply the [isolated-origin compression](DIRK-LINEAR-WORD-BOUND.md#one-rank-step-with-no-physical-endpoint-assumption)
with \(N=20\). Independence is needed only through degree 19:
a polynomial in the kernel has zero constant term, and testing its
remaining 19 coefficients against the opposite powers \(0,\ldots,18\)
uses \(j+18\le p-1\) and the shifted Cauchy matrix with denominators
at most 38. Degree 20 is used only for the paired errors, paid by
\(20\le j+1\).

Suppose the gain is at most two. After the isolated virtual row zero,
write \(X,B,W\) for the physical diagonal clock, lower triangular
primitive and common error space. The 19 physical columns
\(p_1,\ldots,p_{19}\), in ordinary powers, form a basis and satisfy
\[
  p_1\in\operatorname{im}X+W,\qquad
  p_{j+1}-Xp_j\in W\ (1\le j<19),\qquad
  nBp_j-Xp_j\in W\ (n=j+1,\ 1\le j\le19).
\]
Here \(j\) now indexes powers. The clock recurrence bounds every
clock multiplicity by three: on its coordinates all inputs lie in
the span of the first input and the restrictions of \(W\).
At clock zero the first input is already in that restriction, so
the limit there is two.

On the first \(i\) physical rows, let \(X_i,B_i,W_i\) be the
corresponding blocks and restriction. Let \(P_i\) be a full-row-rank
matrix with kernel \(W_i\), and put
\[
               T_i\coloneqq P_i X_i,\qquad D_i\coloneqq P_i B_i .
\]
Both have full row rank. Any row annihilating \(X_i,W_i\)
annihilates all the inputs by the clock recurrence and its first
condition. This proves the assertion for \(T_i\); the primitive
condition then proves it for \(D_i\).

Use the [anchored row count](ANCHORED-CHRONOLOGICAL-RANK.md)
with \(N=20,\ k=3,\epsilon=0,\ g=2\), **including** the virtual
row. In its notation write \(\mathcal P_a\) for supported rows,
to distinguish them from \(P_i\) here. Equality holds throughout:
\[
  N-k=17=5+2(1+2+2+1).
\]
Hence \(\dim W=2\); all five positive levels occur, with unit
\(\kappa\)-increments at entry. Level two starts at
\(\kappa_a=4\) and ends at \(\kappa_c=8\).
For \(S=L_c\cap\mathcal P_a\), equality gives
\(\dim S-d_a=2\). Thus
\(\dim(S\cap E)=d_a\le\kappa_a\), and
\(d_a=\kappa_a\), \(L_a\subset C\).
Since \(f_a=2\), these rows have rank two on \(W\).
Thus already \(\dim W_{a-1}=2\), giving \(a=\kappa_a+3=7\).
The physical restrictions of \(L_a=L_a\cap C\) are the rows
of \(D_6\): their source in \(\mathcal P_a\cap R\) annihilates
\(W\), and its virtual entry cancels the constant term without
affecting its primitive image since the virtual first row is zero.
Consequently
\[
             \operatorname{rank}D_i W_i=2\qquad(i\ge6)
\]
by extending annihilating rows by zeros. In particular \(P_i\)
is injective on \(\ker D_i\).

Since \(\kappa_a=a-3\) from this cut on, the level-two and
level-three intervals \([a,c)\) have physical indices
\[
                  I=\{7,8,9,10\},\qquad J=\{12,13,14,15\}.
\]
On each interval, say \(I\), equality gives \(d_c-\dim S=2\).
By the [repeated-clock argument](ANCHORED-CHRONOLOGICAL-RANK.md#how-much-can-repeated-clocks-cost),
the two-dimensional space \(U|_I\) splits by clock. Its component
on each clock lies in both the kernel and image of right
multiplication by \(B[I,I]\) on rows supported on that clock.
Thus there must be two pairs of equal clocks, distinct from each
other by the multiplicity bound. On each pair the map has rank
one, and its entire image is the kernel line, supported on that
same pair. Lower triangularity therefore gives exactly one nonzero
entry from the earlier to the later position of each pair, and no
other entries in this block.

In particular \(\ker D_{10}\) and \(\ker D_{15}\) are precisely
the two coordinate planes spanned by the later positions of the
pairs in \(I,J\) respectively: these vectors are killed by the
leading primitive, and both kernels have dimension two. Thus the
kernels are clock-invariant. At prefix 15 write \(P,T,D\) without
subscripts and put
\[
                   H\coloneqq\ker T\cap\ker D,\qquad h\coloneqq\dim H.
\]
Since \(W\) has rank two through row six, \(H\) is zero unless
\(J\) has a zero-clock pair, when \(H\) is exactly the later axis
of that pair. In the latter case all other clocks outside \(J\)
are nonzero.

## Three consecutive powers

Over \(\mathbb F(n)\) put \(K_i(n)\coloneqq\ker(T_i-nD_i)\)
for \(i\ge6\). This has dimension two and \(P_i\) is injective
there: \(D_i\) has full row rank and is injective on \(W_i\),
so the same ranks hold in the pencil by its leading coefficients.
Write \(K=K_{15}\). We claim there exists a rational solution
\[
  r_j\in K(n+j)\ (0\le j\le2),\qquad
  P r_{j+1}=T r_j\ (0\le j\le1),\qquad r_0\notin H .
\]
Indeed, restrict **only the first state** to a fixed linear
complement of \(H\); subtracting its \(H\)-component affects no
equation. The 26 constant shift rows are independent, since \(P\)
has full row rank and the last two states are unrestricted. Extend
them to any square system of \(45-h\) rows using \(19-h\)
primitive rows. Its determinant has degree at most \(19-h\).
At \(n=0\) it loses \(2-h\) degrees through divisibility by
\(n^{2-h}\): take the first state in \(\ker T\) intersected
with the complement, and the other states zero. At infinity
it loses another \(2-h\) degrees: after dividing each primitive
row by \(n\), the limiting system has kernel containing
\[
       (u,X_{15}u,X_{15}^2u),\qquad
       u\in\ker D\ \text{in the chosen complement}.
\]
Both losses follow by putting the indicated constant independent
kernel vectors in the first columns of a constant change of basis.
Thus after removal of the zero factor the degree is at most
\(15+h\le16\).

For each \(n=2,\ldots,18\) take the three successive input columns
starting at \(p_{n-1}\), truncate to 15 rows and remove the first
state's \(H\)-component. This is a **nonzero** solution. If
\(h=0\) and all three truncations vanish, both clock advances and
all three primitive identities are exact on the full inputs since
their errors vanish through the first six rows. The latter two
inputs are then positive clock powers of the first and have the
same leading nonzero coordinate at a nonzero clock. Their primitive
identities force two distinct values on the corresponding diagonal
of \(B\). If \(h=1\), vanishing of the latter two truncations alone
is impossible by the same argument: all clocks after row 15 are
nonzero. Thus there are 17 distinct nonzero roots, and every such
determinant vanishes identically. Since the constant rows are
independent, the full system has a nonzero rational solution.
Injectivity of \(P\) on successive kernels ensures it cannot start
with zero.

Also \(r_1\notin H\). Otherwise \(h=1\), since \(P r_1=T r_0\ne0\).
Restrict through row 11, where \(\ker D_{11}\cap\ker T_{11}=0\):
any vector in that intersection restricts through row 10 to the
analogous intersection, zero since the pair clocks there are
nonzero; the eleventh clock is also nonzero and \(W_{11}\) has
rank two on earlier rows. Hence \(T r_0=P r_1\) and the pencil
force \(r_0\) to vanish through row 11. Now its primitive equation
is exact on \(J\), since the error vanishes through row six.
On the proper pair \(X_{15}-n B_{15}\) is invertible on the
two-coordinate block; on the zero pair its kernel is just the later
axis. This puts \(r_0\) in \(H\), a contradiction.

## The two intervals would have to share a clock

The intersection \(T K(n)\cap P K(n+1)\) has dimension one or
two. In either case we obtain a rational matrix \(R(n)\) of full
column rank with columns in \(K(n)\), and an invertible square
rational matrix \(G(n)\), satisfying
\[
                    P R(n+1)G(n)=T R(n).
\]
In dimension two take a basis of \(K(n)\).
In dimension one take \(R(n)=r_1(n)\). Indeed,
\(P r_2(n)\) and \(P r_1(n+1)\) are nonzero elements of the
same shifted intersection, so \(T r_1(n)=P r_2(n)\)
is a nonzero multiple of \(P r_1(n+1)\).

Normalize \(R\) by right multiplication to make it regular at
infinity with full-rank value \(V\) there, changing \(G\)
accordingly. One may turn a nonzero row minor of largest growth
at infinity into the identity, using Cramer's rule for the rest.
Then \(DV=0\) and \(PV\) has full column rank, so the displayed
identity makes \(G\) regular at infinity as well. With
\(G_\infty=G(\infty)\), we get
\[
                           V G_\infty=X_{15}V.
\]
Indeed the two sides agree after applying \(P\) and both lie
columnwise in its injectivity space \(\ker D\).

The first ten rows \(Y\) of \(R\) cannot vanish identically.
Otherwise the errors in the pencil and transfer vanish, since
both vanish through row six. At the first nonzero row, the
pencil would require the clock and primitive diagonal both to be
zero, contradicting the transfer with invertible \(G\).
Take the leading coefficient \(Q\ne0\) of \(Y\) at infinity:
\(Y=n^d Q+O(n^{d-1})\) as a formal Laurent series.
The shift \(n\mapsto n+1\) has the same leading coefficient.
Restricting both equations to the prefix gives
\(D_{10}Q=0\) and, as above,
\[
                           Q G_\infty=X_{10}Q.
\]
Thus every nonzero row of \(Q\) is a left eigenvector with clock
in \(I\). But the rows of \(V\) span the entire row space of
the small square matrix and are zero or left eigenvectors with
clocks in \(J\). Therefore a clock occurs in both intervals,
and hence at least four times, a contradiction.


## The sharper balanced count

Replace the third threshold 21 by **20** in the
[balanced two-sided count](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends),
retaining the [cumulative second threshold six](DIRK-EARLY-GAINS.md#count).
The additional dimension occurs at \(j=19\) on each side whose
cutoff reaches grade 20. At orders 38 and 39 the local statement
applies, but neither balanced cutoff reaches 20. At order 40 one
does; at order 41 and above both do. Thus the gain over the old
count is
\[
                  \min\{2,\max\{0,p-39\}\}.
\]
For example, the word-only floors at orders \(38,39,40,41,42\)
are **80, 83, 86, 90, 93**, and the floor at order 256
is **1,322**. The [arithmetic check](dirk-third-gain.py)
only checks the stage-count substitution, not the rank proof.
