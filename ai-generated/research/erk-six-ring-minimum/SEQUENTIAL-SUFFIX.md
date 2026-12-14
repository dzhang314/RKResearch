# Order raising from a seven-stage explicit order-six prefix

**Theorem.** Fix the strict rows of any seven-stage explicit tableau
admitting an output of order six. An extension to order \(p\) needs
at least three new stages for \(p=7\), four for \(p=8\), and
\(p-3\) for \(p\ge9\). The new output can change every old weight.
These are fixed-prefix lower bounds, not attainability statements.

Both the hypothesis and conclusion can use just the order conditions
for time-dependent linear equations (word order). The bounds hold
over every nonzero commutative unital ring. The central step is to
find a combination of word profiles that is zero on the prefix, but
whose descendants have nonzero prescribed output on the extension.
This forces a chain among the appended stages.

## The same obstruction polynomial for every prefix

Work first over a field with \(p!\ne0\). Let \(H\) be the seven-stage
prefix and \(\mathbf b^{\mathsf T}\) an output row of word order at least six for it.
Define
\begin{equation}
 \mathbf c\coloneqq H\mathbf1,\qquad C\coloneqq\operatorname{diag}(\mathbf c).
\end{equation}
A through-grade-\(j\) pair \((\mathbf v,P)\) is a linear combination of
the prefix profiles and their polynomial models for word trees of
size at most \(j+1\). Start with \((\mathbf1,1)\). Extension gives
\((H\mathbf v,JP)\), where \((JP)(X)=\int_0^X P(t)\,dt\); rooted sum
with \([\bullet]\) gives \((C\mathbf v,XP)\). Both operations
increase grade by one. The output identity is
\(\mathbf b^{\mathsf T}\mathbf v=\int_0^1P(X)\,dX\) through grade five.
All integrals here mean formal polynomial integration.

**Locate the terminal coordinate in the grade-three space.**
The goal is to represent \(\mathbf e_7\) by word profiles of grade at
most three. Denote by \(E_j\) the space of first components of
through-grade-\(j\) pairs, and by \(F_3\) the subspace paired with zero. A pair \((0,P)\) through grade three has
\(P(0)=0\), since the first row is zero, and
\(\int_0^1 X^jP(X)\,dX=0\) for \(j=0,1,2\), by clock marking.
On \(X,X^2,X^3\) the moment matrix has determinant \(1/43200\).
Thus the model is well defined on \(E_3\), and maps it onto the
four-dimensional cubic polynomial space by the pure clock powers.
Consequently \(\dim E_3=4+\dim F_3\).

We use a triangular observation for both columns and rows. For a
diagonal \(T\), the diagonal reciprocal \(T^\dagger\) (zero at its
zeros) is a polynomial in \(T\), by interpolation on its distinct
entries. A subspace invariant under \(T\) is therefore invariant under
\(T^\dagger\). Strict triangularity makes both \(T^\dagger H\) and
\(HT^\dagger\) nilpotent.

\begin{equation}
 \mathbf g\coloneqq H\mathbf c-\mathbf c^{\odot2}/2.
\end{equation}
The first nonzero clock exists because
\(\mathbf b^{\mathsf T}\mathbf c=1/2\), and there \(g_i=-c_i^2/2\ne0\). The columns
\(\mathbf g,C\mathbf g,H\mathbf g\) belong to \(F_3\). If their span were the line
\(\operatorname{span}\{\mathbf g\}\), then that line would be invariant under
\(C,H\). Multiplying \(2H\mathbf c-C\mathbf c=2\mathbf g\) by \(C^\dagger\) gives
\(\mathbf c\equiv2C^\dagger H\mathbf c\pmod{\operatorname{span}\{\mathbf g\}}\), since
\(C^\dagger C\mathbf c=\mathbf c\). Iteration gives \(\mathbf c\in\operatorname{span}\{\mathbf g\}\), impossible since
\(\mathbf b^{\mathsf T}\mathbf g=0\) and \(\mathbf b^{\mathsf T}\mathbf c=1/2\). Hence \(\dim F_3\ge2\) and
\(\dim E_3\ge6\).

For rows, set
\begin{equation}
 \mathbf h^{\mathsf T}\coloneqq\mathbf b^{\mathsf T}\!H-\mathbf b^{\mathsf T}\!(I-C),
 \qquad
 \mathbf k^{\mathsf T}\coloneqq 2\mathbf b^{\mathsf T}\!(I-C)H-\mathbf b^{\mathsf T}\!(I-C)^2,
 \qquad
 W\coloneqq\operatorname{span}\{\mathbf h^{\mathsf T},\mathbf h^{\mathsf T}\!H,
   \mathbf h^{\mathsf T}\!(I-C),\mathbf k^{\mathsf T}\}.
\end{equation}
The identity \(\int_0^1 JP=\int_0^1(1-X)P\) shows that \(\mathbf h^{\mathsf T}\)
annihilates \(E_4\), hence \(\mathbf h^{\mathsf T},\mathbf h^{\mathsf T}\!H,\mathbf h^{\mathsf T}(I-C)\) annihilate \(E_3\). The
identity \(2\int_0^1(1-X)JP=\int_0^1(1-X)^2P\) shows the same
for \(\mathbf k^{\mathsf T}\). These identities use at most grade five. Therefore
\(\dim W\le1\).

If \(\mathbf h^{\mathsf T}\ne0\), then \(W=\langle \mathbf h^{\mathsf T}\rangle\) is invariant under
right multiplication by \(H,(I-C)\), since it contains \(\mathbf h^{\mathsf T}\!H,\mathbf h^{\mathsf T}(I-C)\).
If \(\mathbf h^{\mathsf T}=\mathbf k^{\mathsf T}=0\), then \(W=0\) has the same invariance. In either
case \(\mathbf k^{\mathsf T}(I-C)^\dagger\in W\), and \((I-C)^2(I-C)^\dagger=(I-C)\) gives
\[
                  \mathbf b^{\mathsf T}\!(I-C)\equiv 2(\mathbf b^{\mathsf T}\!(I-C))H(I-C)^\dagger\pmod W .
\]
Right multiplication by \(H(I-C)^\dagger\) preserves \(W\), so iteration
gives \(\mathbf b^{\mathsf T}\!(I-C)\in W\), contradicting \(\mathbf b^{\mathsf T}\!(I-C)\mathbf1=1/2\). Hence
\(\mathbf h^{\mathsf T}=0\) and \(\mathbf k^{\mathsf T}\ne0\). In particular \(E_3=\ker \mathbf k^{\mathsf T}\) has dimension
six. The same reasoning rules out any width at most six: then the
annihilator of \(E_3\) would be zero. Thus \(b_7\ne0\), since a
zero final weight would allow deletion of the last row by strictness.

**Find a combination that disappears on the prefix.**
The last entry of \(\mathbf b^{\mathsf T}\!H=\mathbf b^{\mathsf T}\!(I-C)\) gives
\(c_7=1\), hence \(k_7=0\) and \(\mathbf e_7\in E_3\). Its model \(U\)
has \(U(0)=0\) and \(\int_0^1 X^jU(X)\,dX=b_7\) for \(j=0,1,2\).
The same invertible moment matrix gives
\[
                   U(X)=12b_7X(5X^2-5X+1).
\]
Clock marking this pair and subtracting the original gives the pair
\((0,(X-1)U)\) through grade four. Multiply by \(9/(12b_7)\)
to get the model polynomial used below.

Use this normalized combination of word profiles on the extended
tableau. Its first seven coordinates are zero because restricting to
a prefix commutes with applying the matrix and multiplying by the
clock. Its formal polynomial, independent of the tableau, is
\begin{equation}
 P(X)\coloneqq 45[X(1-X)]^2-9X(1-X).
\end{equation}

## The prescribed suffix response

Let $\mathcal I f\coloneqq\int_0^Xf$, let
$\mathcal C f\coloneqq Xf$, and let
$\ell(f)\coloneqq\int_0^1f$. These are polynomial coefficient
operations with the paid divisors. Write $A$ for the extended matrix
and $D$ for its submatrix on the appended stages. Both $A$ and its
diagonal clock matrix preserve vectors zero on the prefix; on that subspace their suffix
actions are $D$ and $C_s$. Write $\mathbf b_s,\mathbf r_s$
for the suffix data. Every word $w$ of length at most
$L\coloneqq p-5$ must therefore satisfy
$$
 \mathbf b_s\cdot w(D,C_s)\mathbf r_s
             =\ell\bigl(w(\mathcal I,\mathcal C)P\bigr).             \tag{1}
$$
In particular, using the polynomial beta integral,
$$
 S_k\coloneqq \ell(\mathcal I^k P)
 =-\frac{9k(k-1)(k+1)}{(k+5)!}\qquad(0\le k\le L).                \tag{2}
$$
Indeed $\ell(\mathcal I^k f)=\int_0^1(1-X)^kf(X)/k!$ and the
two needed moments are $(k+1)/(k+3)!$ and
$2(k+1)(k+2)/(k+5)!$. In particular $S_0=S_1=0$, and
each $S_k$ for $k\ge2$ is a unit. Thus for $p\ge7$ a suffix
must have at least $L+1=p-4$ stages. When it has exactly that
many, (2) is the unique full suffix chain at $k=L$. The first
entry of $\mathbf r_s$, every adjacent suffix edge, and the
last suffix weight are then units.

## Economical cyclic coordinates and the two-clock barrier

Suppose the suffix has the economical width $L+1$.
Use indices $0,\ldots,L$ for suffix coordinates. The Krylov
matrix $K=(\mathbf r_s,D\mathbf r_s,\ldots,D^L\mathbf r_s)$
is lower triangular with invertible diagonal entries. Let $J$ be the strict
shift $J\mathbf e_j=\mathbf e_{j+1}$ when $j<L$, and zero
on the last basis vector. Then $D K=K J$;
$T\coloneqq K^{-1}C_s K$ is lower triangular with diagonal
the physical clocks $\xi_j$, and $\mathbf b_s\cdot K$ is
the row $S=(S_0,\ldots,S_L)$.
In particular, adjacent equal clocks force
$$
       \xi_{j+1}=\xi_j\quad\Longrightarrow\quad T_{j+1,j}=0,       \tag{3}
$$
by the adjacent entry of $C_sK=KT$. This is required even
without any assumption of distinct clocks.

The exact functional identity
$\ell(\mathcal I^a\mathcal C f)
 =\ell(\mathcal I^a f)-(a+1)\ell(\mathcal I^{a+1}f)$
and the words of (1) with one clock letter give
$$
 S J^a T
 =S J^a-(a+1)S J^{a+1}
       +S_L(\xi_{L-a}-1)\varepsilon_{L-a},                       \tag{4}
$$
where $\varepsilon_j$ is the $j$-th coordinate row.
All entries to the left of $L-a$ are paid in (1); the entry
at $L-a$ follows by triangularity. With prescribed clocks,
the one-clock identities determine each column below its
diagonal by reverse triangular solving with pivot $S_L$.
In particular, put
$\alpha\coloneqq S_{L-1}/S_L$ and
$\beta\coloneqq S_{L-2}/S_L-\alpha^2$. They give, in the
available columns,
$$
 \begin{split}
 T_{j+1,j}&=\alpha(1-\xi_j)-(L-j),\\
 T_{j+2,j}&=\beta(1-\xi_j)+\alpha.                                \tag{5}
 \end{split}
$$
For a word $J^a T J^b T J^c$ with $a+b+c+2\le L$,
apply (4) to the first $T$. The first two resulting terms
are the reference by the same functional identity and the
one-clock conditions. The last gives the exact additional test
$$
               (\xi_{L-a}-1)\,T_{L-a-b,c}=0.                     \tag{6}
$$
Notice that the tested entry is at least two below the
diagonal. This is the coupling that a scalar clock recurrence
alone does not account for.

For the common response, when $L\ge4$,
$$
 \alpha=\frac{(L-2)(L+5)}{L+1},\qquad
 \beta=-\alpha\left(1+\frac{12}{L(L+1)}\right).
$$
The economical suffix is impossible for every $p\ge9$.
Here $\alpha$ is a unit; if $\beta=0$, (6) at $a=0,1$
forces $\xi_L=\xi_{L-1}=1$, contradicting (3) and
$T_{L,L-1}=-1$. If $\beta\ne0$, the distance-two
entry in (5) has a single zero as a function of its clock.
If $\xi_L\ne1$, (6) with $a=0$ forces all of
$\xi_0,\ldots,\xi_{L-2}$ to equal that zero. If
$\xi_L=1$ but $\xi_{L-1}\ne1$, $a=1$ similarly
forces $\xi_0,\ldots,\xi_{L-3}$ equal. Three consecutive
equal clocks are impossible: their two adjacent coefficients
in (5) differ by one, yet (3) requires both zero. The only
shorter case is $L=4$ in the second branch. Here
$\alpha=18/5,\ \beta=-144/25$; the equal clocks
$\xi_0=\xi_1=3/8$ give $T_{1,0}=-7/4$, also a
contradiction. If the final two clocks both equal one, the
same contradiction $T_{L,L-1}=-1$ applies.

Thus the fixed-prefix width floors at orders $7,8,9$ are
respectively $10,11,13$, and for all $p\ge9$ this gives
$s\ge p+4$ in this architecture. These are not lower bounds
for methods that change the seven original strict rows.

For a nonzero commutative unital ring, the tall word of order \(p\) makes
\(p!\) a unit. Reduce both tableaux modulo any maximal ideal. The
field argument proves the same stage bounds, and \(D^{p-5}\ne0\)
lifts because its residue is nonzero. This proof does not use
nonlinear tree conditions and has not yet been formalized in Lean.

## A single parallel layer after the six-row head of the literal seed

For the [literal seven-stage seed](README.md), an even shorter prefix
is useful when the suffix is a single parallel layer. For a fixed prefix, write the suffix-by-suffix strict block as
$D$. If $D^k=0$, a context of $k$ successive unary root
grafts reads only a row functional on the child column restricted
to the prefix: the suffix columns of $A^k$ vanish. Thus any
two extensions with this property and order through $p_0$
have identical readouts for every such unary context if the
prefix child columns through order $p_0-k$ span the prefix.
Agreement on that spanning set is exactly the set of already
paid unary equations.

In fact the first six rows of the seed suffice to block a single
parallel layer ($D=0$). Their five clock labels are
$0,1/3,1/2,2/3,1$, with unit pairwise differences.
The bush columns $1,\mathbf c,\ldots,\mathbf c^4$ span the
clock-constant columns on those rows. The defect
$-18(A\mathbf c-\mathbf c^2/2)$ is the coordinate vector
$\mathbf e_2$ there, distinguishing the repeated $1/3$
clock. The six columns thus span by child order five.
The seventh row of the known order-six tableau is itself a
parallel extension of those six. Consequently any number of
new rows in one parallel layer that respect order six leave
the seed's entire unary readout fixed, including the first
unpaid tall-seven defect $-10/3$. Neither new clocks nor
changes to the earlier weights avoid this obstruction.

## Productive replacement: sequential successor controls

For the literal seed and a general, not necessarily economical suffix, write
$$
                 A=\begin{pmatrix}A_0&0\\ B&D\end{pmatrix}.
$$
The following concrete realization of the common relation is useful for
constructing extensions.

In an arbitrary proposed extension set
$$
 \begin{split}
 \mathbf c&\coloneqq A\mathbf1,\quad
 C\coloneqq\operatorname{diag}(\mathbf c),\quad
 \mathbf g\coloneqq\mathbf c\odot(\mathbf1-\mathbf c),\\
 \mathbf y&\coloneqq-18(A\mathbf c-\mathbf c^2/2),\qquad
 \mathbf x\coloneqq A\mathbf y,\\
 \mathbf r&\coloneqq(C-I)\mathbf x-(2/9)\mathbf y
                         -9\mathbf g+45\mathbf g^2 .
 \end{split}
$$
Here coordinate powers and products are componentwise. On the
prefix, $\mathbf y=\mathbf e_2$ and
$\mathbf x=(0,0,2/3,1/3,-9,9/8,81)$. Direct evaluation of the
five clock labels gives
$$
 (C-I)\mathbf x-(2/9)\mathbf e_2=9\mathbf g-45\mathbf g^2
                  \qquad\text{on the prefix}.
$$
For example the values at $1/3,2/3$ are $-2/9$ and at $1/2$
are $-9/16$; the exceptional physical row $2$ is corrected by
$-(2/9)\mathbf e_2$. Hence $\mathbf r$ is zero on all
seven prefix stages.

The formal polynomial of this literal relation is the same \(P\) as above.

The seven prefix columns
$$
    \mathbf1,\ \mathbf c,\ \mathbf c^2,\ \mathbf c^3,\
          \mathbf c^4,\ \mathbf y,\ \mathbf x
$$
are an integral basis: the first five interpolate the five
clock labels with unit gaps, $\mathbf y$ separates the
$1/3$ fibre, and $x_7-x_5=90$ separates the endpoint
fibre with a unit pivot. Fix any strict $D$. Prescribe
values of $A$ applied to these seven probes freely on
each suffix row. At row $i$, subtract the already known
contributions of the predecessor suffix rows through $D$;
the unit prefix basis solves that row of $B$ uniquely.
The probes themselves at earlier rows are already determined,
so there is no implicit step. In particular the clock,
$y_i$, and $x_i$ may be specified independently using
the controls on $\mathbf1,\mathbf c,\mathbf y$.

Equivalently, expand the prefix restriction of each child
column in the seven probes and subtract the same expansion
from the full column. Its remaining, prefix-zero residual
propagates under $A$ only through $D$. The child lift on a
suffix row is the controlled probe expansion plus $D$
on that residual; then the ordinary root product gives the
stage value. This is an exact triangular reparameterization
of extensions, with no new denominators. For a split
one-residual band at economical width, conversely a proposed
lower triangular $T$ paying the chosen word moments with
unit clock gaps can be converted
to physical $C_s,D,\mathbf r_s,\mathbf b_s$: solve
$$
(\xi_i-\xi_j)K_{ij}=\sum_{\ell=j+1}^i K_{i\ell}T_{\ell j}
\quad(j<i)
$$
with $K_{ii}=1$, then use $D=KJK^{-1}$,
$\mathbf r_s=K\mathbf e_0$, and the readout $SK^{-1}$.
An invertible physical diagonal rescaling is also permitted.
At $p\ge9$ the economical case just proved impossible
means a viable sequential attempt must allow at least one
additional suffix site; in a longer cyclic basis the paid
one-clock rows no longer exhaust each column.

The companion [band constructions](BAND-CONSTRUCTIONS.md)
give two feasible partial constructions at orders seven and
eight. The full higher-order rooted equations include
other prefix-kernel relations and nonlinear root products.
They are not settled by (1) or by the calibration map.

## Ten stages attain the order-seven bound for the literal prefix

The [signed-moment criterion](SIGNED-MOMENT-COMPLETION.md) explains
why the three appended rows below can be found from scalar moments.
For this prefix the remaining test is that a single scalar be a unit.

Append the following three rows to the [seven-stage seed](README.md).
These are all the entries strictly to the left of each new diagonal.

| Stage | Row of $A$ |
|:---|:---|
| 8 | \(739/15360,\ 9/64,\ 2211/5120,\ 2877/5120,\ -767/15360,\ -53/60,\ 1/1280\) |
| 9 | \(-41729/2880,\ 513/8,\ 17021/320,\ 2479/64,\ -22151/2880,\ -10339/90,\ 7/40,\ -56/3\) |
| 10 | \(1/1152,\ -1/24,\ 363/640,\ -623/1920,\ -1151/51840,\ -223/1080,\ 67/12960,\ 70/81,\ -1/108\) |

Replace all the output weights by
\[
 (53/840,\ 0,\ -27/280,\ -171/280,\ 83/2100,\ 454/735,\
   19/4200,\ 512/735,\ -2/245,\ 72/245).
\]
The new clocks are \(1/4,1/2,5/6\). The construction used the seven
prefix probes above to prescribe incoming rows. Set \(\mathbf y=0\)
on the three new stages and set the new entries of \(\mathbf x\)
to \(9/64,513/8,-1/24\). The weights pay quadrature through degree
six, four zero moments of \(\mathbf x\) against powers zero through
three of the clock, and a zero moment of \(\mathbf x^{\odot2}\).
The remaining moments determine the incoming rows up to one free parameter.

The shared [exact checker](check.py) verifies all 85 rooted conditions
through order seven with `python -B check.py --extend-seven`.
For the order-eight bushy tree it gives the cleared defect \(-1/2268\).
All coefficients and this defect lie in \(\mathbb Z[1/7!]\), and
the defect is a unit there. Thus the method has exact order seven
over **every nonzero commutative unital ring with \(7!\) invertible**.
Ten is the minimum within this fixed prefix; without \(7!\) invertible
the tall order-seven equation excludes any tableau.

The [Lean certificate](../../lean/RKCert/ReviewedNative/ERK7FixedPrefixTen.lean)
checks the physical prefix, all rooted conditions through order seven,
and the unit bush defect. The [typed import](AuditFixedPrefixTen.lean)
additionally checks the old exact order-six output on those same rows.
The certificate and typed audit [compiled on both target versions](LEAN-FIXED-PREFIX-REPLAY.json),
Lean 4.34.1 and 4.36.0, including exact arithmetic via the reused checker.
The universal lower bound for an arbitrary seven-stage prefix
remains a written proof.

### Only the first six literal rows need be fixed

The minimum is still ten if the seventh row is also free. Set
\begin{equation}
 \mathbf q\coloneqq \mathbf c-5\mathbf c^{\odot2}
      -3A\mathbf c^{\odot2}+6\mathbf c^{\odot3}.
\end{equation}
On the first six literal rows, direct evaluation gives zero.
With at most nine rows, strict triangularity then gives
\(A^3\mathbf q=0\). But the four word conditions for the three
extensions of each term give
\[
 2520\,\mathbf b^{\mathsf T}\!A^3\mathbf q
   =21-35-3+18=1 .
\]
This contradiction works directly in any nonzero commutative unital
ring. The upper witness above keeps all seven rows, so it also
attains ten with only six rows fixed. Lean proves the
[lower bound](../../lean/RKCert/ReviewedNative/ERK7FixedPrefixTenLower.lean)
using the same prefix and chronological support lemmas as other
stage bounds. The [combined minimum statement](AuditSixRowPrefixMinimum.lean)
[compiled on both target versions](LEAN-SIX-ROW-MINIMUM-REPLAY.json).
