# How many variables do linear Runge–Kutta tests need?

Two-dimensional time-dependent affine systems suffice to recover every
linear word condition through order eight. Scalar affine systems recover
them only through order four. The first gap in two dimensions is at
order nine. Thus the linear-test minima for strict SDIRK orders
[seven](sdirk7-linear-order-witness/README.md) and
[eight](sdirk8-linear-order-witness/README.md) already hold for
affine tests in two dimensions.

In general, recovering all the word conditions through order $p$ takes
at most $\max(1,\lfloor(p-2)/3\rfloor+1)$ affine variables. In
particular 85 affine variables suffice for the
[874-stage DIRK obstruction](DIRK-LINEAR-WORD-BOUND.md) at order 256.
Adjoining a constant state gives a sufficient homogeneous dimension
of 86. These are sufficient dimensions, not minimal dimensions for
the stage-count bounds themselves. The dimension reduction below is
a written proof, not part of the Lean certificate.

## Word conditions and polynomial identities

Write the test equation as $\mathbf y'=X(t)\mathbf y+\mathbf g(t)$,
and let $X_i,\mathbf g_i$ be the coefficients of $t^i$.
Starting at zero, the coefficient associated to
$(i_1,\ldots,i_m)$ in the formal step expansion multiplies
$X_{i_1}\cdots X_{i_{m-1}}\mathbf g_{i_m}$. Its order is
$\sum_k(i_k+1)$, and its numerical coefficient is
$$
 \mathbf b^{\mathsf T}\!C^{i_1}A C^{i_2}A\cdots A C^{i_m}\mathbf1.
 \tag{1}
$$
The exact solution gives the corresponding iterated integral.
One gets the same coefficient difference on the homogeneous
term $X_{i_1}\cdots X_{i_m}\mathbf y(0)$.

At order at least two, each distinct word tree has exactly one
representative with positive last index. In a representative ending
in zero, merge the last pair $(j,0)$ into $j+1$, since
$A\mathbf1=C\mathbf1$. There is no other ambiguity: after the
first growth of the leaf, extension leaves one child at the root,
whereas attachment of a leaf leaves at least two. Peeling these
operations from the root recovers the word thereafter.

Fix the terminal index $j\ge1$. The order-$r$ residual on
$\mathbf g_j$ is a noncommutative polynomial in the matrices $X_i$.
Assign the variable $X_i$ the weight $i+1$. This polynomial has
weight $r-j-1$, and its individual coefficients are exactly the
residuals on canonical words with that terminal index. Since the
$X_i$ and $\mathbf g_j$ can be chosen independently in polynomial
ODEs, a missed word condition yields a nonzero matrix polynomial
identity of weight at most $r-2$.

Conversely, take a nonzero weighted-homogeneous identity $P$ of
weight $w$ for $d\times d$ matrices. At order $w+2$, assign the
coefficients of $P$ as the residuals on canonical words ending in
index 1, and put all other residuals through that order equal to
zero. The only other representative of each chosen word replaces
its final 1 by $(0,0)$. For affine and homogeneous initial data,
respectively, the full residual at that order is thus
$$
 P(X)(\mathbf g_1+X_0\mathbf g_0),
 \qquad
 P(X)(X_1+X_0^2)\mathbf y(0).
 \tag{2}
$$
Both vanish in dimension $d$, even though the assigned word
residuals are not all zero.

These finite assignments can be realized by an explicit tableau
over an infinite field. Induct on tree size. Concatenate finitely
many explicit stage arrays so that their stage evaluation rows span
all profiles of the smaller trees, starting with the leaf.
The incoming row at a new stage can then prescribe arbitrarily the
values of $A\boldsymbol\Phi_u$ for those smaller trees. Each next
stage profile is the monomial in these inputs indexed by the
multiset of root children. Distinct trees give distinct monomials,
including the constant leaf profile. Their evaluations span the
whole coordinate space over an infinite field, so finitely many
new rows suffice. At the final size choose the output weights to
realize the desired elementary weights. No stage efficiency is
claimed for this construction.

It follows that the first missed order in affine dimension $d$
is **two more than the least weight of a nonzero matrix polynomial
identity**, when such an identity is given. This statement and the
claims below concern real Taylor order. In characteristic zero the
arguments equally describe the formal coefficient conditions.

## An explicit dimension sufficient for all words

In a target word let $N$ be its length and $M$ the largest number
of occurrences of any letter. Make a most frequent letter a
generic diagonal matrix. Put every other letter on the first
superdiagonal with independent entries on each edge. In entry
$(0,N-M)$, the monomial for the target word records the sequence of
edge letters and the number of diagonal letters at each visited
site. Only the target word produces it. This gives a separator in
dimension $N-M+1$.

If the weight is $w$ and $n_i$ counts the letter $X_i$, then
$$
 w\ge 3N-2n_0-n_1\ge3(N-M).
 \tag{3}
$$
All forcing polynomials through order $p$ have weight at most $p-2$.
This proves the claimed dimension bound by upper bidiagonal tests.

## Sharp cutoffs in dimensions one and two

For scalars, before weight three each multidegree has at most one
word. At weight three the nonzero identity $[X_0,X_1]$ gives the
first invisible residual, of order five.

In dimension two, the separator just given covers every
multidegree with $N-M\le1$. Through weight six the only exceptions
are two $X_0$ and two $X_1$, or one each of $X_0,X_1,X_2$.
Neither admits a nonzero identity, as the coefficient checks
below show. At weight seven the nonzero polynomial
$[[X_0,X_1]^2,X_0]$ is an identity: the $2\times2$ commutator has
trace zero, so its square is scalar by Cayley–Hamilton. This
gives the first gap, at order nine.

### The two exceptional multidegrees

For three distinct variables, assign $E_{11},E_{12},E_{22}$
to the letters in a requested ordering. Only that ordering has
a nonzero product. Thus the six words are independent.

For the six words with two copies each of $U,V$, first take
$U=E_{11}$ and $V=E_{12}+E_{21}$. Entry $(2,2)$ isolates
$VUUV$. Now take
$$
 U=\operatorname{diag}(a,b),
 \qquad V=\begin{pmatrix}u&v\\w&x\end{pmatrix}.
 \tag{4}
$$
In entry $(1,2)$ the monomials $a^2vx$ and $b^2vu$ isolate
$UUVV$ and $VVUU$, respectively. Once their coefficients and the
coefficient of $VUUV$ vanish, the monomials $a^2vu$, $b^2vx$,
and $abvu$ isolate $UVUV$, $VUVU$, and $UVVU$. Thus the six words
in this multidegree are independent as well.
