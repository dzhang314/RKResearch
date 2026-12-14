# How many variables do linear Runge–Kutta tests need?

Two-dimensional time-dependent affine systems suffice to recover every
linear word condition through order eight. Scalar affine systems recover
them only through order four. The first gap in two dimensions is at
order nine. The first scalar gap does not lower the stage minimum:
[scalar affine ERK order five still needs six stages](ERK5-SCALAR-AFFINE-STAGE-BOUND.md).
The linear-test minima for strict SDIRK orders
[seven](sdirk7-linear-order-witness/README.md) and
[eight](sdirk8-linear-order-witness/README.md) already hold for
affine tests in two dimensions.

For $d\ge3$, affine tests in $d$ variables suffice through order
$3d+4$. A stronger finite argument below gives 79 affine variables for the
[874-stage DIRK obstruction](DIRK-LINEAR-WORD-BOUND.md) at order 256.
Adjoining a constant state gives a sufficient homogeneous dimension
of 80. These are sufficient dimensions, not minimal dimensions for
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
its final 1 by $(0,0)$. The forcing contribution (zero initial state) and the initial-state
contribution (zero forcing) to the residual are respectively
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

### A stronger bound when $d\ge3$

Suppose a polynomial identity has multidegree of weight $w\le3d+2$.
We can treat one multidegree at a time by scaling the matrices
independently. By (3) and the preceding separator, the only
remaining case is $N-M=d$. Since $w\ge N+(N-n_0)\ge M+2d$,
we have $M\le d+2$.

Choose a most frequent letter and make it diagonal. Fix an ordered
sequence of the other $d$ letters. Encode the coefficients of all
words with this sequence in a polynomial of degree $M$ in
$Y_0,\ldots,Y_d$, where the exponent of $Y_i$ is the length of
the $i$th run of the diagonal letter. To test $Y_i=Y_j$ for $i<j$,
choose a path of $d$ directed edges in which only positions
$i$ and $j$ share a vertex. Its edge multiset determines the
traversal from the chosen start: the path must complete its one
cycle before leaving along the suffix. All edges are distinct,
so the edge-entry monomial determines the order of the other
letters, even when some letters are equal. Its coefficient is
exactly the polynomial restricted to $Y_i=Y_j$.

An identity must vanish on each such identification, so all
$Y_i-Y_j$ divide this polynomial. Their product has degree
$d(d+1)/2>d+2$ for $d\ge3$, whereas the polynomial has degree
at most $d+2$. It is zero. This excludes identities through
weight $3d+2$, which is enough to recover word conditions
through order $3d+4$.

### Several independent vertex identifications

The same proof can repeat vertices in disjoint parts of the path.
Let $r=N-M$ be the number of non-diagonal letters and suppose
$r+1>d$. Set $\rho=r+1-d$ and split the $r+1$ run positions
into $\rho$ consecutive blocks. Identify one pair within each
block, with all other vertices distinct. The resulting path
uses $d$ vertices. Its directed edges form a path with disjoint
cycles attached. The traversal must finish each cycle before
taking its exit, and no directed edge occurs twice. Thus the
edge-entry monomial still determines the order of the non-diagonal
letters, and its coefficient is the run polynomial after all
$\rho$ variable identifications.

If the Vandermonde degree within every block exceeds $M$, the
identifications can be removed one at a time. Hold the choices
in other blocks fixed and vary the identified pair in the
current block. The resulting polynomial vanishes at every pair
equality there, hence is divisible by the full Vandermonde in
that block. Its degree is at most $M$, so it vanishes already
without the identification. Repeat until all blocks are free.

At $p=256$, the relevant weight is at most 254. Take $d=79$.
The ordinary path handles $r\le78$, and (3) gives $r\le84$.
For $r=79,\ldots,84$ choose blocks as equal in size as possible.
Their smallest sizes are $80,40,27,20,16,14$. The corresponding
Vandermonde degrees $3160,780,351,190,120,91$ each exceed
the bound $M\le254-2r$, namely $96,94,92,90,88,86$. Thus all
word conditions at order 256 are detected by 79 affine variables.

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

## Homogeneous tests in dimensions one and two

The homogeneous-only cutoffs in dimensions one and two are also
five and nine, respectively. This needs a separate argument:
without independent forcing terms, different terminal-index groups
could cancel.

Write $P_j(X)$ for the prefix polynomial of the canonical words
ending in index $j\ge1$ at the given order. In the homogeneous
residual the two representatives contribute
$\sum_jP_j(X)(X_j+X_{j-1}X_0)$. The triangular substitution
$$
 Y_0\coloneqq X_0,\qquad Y_j\coloneqq X_j+X_{j-1}X_0
 \quad(j\ge1)
 \tag{5}
$$
is invertible recursively and preserves weights. Thus the possible
residuals, in the new variables, are precisely the polynomials
whose words end in a positive-index letter.

For scalars through weight four there is at most one such word
in each multidegree. The nonzero commutator $[Y_1,Y_2]$ at weight
five shows the first loss. In dimension two and weight at most
eight, the separator leaves only $N-M=2$. If $n_0=M$, make $Y_0$
diagonal and place the other letters off-diagonal. The two
off-diagonal steps return to the first vertex, and there is no
diagonal letter after the second step. The entry monomial therefore
records the two run lengths and both edge letters, distinguishing
the words.

If $n_0<M$, the weight bound forces the multidegrees $(2,3,0)$
or $(1,2,1)$ on $Y_0,Y_1,Y_2$: in this case
$$
 w-6=2(M-n_0)+(M-n_1)+\sum_{i\ge3}(i-2)n_i\le2 .
 \tag{6}
$$
In the first case every admitted word ends in $Y_1$. Factoring
it and evaluating at invertible $Y_1$ would give a nonzero identity
of weight six, already excluded above. The identity would then
hold for all $Y_1$ by polynomiality. In the second case take
$Y_1$ diagonal. Fix either order of the two singleton letters.
The choices $(E_{12},E_{22})$, $(E_{11},E_{12})$, and
$(E_{12},E_{21})$ for those letters, read in entries $(1,2)$,
$(1,2)$, and $(1,1)$ respectively, give zero sums of coefficients
for each fixed one of the three diagonal run lengths. The three
terms with a run of length two vanish first. The three remaining
coefficients have pairwise sums zero, so all vanish. Thus no
homogeneous-only loss occurs through order eight. The affine
counterexample already constructed at order nine also vanishes
on homogeneous tests and proves the matching first loss.
