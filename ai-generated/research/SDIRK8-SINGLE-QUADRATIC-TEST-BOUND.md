# One quadratic equation per test forces eleven SDIRK stages at order eight

The real strict SDIRK minimum of eleven stages at order eight
already holds for feed-forward test systems with **at most one
quadratic equation**. The other equations may be affine in the
state or depend only on time. In fact, at most ten stages
satisfying the corresponding tree conditions already give full
order eight over any nonzero commutative unital ring whose
stage diagonal entries are units, even if they differ.

For the stage minimum, apply the
[ordinary strict SDIRK8 exclusion](sdirk-eight-width-ten-no-positive-diagonal-valuation-at-786433/README.md),
which is a written and exact-arithmetic characteristic-zero result.
The [Lean-checked eleven-stage real tableau](../lean/evidence/reviewed-native-sdirk118-witness-20261125/README.md)
gives the upper bound. Its restricted order is exactly eight:
even [linear word order nine needs thirteen stages](DIRK-LINEAR-WORD-BOUND.md#invertible-diagonals-give-the-sharp-order-nine-sdirk-bound).
The reduction below is written, not a new Lean theorem.

## The shared moment decoder

Suppose a finite free coordinate space is assembled from ordered
column blocks, each with a corresponding block of readouts.
If each readout is invertible on its own block and vanishes on
all later blocks, the matrix of reads is block lower triangular
with invertible diagonal. Forward substitution gives a left
inverse to the column packet. If the packet is square, it is a
basis over the original commutative ring. The kernel of the
first block of readouts is then exactly the span of the later
columns. This is the linear algebra also used at
[order seven](SDIRK7-QUADRATIC-TEST-BOUND.md#eight-columns-recover-one-cubic-condition).

## Two split bases for the word span

An allowed tree has at most one vertex with two nonleaf
children, and no vertex with more. The
[triangular test realization](ERK8-QUADRATIC-TEST-BOUND.md#which-odes-realize-the-quadratic-conditions)
has at most one quadratic component for each such tree.
Let $E_j$ span its allowed columns through grade $j$ (tree size
minus one), and let $V_j$ span the word columns through that
grade. The tall condition makes $8!$ a unit. Define
$$
 \mathbf c\coloneqq A\mathbf1,\qquad C\coloneqq\operatorname{diag}(\mathbf c),
 \qquad M\coloneqq CA-AC-A^2,\qquad
 W_d\coloneqq [\,\mathbf1,C\mathbf1,\ldots,C^d\mathbf1\,].
 \tag{1}
$$
The diagonal entries of $M$ are $-a_{ii}^2$, so $M$ is invertible.
Its scalar model is $xJ-Jx-J^2=0$, where $J$ integrates from zero.
Applying $A$ or $C$ adds no nonlinear vertex, so every term of
$M$ preserves the allowed tree class and costs two grades.

Use the following packets of ten columns:
$$
 \begin{array}{c|l|l}
 j &\text{word blocks}&\text{extra columns}\\ \hline
 4 &W_3,\ M W_2,\ M^2 W_0 &M^{-1}W_1\\
 5 &W_2,\ M W_3,\ M^2 W_1 &M^{-1}W_0
 \end{array}
 \tag{2}
$$
For the first packet, read the extra coefficients with
$\mathbf b^{\mathsf T}\!C^iM$, $i=0,1$; for the second, use
$\mathbf b^{\mathsf T}\!M$. These rows annihilate $E_j$ at the
budget $j+2+i+1\le8$. They read the extra columns through a
square Hilbert matrix, so subtract the recovered extra block.

The same decoder now reads successive word blocks. At each step, read the leading
clock block with its square Hilbert moment matrix, subtract it,
and apply $M^{-1}$. The remaining blocks have zero scalar model,
so they contribute nothing to those reads. The successive grade
cutoffs are $(4,2,0)$ or $(5,3,1)$ and the corresponding probe
degrees are $(3,2,0)$ or $(2,3,1)$. Each sum is at most seven,
so all moments and Hilbert inverses are paid by order eight.
Equivalently the readouts for the block $M^tW_d$ are
$\mathbf b^{\mathsf T}\!C^iM^{-t}$ for $0\le i\le d$;
reads of later blocks have positive powers of $M$ and zero
scalar model. This gives left inverses over the original ring.

Thus at least ten stages are needed, by reducing a left inverse
to a residue field. At ten stages each square packet is a basis
over the ring, by its determinant. The common kernel of its
opening rows is its word block. Because $V_j\subseteq E_j$ and
the opening rows annihilate $E_j$, we have $E_4=V_4$ and $E_5=V_5$.

## Recover the six missing equations

Put
$$
 \mathbf U\coloneqq A\mathbf c,\qquad \mathbf g\coloneqq
 \mathbf U-\tfrac12 C\mathbf c .
 \tag{3}
$$
The scalar profile of $\mathbf g$ is zero. On a word column,
multiplying by either term in $\mathbf g$ gives at most one
quadratic vertex; an outer unary or clock operation does not
add another. Therefore for $L=I,C,A$, the functional
$\mathbf v\mapsto\mathbf b^{\mathsf T}\!L(\mathbf g\odot\mathbf v)$
annihilates $V_4$ within the order-eight budget.
Since $\mathbf U^{\odot2}\in E_4=V_4$, this recovers the cubic
tree $\mathbf U^{\odot3}$ and its two extensions by $C$ and $A$.
For either size-three child column $\mathbf w\in\{A^2\mathbf c,AC\mathbf c\}$,
the same functional with $L=I$ annihilates $V_5$ at order eight.
Apply it to $\mathbf U\odot\mathbf w\in E_5=V_5$. This recovers
the other two cubic trees, with child sizes $2,2,3$.

The one remaining tree has two quadratic vertices and column
$\mathbf U\odot A(\mathbf U^{\odot2})$. On the word span $V_4$
we have the following identity of linear functionals:
$$
 \mathbf b^{\mathsf T}\!(\mathbf U\odot A\mathbf v)
   =\tfrac16\mathbf b^{\mathsf T}\!(I-C^3)\mathbf v.
 \tag{4}
$$
For a word column with scalar profile $f$, the left test extends
the word by $A$ and joins it to $\mathbf U$, creating only one
quadratic vertex. The right side uses the word condition and
the same word with three extra leaves. All are paid through
order eight, and their scalar identity is
$\int (x^2/2)Jf=\frac16\int(1-x^3)f$, where $\int$ denotes
the formal moment from zero to one. It holds on each monomial
and uses only the paid integer units.
Apply (4) to $\mathbf U^{\odot2}\in E_4=V_4$. The right-hand
moments are $1/20$ and $1/32$, from the retained quadratic
tree and its three extra leaves. Their difference divided by
six gives $1/320$, the missing doubly quadratic weight.

These are all the missing equations. A cubic vertex needs at
least seven vertices and gives only the five shapes listed above
through size eight. Two quadratic vertices need at least eight:
the root has a size-two child and a size-five quadratic child.
A quartic vertex needs at least nine. This completes the full
order-eight reduction at width ten.

For strict SDIRK with unit common diagonal, the lower bound of
eleven also holds over characteristic-zero rings: rationalize
and take a maximal residue field there. This does not supply an
eleven-stage tableau over every such ring.
