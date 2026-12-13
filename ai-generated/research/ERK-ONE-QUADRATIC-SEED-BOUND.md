# One quadratic tree suffices for the paid grade-five ERK bound

The [paid grade-five bound](../lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md)
needs far fewer than all rooted order conditions. Use the leaf and the
five-vertex tree whose root has two children, each with one leaf. Close
these two trees under extension and rooted sum with $[\bullet]$.
These operations apply $A$ and $C$ to their Butcher weight vectors.
The leaf generates all the linear word conditions. The other tree,
with weight vector $(A\mathbf c)^{\odot2}$, is the only additional
generator needed.

**Theorem.** Let $m\ge0$, $r\ge10$, and let $K$ be a field in which
$(m+r)!\ne0$. Pair each admitted tree of size $j+1$ with its exact
polynomial stage profile $|t|x^{|t|-1}/t!$. Suppose that a strictly lower triangular
$n$-stage tableau and an output row $L$ satisfy the admitted conditions
through size $r$ with respect to the functional
$$
 \ell_m(x^i)\coloneqq\frac{i!}{(m+i+1)!}.
 \tag{1}
$$
Then $n\ge\lceil3r/2\rceil-1$. In particular, in the ordinary case
$m=0$ the same bound holds over every nonzero commutative unital ring
under the cleared conditions in the stated family. At order ten this
gives fourteen stages, not the real full-order bound of fifteen.

**Proof.** As in the paid proof, let $E_j$ be the span of the admitted
stage vectors through grade $j$ (size minus one), and let $F_j$ be the
subspace of numerical vectors that can be paired with the zero
polynomial. Use here only the admitted profiles in both spaces. Put
$q=\lfloor r/2\rfloor$. The first stage gives evaluation at zero.
To prove uniqueness of the polynomial component through grade $q$,
apply the $q$ linear functionals $LC^i$, $0\le i<q$, to a purported
pair $(0,f)$ with $f=xg$. The resulting matrix is the paid Beta moment
matrix with entries $\ell_m(x^{i+k+1})$. Its determinant is nonzero
by the [same Beta calculation](../lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md#the-two-polynomial-calculations-behind-the-count),
with largest factorial $(m+2q)!$. Multiplication by $C^i$ stays in the
family, so these conditions are all available. Thus
$\dim E_q=q+1+\dim F_q$.

The only extra ingredient needed to obtain $\dim F_5\ge5$ is the
square of the quadratic defect
$$
 \mathbf d\coloneqq A\mathbf c-\tfrac12\mathbf c^{\odot2}.
 \tag{2}
$$
Indeed
$$
 \mathbf d^{\odot2}
   =(A\mathbf c)^{\odot2}-C^2 A\mathbf c+\tfrac14 C^4\mathbf1
   \in F_4 .
 \tag{3}
$$
The first term is the extra generator and the other two are words.
To apply the [grade-five surplus proof](../lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md),
the other facts used there are the monomial primitive defects and
$A F_j+C F_j\subseteq F_{j+1}$. All hold in the restricted spaces.
Chronological coordinate restriction preserves the word generators
by the matrix intertwining and the retained clocks. It also preserves
the square generator because restriction commutes with squaring
$A\mathbf c$ entrywise. The same two operations then preserve every
admitted profile through one grade above the chosen space.
The local five-stage exclusion used in the independent-defect case
needs only trees of size at most five; the square generator is the
only nonword tree in that range. The dependent-defect case uses
(3), word primitive defects, and the two linear operations on
$A\mathbf d$, without any other products of defects.
Consequently the original grade-five surplus proof applies, and
strict defect growth gives $\dim F_q\ge q$.

Finally the [reverse rank argument](../lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md#the-reverse-rows-and-the-five-stage-impossibility-needed-below)
uses only extensions and multiplication by clock polynomials in its
integration by parts. The same reverse subspaces therefore annihilate
the restricted $E_q$ on the same budget. For $r=2q$, this gives
$\dim E_q\ge2q+1$ and at least $q-2$ reverse directions, totaling
$3q-1$. For $r=2q+1$ there are at least $q-1$ reverse directions
and one further direction. If the initial reverse row is nonzero,
it provides that dimension. Otherwise the last nonzero output
coordinate has clock one and supplies a coordinate direction outside
$E_q$. To see the exclusion, the original proof compares the
consecutive $LC^i$ evaluations for $0\le i\le q$, requiring only
the same clock attachments. The resulting Beta matrix with parameter
$m+1$ is paid by $(m+2q+1)!$. This gives $3q+1$, as required.

For the ring corollary the tall condition makes $r!$ a unit. Map to
a maximal residue field; all the cleared equations and strict zero
entries survive, with the same physical stage count. For a tableau
with the admitted ordinary conditions through $p=m+r$, taking
$L=\mathbf b^{\mathsf T}\! A^m$ also gives the weighted result on its
contributing prefix: the $m$ extra unary extensions remain in the
same family, and strict triangularity preserves every profile on
that prefix.

This is a written reduction of the hypotheses. The existing native
grade-five certificate uses separation of the full tree space.
