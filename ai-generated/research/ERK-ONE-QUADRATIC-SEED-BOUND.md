# One quadratic tree suffices for the weighted ERK stage bound

Linear word conditions and extensions of a single quadratic tree
force $\lceil 3r/2\rceil$ stages for $r\ge11$. The preliminary
argument also gives a fourteen-stage lower bound at order ten.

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

## The full weighted bound from words and one fork

**Theorem.** Let $m\ge0$, $r\ge11$, and $(m+r)!\ne0$ in a field $K$.
For a strictly lower triangular $A$, use the following abscissae and
two starting pairs, with the indicated grades:
$$
 \mathbf c\coloneqq A\mathbf1,\qquad C\coloneqq\operatorname{diag}(\mathbf c).
 \tag{4}
$$
$$
 (\mathbf1,1)\quad[0],\qquad
 ((A\mathbf c)^{\odot2},X^4/4)\quad[4].
$$
Apply any sequence of $(A,J)$ and $(C,X\cdot)$, where $J$ is formal
integration from zero; each application costs one grade. If a row $\beta$
satisfies $\beta v=\ell_m(P)$ for every resulting pair $(v,P)$ of grade
at most $r-1$, where $\ell_m(X^i)=i!/(m+i+1)!$, its last nonzero
physical index (counting from one) is at least $\lceil3r/2\rceil$.

Thus **17 stages are necessary at order 11** even with only 1,024 word
trees and 127 extensions of one fork, counting the fork itself. The
fork has two size-two children. No other nonlinear generator is needed.
For $m=0$ the lower bound transfers to every nonzero commutative unital
ring with the indicated factorial-cleared equations: the tall word makes
$r!$ a unit, and a maximal residue field preserves the equations and
cannot increase the last nonzero position. This says nothing about
attaining 17 stages over arbitrary rings.

### Proof by the existing weighted detector

Use the proof of the [odd bound](../lower-bounds/paid-beta/06-ODD-EXPLICIT-STAGE-BOUND.md)
with the [weighted shifts](../lower-bounds/paid-beta/07-WEIGHTED-DETECTOR-STAGE-BOUND.md)
and the [budget-five endpoint](../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md).
Here are the precise substitutions. In particular, the earlier dense
decoder for **all** trees is not a hypothesis.

**One local rank input.** Write $E_j$ for the vector projection of the span of the indicated
pairs through grade $j$, and $F_j$ for vectors paired with zero in that span.
On **any literal prefix** on which $(0,P)$ through grade $d\ge5$ implies
$P=0$, one has
$$
 \dim E_d=(d+1)+\dim F_d\ \ge\ 2d+1.                    \tag{5}
$$
Indeed the powers of $C$ give all scalar polynomials; the
separated grade-five argument above
gives $\dim F_5\ge5$. Its only nonword input is
$$
 (A\mathbf c-\mathbf c^{\odot2}/2)^{\odot2}
     =(A\mathbf c)^{\odot2}-C^2A\mathbf c+C^4\mathbf1/4\in F_4.
$$
Here one uses the [written local proof](../lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md#why-a-separated-explicit-stage-algebra-has-dim-f_5ge5):
its independent case needs only an order-five prefix output for the
word floor of six; the dependent case ends by testing $ACw$ for
$w=A(A\mathbf c-\mathbf c^{\odot2}/2)$, not by assuming any further defect product.
Chronological restriction preserves the seed since it restricts $A\mathbf c$
and commutes with pointwise squaring. The local argument needs no
output row on the separated prefix. Thereafter growth is strict:
a plateau would make $F_j$ invariant under $A,C$ and, modulo it,
$\mathbf c=2C^\dagger A\mathbf c$, where the partial inverse of $C$ is a polynomial
in $C$. Nilpotence puts $\mathbf c$ in $F_j$, violating separation.

**Exact budget.** Set $r=2d+1$, $d\ge5$, truncate after the last read,
and suppose $s\le3d+1$. All the following identities are on the
restricted spaces:
$$
 AE_j+(I-C)E_j\subseteq E_{j+1},\qquad (A(I-C)-(I-C)A-A^2)E_j\subseteq F_{j+2},
 \qquad
 \beta A^a(I-C)^hA^b v=\frac{(m+a+h)!}{(m+a)!}\,\beta A^{a+b+h}v
 \quad (v\in E_j,\ j+a+h+b\le2d).
$$
The commutator represents zero by $XJ-JX=J^2$; the scalar identity follows from
$\ell_m J=\ell_{m+1}$ and $\ell_m((1-X)P)=(m+1)\ell_{m+1}(P)$.
In particular, a word of length $k$ on the fork costs exactly $4+k$,
so only $k\le2d-4$ is used.

Apply the preliminary one-fork count above.
It forces $s=3d+1$, $\dim E_d=2d+1$.
Put $h_1=(m+1)\beta A-\beta(I-C)$, $h_2=(m+2)\beta(I-C)A-\beta(I-C)^2$,
$\epsilon=[h_1\ne0]$. The flag $R_0=K h_1$,
$R_{n+1}=R_n+R_n A+R_n(I-C)+K h_2$ annihilates $E_j$ for
$j+n+2\le2d+1$ and has dimension at least $n+\epsilon$ in this range.
At clock $c_s=1$, $e_s$ is killed by all these rows and is outside
$E_d$ by the endpoint Gram, so this clock is possible only if
$\epsilon=0$; conversely $h_1=0$ forces $c_s=1$.
Set $H_j=E_j+K e_s$ in that case, otherwise $H_j=E_j$. The extra
coordinate contributes nothing to any positive word in $A$ and $I-C$.
Consequently $\dim H_d=2d+2-\epsilon$ and
$\dim H_{d+j}\le\dim H_d+j$ for $0\le j\le d-1$.

**Why a late positive read exists.** If every positive tap
$\beta A^i$, $1\le i\le d$, killed every vector of $E_d$ zero on
the first $2d$ coordinates, all these taps would factor through the
literal prefix of length $2d$. Restriction preserves every pair and
gives every restricted-prefix profile. On a zero numerical pair there,
the first row gives $P=XQ$; the factored taps give
$\ell_{m+i}(XQ)=0$, $1\le i\le d$, since $d+i\le2d$.
After rescaling by units, the remaining multipliers
$(1-X)^{i-1}$ form a basis through degree $d-1$. The
[Beta determinant](../lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md#the-two-polynomial-calculations-behind-the-count)
with $(a,b,h)=(1,m+1,d)$ costs exactly $(m+2d+1)!$ and forces
$Q=0$. Now (5) gives $2d+1$ dimensions in $2d$ positions. This
replaces the full-tree dense-width step, also when $d=5$.

**What the detector uses.** The [penultimate-tap lemma](clock-localized-tail/PENULTIMATE-PAID-TAP.md)
and its [extension to budget five](../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md#the-penultimate-tap-already-vanishes-at-budget-five)
give $\beta A^{d-1}v=0$ for $v\in H_d$ zero through coordinate $2d$:
the suffix has $d+1$ positions and the word budget is $d$.
The proof uses just the word and commutator identities above,
including the next-grade comparison with budget $d-1$.
The [clock-delay argument](clock-localized-tail/MAXIMAL-ODD-CLOCK-DELAY.md#short-closure-would-recover-every-needed-early-output)
therefore gives delay at least $d-1$: earlier closure would kill all
positive taps by the same descending Vandermonde, contradicting the
preceding paragraph. Use **only (1) and (3)** of the
[reverse chart argument](clock-localized-tail/REVERSE-CLOCK-CHARTS.md).
These follow by the clock-orbit rank induction; the product consequences
(2) and (4) are not used.

The [tail filling and Newton proof](../lower-bounds/paid-beta/06-ODD-EXPLICIT-STAGE-BOUND.md#actual-clock-detection-fills-the-physical-tail)
now applies verbatim with the weighted constants. Its late vector is
guaranteed by the preceding paragraph. Its Newton vectors are in
$H_{d+j}$ by the annihilator descriptions, hence have word budget
$d-j$. In the two single-detector cases the read is $\zeta=\beta A^t$
for $t=0,1$, respectively, and $L=d-t$. Thus its word budget is
$L-j$, the forced shifts are $-1/(m+d-j)$, and the final commutator
reads use $j\le L-2$. For a stopped chain or after reweighting the
surviving row is supported in $2d+1$ positions and still exact at least
on the **words** through size $a=2d-t$, with shift $m+t+1$ for the
stopped chain or $m+t$ for the reweighting. This needs no rooted
reweighting theorem: a detector added to a row annihilates the
restricted $H_{a-1}$, and applying $A$ to the input increases the
shift and costs one grade. The [pre-surplus count (1)](../lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md#the-reverse-rows-and-the-five-stage-impossibility-needed-below)
uses only words and gives $\lceil3a/2\rceil-2\ge3d-3>2d+1$.
At $d=5$ these two floors are $13$ and $12$, both greater than $11$.
The invariant-hyperplane case uses only one-clock words; its longest
test on the $j$th Newton vector has length $L-j+1=d-j$.
The two-distinct-endpoints contradiction is unchanged. This excludes
odd equality.

For even $r\ge12$, $\beta A$ satisfies exactly the restricted tests
through size $r-1$ at shift $m+1$. Its last read is strictly earlier;
the odd bound gives $1+\lceil3(r-1)/2\rceil=3r/2$ positions for
$\beta$. In particular $r=12$ uses the just-established $r=11$
case with no additional factorial. This is a written reduction of the
hypotheses, not a Lean certificate for the restricted statement.

## Why the native mixed-product step needs a different proof

The restricted class is the A/C closure of the leaf and the **fixed**
size-five fork with branch sizes \((2,2)\), not all trees with one
binary nonleaf fork. The [native dependent grade-five proof](../lean/RKCert/ReviewedNative/ERKGradeFiveDependent.lean)
uses the mixed product \(\mathbf g\odot A\mathbf g\) in the grade-five defect
space, where
\begin{equation}
  \mathbf g\coloneqq A\mathbf c-\mathbf c^{\odot2}/2 .
\end{equation} The restricted
equations alone do not even imply that the output kills this product.

For an exact example take the [tree-adjacency tableau](ERK-SCALAR-FIXED-CLOCK-POLE-TEST.md#realizing-the-blind-directions-with-one-fixed-integer-stage-matrix):
one stage per rooted shape through size six, with \(A_{tu}\) the
multiplicity of \(u\) among the immediate children of \(t\). In
[`tree_data(6)` order](canonical-rk-realization/minimal_check.py), the
output row is the following vector divided by 1440:

```text
475, 897, -560, 600, 355, 1230, -275, 190, -139, 102, 60, -1464,
-1494, 108, -66, -54, 30, 27, -34, -13, 8, 30, -10, 6, 4, -2, 8,
1424, -21, 18, 8, -4, -6, 10, -6, -4, 2
```

All 32 word tests and the three fixed-fork tests through size six
are exact. The sole changed elementary weight is the root with a
size-two branch and a tall size-three branch, increased from \(1/72\)
to \(73/72\). It occurs with coefficient one in \(\mathbf g\odot A\mathbf g\), so
\(\mathbf b^{\mathsf T}(\mathbf g\odot A\mathbf g)=1\), while
\(\mathbf b^{\mathsf T}\mathbf g^{\odot2}=0\). This is a nonimplication at
37 stages, not a claim about minimum width. The written argument
above replaces the mixed-product step rather than assuming it.
