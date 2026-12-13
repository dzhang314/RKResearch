# Quadratic test equations force thirteen ERK stages at order nine

An explicit Runge–Kutta tableau of order at least nine on
time-dependent ODEs polynomial of degree at most two in the state
needs at least thirteen stages over the reals. The lower bound holds over
any ordered field for the corresponding cleared tree equations.
In fact, **over any field with $9!$ invertible, a tableau with
at most twelve stages that satisfies these quadratic equations
already has full order nine**. The ordering is used only when
applying the [existing full-order lower bound](../lean/RKCert/ReviewedNative/OrderNineExplicitThirteen.lean).
The reduction below is a written argument, not a new Lean theorem.

Quadratic means that every vertex has at most two nonleaf
children. These are exactly the conditions isolated by the
[quadratic test systems](ERK8-QUADRATIC-TEST-BOUND.md#which-odes-realize-the-quadratic-conditions).
The tall equation makes $9!$ a unit.

For the matching real upper, the [Moenius companion dataset](https://doi.org/10.5281/zenodo.23874041)
gives a 13-stage algebraic construction of order at least nine.
Moenius's [asymptotic paper](https://doi.org/10.5281/zenodo.24887326)
(p. 21, with the dataset in ref. [11])
reports a Lean kernel check of its existence. We have not replayed
that external certificate here. Our independently checked
[rational upper bound uses 14 stages](erk9-fourteen-native-upper/README.md).
The lower bound below does not depend on either construction.

## The rank count and the missing equations

Use the [paired profiles](ERK8-QUADRATIC-TEST-BOUND.md) with grade
equal to the number of vertices minus one. Let $V_j$ be the span
of word columns and $D_j$ their zero-polynomial profiles, through
grade $j$. Similarly, let $E_j,F_j$ use all quadratic trees
through grade $j$. Thus $V_j\subseteq E_j$ and $D_j\subseteq F_j$.
Take $S_n$ to be the [strict reverse flag](DIRK-LINEAR-WORD-BOUND.md#strict-triangularity-gives-the-erk-bound).
It annihilates $E_j$ when $j+n+2\le9$, since its tests add
only roots with one child or extra leaves. It grows by at least one
at each step; the forward word defects also grow strictly from
grade one through the grades used below.

**At twelve stages the grade-four spaces coincide.** The
[odd-order endpoint argument](DIRK-LINEAR-WORD-BOUND.md#strict-triangularity-gives-the-erk-bound)
applies to $E_4$, not just $V_4$. If the zeroth reverse seed is
nonzero, $S_3$ has dimension at least four and annihilates $E_4$.
If it is zero, let $t$ be the last nonzero-weight stage. Then
$c_t=1$, and $S_3$ annihilates the coordinate vector $\mathbf e_t$
as well. If this vector were in $E_4$, its paired polynomial
would have zero constant term and its first five moments would
all equal $b_t$. Indeed the zero first row gives the constant
term, and the clock probes are paid through order nine on every
quadratic profile. The [shifted Cauchy argument](DIRK-LINEAR-WORD-BOUND.md#the-same-word-conditions-suffice-at-order-11)
rules this out. Either way $\dim E_4\le s-4$.
By anchored separation, $\dim E_4\ge5+\dim F_4$, and
$\dim F_4\ge\dim D_4\ge3$. For $s\le12$ all these inequalities
are equalities: $s=12$, $E_4=V_4$, $F_4=D_4$, and
$\dim D_4=3$.

**Only three conditions need a new argument.** Define
$$
 \mathbf c\coloneqq A\mathbf1,\qquad
 \mathbf U\coloneqq A\mathbf c,\qquad
 \mathbf g\coloneqq\mathbf U-\tfrac12 C\mathbf c .
 \tag{1}
$$
As at order eight, $(\mathbf U^{\odot2},x^4/4)$ has a paired
word representation, and $\mathbf g^{\odot2}\in D_4$.
Any cubic tree through size nine whose cubic vertex has two
children of size two is reduced by replacing $\mathbf U^{\odot2}$. A cubic vertex below the root can only
have unary or clock extensions above it in this size range.
The sole quartic profile is $\mathbf U^{\odot4}$, which is paid
by joining two copies of the word representation of $\mathbf U^{\odot2}$.
The only cubic shape without two size-two branches has child
sizes $2,3,3$. Its three profiles are the products of $\mathbf U$ with any two
columns from $A^2\mathbf c$ and $AC\mathbf c$.

## A nonzero residual would force an impossible invariant space

Suppose one of those three conditions fails. Write its two
grade-three factors as $\alpha C^2\mathbf c+\mathbf v$
and $\beta C^2\mathbf c+\mathbf w$, where
$\mathbf v,\mathbf w\in D_3$ and the clock coefficients
match their scalar polynomials. The residual is
$$
 \psi\coloneqq\mathbf b^{\mathsf T}\!
          (\mathbf g\odot\mathbf v\odot\mathbf w).
 \tag{2}
$$
Indeed the term with no defect gives the exact scalar moment.
Terms with one or two defects vanish by quadratic tests.
Joining two word profiles gives at most two nonleaf children
at the root; extra clock powers only add leaves. Only the
three-defect term can fail.

The functional
$\mathbf b^{\mathsf T}\!\operatorname{diag}(\mathbf w)$
annihilates $V_5$ by quadratic testing through order $3+5+1=9$
but reads $\psi$ on $\mathbf g\odot\mathbf v$. Thus the latter
lies in $E_5$ but not in $V_5$. Anchored separation of
degree four at grade five gives $\dim V_5\ge5+\dim D_5\ge9$.
Since $S_2$ annihilates $E_5$ and has dimension at least
$2+\dim S_0$, we must have $S_0=0$, $\dim V_5=9$,
and
$$
 E_5=V_5\oplus K(\mathbf g\odot\mathbf v).
$$

Next $\mathbf b^{\mathsf T}\!\operatorname{diag}(\mathbf g)$
annihilates $V_6$ by the budget $2+6+1=9$, and annihilates
$E_5$ by the displayed decomposition and the paid identity
$\mathbf b^{\mathsf T}\!(\mathbf g^{\odot2}\odot\mathbf v)=0$.
But it reads $\psi$ on $\mathbf v\odot\mathbf w\in E_6$.
The first reverse seed after the zeroth is nonzero, by strict
growth from $S_0=0$, and annihilates $E_6$. Thus
$\dim E_6\le11$, and the kernel of this functional in
$E_6$ is exactly the ten-dimensional $E_5$. In particular
$V_6\subseteq E_5$.

It follows that $S_2$ annihilates $V_6$, and therefore that
$S_3$ annihilates $V_5$: taking adjoints applies only $A$
or $I-C$ to its vectors and lands in $V_6$. Since
$\dim V_5=9$ and $\dim S_3\ge3$, $V_5$ is exactly the
annihilator of $S_3$. From the endpoint argument above,
$V_5=V_4\oplus K\mathbf e_t$. The last active stage $t$
must be the last physical stage: deleting any trailing
zero-weight stages preserves the quadratic tests, contradicting
the already proved twelve-stage floor. Now $A\mathbf e_t=0$,
$C\mathbf e_t=\mathbf e_t$, and $A,C$ send $V_4$ into $V_5$.
So $V_5$ is invariant under both matrices.

**Finish by the reverse flag.** Since $V_5$ is invariant under
$A$ and $I-C$, its annihilator is invariant under their
transposes. It already contains $S_3$, including the first
reverse seed. Consequently it also contains $S_4$, by the
same reverse recurrence. But $S_4$ has dimension at least
four, whereas the annihilator of $V_5$ has dimension three.
This contradiction proves that every residual in (2) is zero.

An alternative ending makes the rank obstruction concrete.
Choose independent coordinate evaluations on $V_5$ greedily
in chronological order. Every discarded evaluation is a
combination of earlier retained ones, so the induced matrix
on these nine coordinates is still strictly lower triangular.
The induced $C$ is the diagonal of its row sums, since
$\mathbf1\in V_5$. Restricting the output row thus gives a
nine-stage explicit tableau with the same $A,C$ word weights.
This contradicts the [word-only $p+1$ floor](../lower-bounds/erk-weighted-five-stage-barrier.md#linear-test-problems-suffice).
