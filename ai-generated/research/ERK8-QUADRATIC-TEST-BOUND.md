# Quadratic test equations already force eleven ERK stages at order eight

Over the reals, an explicit Runge–Kutta tableau of order at least
eight on time-dependent ODEs polynomial of degree at most two
in the state needs eleven stages. More precisely, imposing only
the order-eight tree equations in which every vertex has at
most two **nonleaf** children gives the same minimum, over every
nonzero commutative unital ring with $8!$ invertible.

The [existing full-order result](../lean/RKCert/ReviewedNative/ERK8UniversalStageFloor.lean)
supplies the upper bound. For the lower bound, it suffices to
show that the quadratic tests would force *full* order eight
if the tableau had at most ten stages. This is a written
reduction; the existing Lean theorem still assumes full order.

## Why the remaining conditions follow

The tall condition makes $8!$ a unit. If necessary, pass to
a maximal residue field and keep the original stage count.
As in the [linear word proof](DIRK-LINEAR-WORD-BOUND.md), pair
a stage vector with its scalar polynomial. A tree of size $r$
has scalar profile $x^{r-1}$ divided by its forest factorial
(the product of the factorials of the branches at its root).
Multiplication by the diagonal clock matrix $C$ corresponds
to multiplication by $x$; applying $A$ corresponds to
formal integration from zero. A rooted sum multiplies the
two profiles, componentwise on their stage vectors.

Let $E$ be the span of the tree columns through size five.
Let $F\subseteq E$ consist of the vector components of their
profiles paired with the zero polynomial, and let $D\subseteq F$
be the same space using only $A,C$ words. These are exactly
the spans of same-size normalized differences: each normalized
profile has scalar $x^{r-1}$, and one may subtract the bush
of the same size. All trees through size five qualify for
quadratic tests.

**The quadratic and linear defects coincide at this stage count.**
The zero first row and the four shifted Cauchy moments give
five independent clock directions modulo $F$, with
$j=d=4$ in the [anchored separation](DIRK-LINEAR-WORD-BOUND.md#proof).
Thus $\dim E\ge5+\dim F$. The first two reverse steps of the
[strict rank argument](DIRK-LINEAR-WORD-BOUND.md#strict-triangularity-gives-the-erk-bound)
give at least two independent rows annihilating $E$.
All payments for those rows use extensions by $A,C$, which
preserve the bound of two nonleaf children, and the exact
budget is $4+2+2=8$. Hence $\dim E\le s-2$.
The same strict forward argument gives $\dim D\ge3$.
If $s\le10$, this forces $\dim F=\dim D=3$ and $F=D$.

**Replace one nonlinear factor by a linear combination of words.**
Put
$$
 \mathbf c\coloneqq A\mathbf1,\qquad
 \mathbf U\coloneqq A\mathbf c,\qquad
 \mathbf g\coloneqq\mathbf U-\tfrac12 C\mathbf c .
 \tag{1}
$$
Here $\mathbf g$ has zero scalar profile. The rooted sum of
two copies of its profile has at most two nonleaf children at
the root and puts $\mathbf g^{\odot2}$ in $F$,
hence in $D$. Since
$\mathbf U^{\odot2}=\mathbf g^{\odot2}+C^2\mathbf g+\tfrac14 C^3\mathbf c$,
the pair $(\mathbf U^{\odot2},x^4/4)$ is a linear combination
of word profiles of grade at most four.

The only remaining conditions through order eight are the five
cubic ones. Their stage profiles are
$$
 \mathbf U^{\odot3},\qquad C\mathbf U^{\odot3},\qquad
 A\mathbf U^{\odot3},\qquad
 \mathbf U^{\odot2}\odot A^2\mathbf c,\qquad
 \mathbf U^{\odot2}\odot AC\mathbf c .
$$
Replace $\mathbf U^{\odot2}$ in each by its word expression.
Each resulting term joins only two word trees at the root,
possibly followed by one clock or primitive operation. These
trees all qualify for quadratic testing and stay within order
eight. The replacement preserves the paired scalar polynomials,
so it proves the required output moments. There is no quartic
tree through order eight. This gives full order eight in the
field, contradicting the full-order lower bound at $s\le10$.

## Which ODEs realize the quadratic conditions?

For each nonleaf vertex $v$ of a tree, introduce a scalar
component with zero initial value. If $a_v$ is its number of
leaf children, use
$$
 y_v'=t^{a_v}\prod_{w\text{ a nonleaf child of }v}y_w .
$$
The system is triangular in its components. Both the exact solution
and the RK step can be computed from the smallest subtrees first.
At the root their coefficients are respectively the inverse tree
factorial and the elementary weight. The one-vertex equation is
realized by $y'=1$. If every vertex has at most two nonleaf
children, the state degree is at most two. This is why the indicated
quadratic ODE tests pay every tree equation used above.

At order nine, the [same rank and replacement argument](ERK9-QUADRATIC-TEST-BOUND.md)
is supplemented by chronological compression of an invariant word
space. That recovers the thirteen-stage lower bound over ordered
fields from quadratic tests alone.
