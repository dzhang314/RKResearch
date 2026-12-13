# Quadratic tests already force nine strict SDIRK stages at order seven

Over the reals, strict SDIRK needs nine stages for order seven
on time-dependent ODEs polynomial of degree at most two in the
state. The lower bound follows from a stronger reduction: at
most eight stages, the quadratic tree conditions imply all the
order-seven conditions for any lower triangular tableau whose
diagonal entries are units, even when those entries differ.

Apply the [ordinary characteristic-zero exclusion](strict-sdirk7-eight-complete/README.md)
for the strict common-diagonal lower bound. The
[Lean-checked real nine-stage construction](../lean/RKCert/ReviewedNative/SDIRKNineExactSeven.lean)
also fails the eighth bush condition, so it has exact order
seven on the quadratic tests. The new reduction below is
written, not yet formalized.

## Eight columns recover one cubic condition

Work over a nonzero commutative unital ring. A quadratic tree
has at most two nonleaf children at each vertex, as in the
[triangular ODE realization](ERK8-QUADRATIC-TEST-BOUND.md#which-odes-realize-the-quadratic-conditions).
The tall condition makes $7!$ a unit. Define
$$
 \mathbf c\coloneqq A\mathbf1,\qquad
 C\coloneqq\operatorname{diag}(\mathbf c),\qquad
 M\coloneqq CA-AC-A^2.
 \tag{1}
$$
Let $V_4$ and $E_4$ be the spans through grade four of the
word columns and the quadratic tree columns, respectively.
The diagonal of $M$ is $-a_{ii}^2$, so $M$ is invertible.
Its scalar polynomial operator vanishes by $xJ-Jx-J^2=0$,
where $J$ integrates from zero. Each term of $M$ adds only
leaves or unary extensions, so $\mathbf b^{\mathsf T}\!M$
annihilates $E_4$ by the exact budget $4+2+1=7$.

The following eight columns have a linear left inverse:
$$
 \mathbf1,\ C\mathbf1,\ C^2\mathbf1,\ M\mathbf1,\ MC\mathbf1,\
 MC^2\mathbf1,\ M^2\mathbf1,\ M^{-1}\mathbf1.
 \tag{2}
$$
First read and remove the last column by $\mathbf b^{\mathsf T}\!M$.
The three moments with $\mathbf b^{\mathsf T}\!C^i$, $0\le i\le2$,
then read the first three coefficients using the invertible
Hilbert matrix $(1/(i+j+1))_{0\le i,j\le2}$. All remaining
$M$ columns have zero scalar model, and the last moment costs
at most order seven. Subtract those three clock columns and
apply $M^{-1}$. The same moment tests read the next three
coefficients. Subtract their contribution, apply $M^{-1}$ again,
and use $\mathbf b^{\mathsf T}$ for the last unread coefficient.

The left inverse forces at least eight stages, as is seen over
any residue field. At eight stages the square packet is a basis
over the original ring, by the determinant. Its first seven
columns lie in $V_4$ and span the kernel of $\mathbf b^{\mathsf T}\!M$.
Since this kernel contains $E_4$, we have $V_4=E_4$.

Define
$$
 \mathbf U\coloneqq A\mathbf c,\qquad
 \mathbf g\coloneqq\mathbf U-\tfrac12 C\mathbf c.
 \tag{3}
$$
The functional $\mathbf b^{\mathsf T}\!\operatorname{diag}(\mathbf g)$
annihilates $V_4$: multiplying a word column by $\mathbf U$ or
$C\mathbf c$ gives a quadratic tree through grade six, with their
scalar profiles in ratio $1:2$. Apply this functional to
$\mathbf U^{\odot2}\in E_4=V_4$ to get
$$
 \mathbf b^{\mathsf T}\!\mathbf U^{\odot3}
 =\tfrac12\mathbf b^{\mathsf T}\!C^2\mathbf U^{\odot2}
 =\tfrac1{56}.
 \tag{4}
$$
The last equality is the paid tree with two two-vertex branches
and two extra leaves (factorial 28). The left side is the sole
cubic condition through order seven, with three two-vertex
branches. No higher state degree fits. Thus the tableau has
full order seven over the original coefficient ring.

For characteristic-zero rings with unit common diagonal, the
ordinary lower bound now gives nine: tensor with the rationals
and take a maximal residue field there, which has characteristic
zero. This does not give a nine-stage upper bound over those rings.
The same reduction also transfers the separate [prime-field lower](strict-sdirk7-eight-stage-face/README.md)
to the quadratic equations over $\mathbb F_{19}$ or rings mapping to it
with unit common diagonal.

The [same split-basis decoder](SDIRK8-SINGLE-QUADRATIC-TEST-BOUND.md#the-shared-moment-decoder) also gives the order-eight result with at most one quadratic equation per test system.

## One exclusion already follows from linear tests

In the separate eight-stage word-only question, both near-edge
taps $a_{32}$ and $a_{76}$ cannot vanish unless the ring has
characteristic $2843$. This uses the [four causal pairings](strict-sdirk7-eight-stage-face/README.md#3-four-causal-cancellations)
and their [resultant](strict-sdirk7-eight-stage-face/README.md#5-separate-characteristic-zero-consequences),
which cost at most six operator letters once these two taps
vanish. No individual weight is divided out.

In fact, for common diagonal $\gamma$, subtract $\gamma I$
before normalizing. The two zero taps make
$\mathbf b^{\mathsf T}\!(A-\gamma I)^6\mathbf1=0$ by disjoint
support: the front square clears the first three rows, advancing
it twice clears the first five, and the rear square clears the
last three columns. The paid tall moments then give
$$
 1-42\gamma+630\gamma^2-4200\gamma^3
   +12600\gamma^4-15120\gamma^5+5040\gamma^6=0,
$$
so $\gamma$ is a unit. Normalize by $\gamma^{-1}$ and apply
the resultant: its factors other than $2843$ are units from
$7!$. Thus $2843\cdot1=0$. In characteristic $2843$ the scalar
equations alone leave a candidate, not an actual tableau.
This excludes one case. A separate [all-active real construction](sdirk7-linear-order-witness/README.md)
now settles the word-only minimum at eight stages.
