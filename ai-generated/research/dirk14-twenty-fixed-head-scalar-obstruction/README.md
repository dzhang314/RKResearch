# Fixed-head obstruction and peeled scalar target for real DIRK14 width twenty

The published exact width-21 construction has a guarded moving
third high clock. This packet proves that its **fixed head**
$r=7/5,z=-3/10,w=-1/12$ cannot be completed at width twenty
by its own nine-contact cubic prescription, on either of its
two paid second-high branches. In particular moving only the
third high clock, the overall scale, and the width-21 auxiliary
linear multiplier cannot delete a filler from that fixed head.
This is not an obstruction with moving $r,z,w$, nor a general
order-fourteen lower bound.

Run with SymPy and python-flint:

    python3 -B check.py

The optional research-directory argument selects different paths
for the original DIRK13 and exact
[paid high reverse prefix](../dirk14-paid-high-reverse-eleven/README.md).
The arithmetic computes a Sylvester determinant norm which is
$830$ modulo $1009$ in the **whole four-quadratic algebra**, not
a selected modular evaluation of a single putative real root.

## Parameter and rank inventory on the regular chart

- $r,z,w$ are distinct actual normalized head clock controls.
  The clock $u$ and each guarded choice of the three quadratic
  quantities $k,v,h_w$ are functions of these controls. These
  are independent ingress coordinates before the scalar equations.
- The actual early $h$ hull and the three high interpolation ratios
  determine the first high affine clock $t_1$, slope $\mu$ in
  $U_0=1+\mu Y$, and $h_1$ on the certified branch. The second
  high clock $t_2$ comes from its unsquared quadratic and fixes $h_2$.
  The third clock $t_3$ is free on its guarded analytic branch;
  its amplitude is the selected quadratic radical, not a sixth
  independent scalar parameter. A repeating $g$-pair weight split
  does not supply an extra degree in this pooled chart.
- For the chronological quotient, the row with $i$ independent
  appended pivot columns has $4-i$ surplus equations. There are
  $3+2+1$ exact reads before the final full-rank independent solve.
  The physical restore does not introduce a free real parameter.
- The scale $s$ is independent before scalar matching. Width twenty
  has fourteen scalar labels and hence no affine family of output
  weights after the labels are chosen. Width twenty-one has the
  extra linear multiplier $1+\nu Y$ and one nodal numerator shift.
  The latter is fixed by the degree-eight Jacobi equation. The
  multiplier leaves no extra width-twenty scalar control after
  its zero-mass filler factor is removed.

The old-bank proper copy clocks are assigned after scalar hull
root selection, not freely prescribed at this stage. The exact
published prefix fixes $r,z,w$; testing all of their moving
branches requires certifying the moving high eliminants, not
inferring them from the three fixed quadratic computations.

## Peel the last paid contact

For $n$ prescribed proper reflected labels $X_i=sY_i$ with monic
hull $L_n$, put
$$
 d_i^{(n)}=\frac{X_i U_0(Y_i)}{H_i L_n'(X_i)}
$$
using the pooled $H_i$ at the repeated label. At width twenty
the nine prescribed labels include $X_3=s t_3$. The cubic-density
identity requires
$$
 \int_0^1 X(1-X) T_3(X)q(X)\,dX
   =\sum_{i=1}^9 d_i^{(9)}q(X_i),\qquad q\in P_8 .
$$
Test $q=(X-X_3)q_0$. The last contact disappears and the other
eight factor denominators cancel. Thus the quartic
$T_4=(X-X_3)T_3$ satisfies
$$
 \int_0^1 X(1-X)T_4(X)q_0(X)\,dX
       =\sum_{i=1}^8 d_i^{(8)}q_0(X_i),\qquad q_0\in P_7 .
$$
For shifted Jacobi $J_j=P_j^{(1,1)}(2X-1)$ this is precisely the
three scalar equations
$$
 F_j(s)=\sum_{i=1}^8
      \frac{Y_i U_0(Y_i)}{H_i\prod_{k\ne i}(Y_i-Y_k)}
      J_j(sY_i)=0,\qquad j=5,6,7 .
$$
The omitted common $s^{-6}$ is guarded. The first five Jacobi
coefficients uniquely specify $T_4$, since the positive Gram is
invertible. At the regular endpoint its leading coefficient is
nonzero.

Conversely given this quartic moment rule, choose a simple real
root $X_3$, disjoint from all eight prescribed labels. The cubic
$T_3=T_4/(X-X_3)$ already pays every moment against a polynomial
vanishing at $X_3$. The constant moment uniquely fixes $H_3$ by
$$
 \frac{X_3 U_0(Y_3)}{H_3 L_8(X_3)}
 =\int_0^1 X(1-X)T_3(X)\,dX
  -\sum_{i=1}^8\frac{d_i^{(8)}}{X_i-X_3}.
$$
The nonzero divisors here are the same scalar mass and separation
guards. This is then the correct amplitude on the entire $P_8$
moment system by polynomial division. One additionally checks the
actual row-eleven determinant at this amplitude and scale, the
remaining real roots, the old-bank poles, final physical rank and
restore. Thus the moving regular target consists of three real
quartic moment equations followed by **one** causal test, with
$t_3$ selected from the quartic and no free fitted amplitude.

One can peel the second high site too: the first seven prescribed
labels give a quintic by one degree-six shifted Jacobi equation.
Two of its five roots must be the second/third high sites.
Their true amplitudes are obtained by the same constant
remainders on putting back the labels. This gives an alternative
one-scale-equation search, not additional scalar freedom.

## Exact frozen-head obstruction

Specialize \(r,z,w\) and the published branches \(k,v,h_w\).
Use the paid first affine high row, but allow either second
quadratic branch. The coefficients of $F_5,F_6$ belong to the
complete free rank-sixteen algebra formed by adjoining all four
monic quadratic generators, with the exact inverses used by
the prefix and the cofactor formulas. Their degrees are 5 and 6.
The map of free modules
$$
 (u,v)\longmapsto uF_5+vF_6,\qquad
 \deg u<6,\ \deg v<5
$$
has the literal $11$-column Sylvester matrix. The replay reduces
the full algebra at 1009, checks all divisions by recursive
quadratic norm, and evaluates its determinant norm. The norm
is $830$, so it is nonzero in the rational localization and the
determinant is a unit over the rational algebra. Every real
evaluation at either selected $t_2$ maps this unit to a unit.
Hence $F_5,F_6$ do not have a common real or complex root in
$s$ on the certified head. No irreducibility assertion and no
selection of just one finite-field branch is needed.

The third high clock and both its amplitude options have
already been eliminated from this necessary scalar test. A
zero-mass filler deletion with this retained fixed head would
produce exactly such a cubic contact rule, by the
[cofactor cancellation identity](../dirk14-twenty-scalar-filler-deletion/README.md),
so that deletion is impossible on this slice.
