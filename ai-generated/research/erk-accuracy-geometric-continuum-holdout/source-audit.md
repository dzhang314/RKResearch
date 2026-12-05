# Literal source-table verification

This supplement records exact source checks performed when looking for
more independent high-order method families. It is a check of the
literal published coefficients, not a statement about an author's
intended construction, and not a novelty claim.

## Huťa–Penjak 1984

[Huťa and Penjak, A contribution to Runge–Kutta formulas of the 7th
order with rational coefficients](https://doi.org/10.21136/AM.1984.104115),
Aplikace matematiky 29 (1984), 411–422, displays an eleven-stage formula
in equation (14), printed p.421. The exact coefficient transcription
in primary_tables.py was checked against the enlarged public scan
and its stated row sums. The source PDF hash identifies the scan in
source-table-audit.json; no part of the source PDF is reproduced here.

The 17 vector rooted-tree order conditions through grade five
hold. Six grade-six conditions fail. For example, for the tree
with two leaf children and one two-leaf bush child the elementary
weight must be $1/18$, but exact rational arithmetic gives

$$
 \mathbf b^T C^2 A\mathbf c^{\odot2}
 =\frac{2854889}{51321600}
 \ne\frac1{18},\qquad
 18\mathbf b^T C^2 A\mathbf c^{\odot2}-1
 =\frac{3689}{2851200}.
$$

Here $\mathbf c=A\mathbf1$ and $C=\operatorname{diag}(\mathbf c)$. This calculation is independently performed by the standard
Python Fraction arithmetic, in addition to the generic rooted-tree
recurrence. There is also a scalar counterexample, avoiding
any question about whether the source's scalar order equations
should imply general vector order. For the smooth autonomous IVP

$$
 y'=1+\frac{y^2}{2}+\frac{y^3}{6},\qquad y(0)=0,
$$

the exact solution through degree six is

$$
 y(h)=h+\frac{h^3}{6}+\frac{h^4}{24}
      +\frac{h^5}{30}+\frac{h^6}{48}+O(h^7).
$$

Direct substitution of exact univariate series into the
literal printed RK stages and weights, independent of the
tree calculation, gives an additional
$3689h^6/205286400$ in the numerical solution.
Thus the printed formula fails even scalar sixth order.

This establishes ordinary order five for the literal printed
tableau, not a finding about a possible corrected or intended
order-seven formula. We do not count it as an independent
published seventh-order method. It is retained only as a
clearly labeled control for its verified order.

## Fehlberg 1968

[Fehlberg, Classical fifth-, sixth-, seventh-, and eighth-order
Runge–Kutta formulas with stepsize control,
NASA TR R-287](https://ntrs.nasa.gov/api/citations/19680027281/downloads/19680027281.pdf),
Table VIII (printed p.49), provides an exact ten-stage embedded
6(7) pair. Its row sums and all ordinary vector order conditions
were checked directly over the rationals. The order-six output
satisfies all 37 rooted-tree conditions through grade six and
fails 18 grade-seven conditions. The order-seven output
satisfies all 85 through grade seven and fails 105 grade-eight
conditions. These add two verified formula outputs to the
held-out study, but we conservatively group related Fehlberg
constructions when assigning independent pedigree weights.

The exact arithmetic source checks can be replayed using
primary_tables.py and audit.py. The latter also performs the
independent scalar order-series calculation.
