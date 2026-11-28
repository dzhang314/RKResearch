# A two-clock release toward rational DIRK12 in sixteen stages

The [17-stage rational witness](../dirk12-seventeen-rational-boole/README.md) uses nine old physical stages, eleven suffix rows and three whole-row copies. This experiment cuts the scalar suffix to ten rows, so a feasible fit would have sixteen physical stages. It retains the Boole bank, the three copy sites, the low reverse identities, and the degree-six residual band. It excludes a finite set of **fixed pins but arbitrary rational moving clocks**, not an unrestricted sixteen-stage method.

Keep 0, 1 and the copy sites $1/3,1/2,2/3$. The union of the ordinary scalar clocks of the rational 17-stage and factorial-only 18-stage witnesses consists of nine other sites. Retain any four of them as fixed pins. Add two arbitrary distinct rational ordinary clocks $t,u$, different from all fixed pins, with every scalar score nonzero. The two releases may be anywhere among the ordinary reverse rows; the three copies are last.

## All-height scalar and early read reduction

Let $P_U$ be the nodal polynomial on the nine fixed sites and $J_k=I(X^k P_U)$, where $I$ is integration from 0 to 1. An eleven-site degree-eleven scalar rule requires

$$
 J_2-(t+u)J_1+tuJ_0=0.
$$

All 126 fixed sets have $J_0J_2\ne J_1^2$, so $u=(tJ_1-J_2)/(tJ_0-J_1)$ for an actual finite pair. In particular, no denominator-zero component of this relation is discarded.

There are nine nonterminal reverse sites. The eight positive cubic-defect moments force $\mathbf G$ onto the one cofactor line, with base $g(x)=1/[x\prod_{z\ne x}(x-z)]$ on those nine sites. For a fixed ordinary site $x$ put $P_x=P_U/(X-x)$. Lagrange weights give

$$
 \frac{w_x}{g(x)}
  =\frac{I((X-t)(X-u)P_x)}{x-1},\qquad
 \frac{w_t}{g(t)}
  =\frac{J_1-uJ_0}{t-1}.
$$

The corresponding ratio at $u$ interchanges $t,u$. These formulas determine all first-two calibration equations without choosing signed weights independently. The first two actual rows then impose the [second-row alternatives](../dirk12-boole-eleven-scalar-contraction/README.md), with the first row fixing the common $\mathbf G$ scale. For the third row, interpolate $G_i/(w_i y_i)$ on the three actual ordinates $y_i=1-x_i$ and apply the three power reads and the $\mathbf G$ read. This is a necessary exact condition on the moving clocks, and the replays separately validate the original literal rows of every surviving finite candidate.

For example, if the first two rows are trapezoids at ordinates $a,b$, their normalized cubic readings are $a^3/6,b^3/6$. With third ordinate $c$ and normalized read $h$, the interpolating cubic is $y^3/6+\epsilon y(y-a)(y-b)$ with $\epsilon=(h-c^3/6)/(c(c-a)(c-b))$. If $h\ne c^3/6$, the third $\mathbf G$ equation simplifies to

$$
 (3c/2-a-b)h = c^2\bigl(c(a+b)-3ab\bigr)/12 .
$$

This identity is independently checked in its cleared form by the portable Lean companion. The replay uses the general interpolation and includes the second nontrapezoidal phase.

## Complete result for the chosen pins

If either released clock is among the first three nonterminal rows, exact rational-function factorization leaves no distinct configuration; all 5,254 candidates are fixed/moving clock collisions. No identically zero or scalar-pole component is left.

If both are later, the calibration equations are affine in the elementary symmetric parameters $t+u,tu$. There are six valid first-three orders, all on the same scalar mesh with released sites $2/33,2/11$. For each of the 36 literal remaining ordinary orders, the row-wise rational solution spaces of the five low equations are constructed. The two top reads on the three-dimensional Boole band are inconsistent on their product, even over the rationals.

To replay from repository root:

~~~sh
p=ai-generated/research/dirk12-boole-rational-sixteen-two-release
a=ai-generated/research/dirk12-eighteen-factorial-boole/paid19-reverse-fit.json
b=ai-generated/research/dirk12-seventeen-rational-boole/reverse-fit17.json
python3 -B "$p/early.py" "$a" "$b"
python3 -B "$p/late.py" "$a" "$b" /tmp/boole-sixteen-late.json
python3 -B "$p/top.py" /tmp/boole-sixteen-late.json
~~~

The early replay uses SymPy for exact rational-function factorization. The late replay and exact affine row solver use the Python standard library.
