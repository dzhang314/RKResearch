# A strict stump-Gram relaxation gap

The one-hole contraction inequalities do not impose every
compatibility condition of a symmetric multilinear map of
Euclidean operator norm at most one. Here is an exact grade-five
counterexample, realized by ordinary explicit RK tableaux.

## A sign pattern feasible in the Gram relaxation

Assign a sign $s_t$ recursively to every tree. Multiply its
children's signs and negate the result exactly when the root
has two children of orders $(1,2)$ or $(1,3)$ (unordered).
Inserting $t$ into any simple fixed stump then multiplies its
sign by a factor depending only on the fixed side trees and
$|t|$. Consequently $s_{S(t)}/s_t$ is constant on the input
grade, and the rank-one matrices

$$
 (G_r)_{tu}=s_ts_u
$$

satisfy all contraction inequalities.

At grade five take the nine conventional coefficients
$e_t=s_t$. Their L1 norm is nine and their relaxed Gram score
is exactly nine. In the tree order of the
[grade-five saturation theorem](grade5-saturation.md) their
sign pattern is $(+,+,-,+,-,-,+,+,+)$. The theorem already
proves that the actual Euclidean minimax is strictly smaller.
The following quantitative argument gives a strict upper
bound independent of dimension.

## Quantitative bound

Set $\epsilon=10^{-4}$ and suppose the norm of the sum of
the nine signed elementary differentials is at least $9-\epsilon$.
Let $\mathbf v$ be the unit vector in its direction.
Projection onto $\mathbf v$ shows that each unit-bounded
signed differential $\mathbf w_t=s_tF_t$ satisfies

$$
 \langle\mathbf w_t,\mathbf v\rangle\ge1-\epsilon,\qquad
 \|\mathbf w_t-\mathbf v\|\le\sqrt{2\epsilon}.
 \tag{1}
$$

In particular, all nine differential norms are at least
$1-\epsilon$.

Write $\mathbf u_j=J^{j-1}\mathbf f$, as in the saturation
proof. All five chain norms are at least $1-\epsilon$.
For any tree $t$ of grade $r<5$, its extension by $5-r$ unary
vertices has the same sign. Apply (1) to this extension and
the chain of grade five. The images of $F_t$ and $s_t\mathbf u_r$
under the contraction $L=J^{5-r}$ differ by at most
$2\sqrt{2\epsilon}$. Both image norms are at least $1-\epsilon$.

For a contraction $L$, the operator $D=I-L^*L$ is PSD.
If $\|\mathbf x\|\le1$ and $\|L\mathbf x\|\ge1-\epsilon$,
then $\|D^{1/2}\mathbf x\|^2\le2\epsilon$. Thus for these
two inputs their squared difference is at most $8\epsilon$
from their images plus $8\epsilon$ from their defects. We obtain

$$
 \|F_t-s_t\mathbf u_r\|\le4\sqrt\epsilon .
 \tag{2}
$$

The same bound holds at grade five by (1).
The signs at each grade now imply that

$$
 \begin{aligned}
 H(\mathbf u_1,\mathbf u_1)&\text{ is within }4\sqrt\epsilon
   \text{ of }\mathbf u_3,\\
 H(\mathbf u_1,\mathbf u_2)&\text{ is within }4\sqrt\epsilon
   \text{ of }-\mathbf u_4,\\
 H(\mathbf u_1,\mathbf u_3)&\text{ is within }4\sqrt\epsilon
   \text{ of }-\mathbf u_5,\\
 H(\mathbf u_2,\mathbf u_2)&\text{ is within }4\sqrt\epsilon
   \text{ of }\mathbf u_5.
 \end{aligned}
 \tag{3}
$$

All four actual images are elementary differentials, and have
norm at least $1-\epsilon$ because their unary extensions do.
For any two unit-bounded inputs with image norms at least
$1-\epsilon$, the identity $I-L^*L=D$ and Cauchy–Schwarz give
inner-product distortion at most $2\epsilon$.
Apply this to the slice contraction $H(\mathbf u_1,\cdot)$,
then use (3). For $j=2,3$,

$$
 |\langle\mathbf u_1,\mathbf u_j\rangle
     +\langle\mathbf u_3,\mathbf u_{j+2}\rangle|
 \le2\epsilon+8\sqrt\epsilon .
$$

Applying the same distortion bound to $J^2$ gives

$$
 |\langle\mathbf u_1,\mathbf u_j\rangle|
 \le2\epsilon+4\sqrt\epsilon,\quad j=2,3.
 \tag{4}
$$

By shifts through powers of $J$, the three pairwise inner
products among $\mathbf u_3,\mathbf u_4,\mathbf u_5$ have
absolute value at most $4\epsilon+4\sqrt\epsilon$.

Now put $\mathbf z=(\mathbf u_1+\mathbf u_2)/\sqrt2$.
Equation (4) gives $\|\mathbf z\|^2\le1+2\epsilon+4\sqrt\epsilon$.
Bilinearity and (3) show that $H(\mathbf z,\mathbf z)$ is
within $8\sqrt\epsilon$ of

$$
 \mathbf w=\tfrac12\mathbf u_3-\mathbf u_4+\tfrac12\mathbf u_5.
$$

The individual norm lower bounds and the pairwise inner-product
bounds give

$$
 \|\mathbf w\|^2\ge\tfrac32(1-\epsilon)^2
  -\tfrac52(4\epsilon+4\sqrt\epsilon)
  > (1.18)^2 .
$$

Hence $\|H(\mathbf z,\mathbf z)\|>1.10$, whereas a bilinear
contraction gives
$\|H(\mathbf z,\mathbf z)\|\le\|\mathbf z\|^2\le1.0402$.
This contradiction rules out the assumed value. By
finite-dimensional attainment, the sharp Euclidean minimax
is strictly below $8.9999$. 

## Exact RK realization

The earlier
[Euclidean minimax theorem](../erk-accuracy-euclidean-minimax)
constructs a rational 17-stage strictly lower-triangular
matrix $A$ for which the seventeen Butcher weight vectors
through grade five are a basis.

Keep that $A$ and prescribe the eight scalar elementary weights
through grade four to be the exact ones. The nine grade-five
weights are then prescribed by adding $\sigma(t)e_t$ to
$1/t!$, where $\sigma(t)$ is the tree symmetry factor and
$e_t$ is the conventional coefficient. The basis property
gives a unique rational $\mathbf b$ for each prescription.
Construct two tableaux with all nine $e_t=1$ and with
$e_t=s_t$ respectively.

Both have exact ordinary order four, all nine absolute principal
coefficients equal to 1, the same full stability polynomial

$$
 R(z)=1+z+\frac{z^2}{2}+\frac{z^3}{6}
       +\frac{z^4}{24}+\frac{121}{120}z^5,
$$

and Gram score nine. The positive profile has true Euclidean
minimax nine, attained by a scalar polynomial jet with unit
derivatives. The other has true minimax strictly below 8.9999.

Thus the stump Gram relaxation is not the sharp Euclidean
minimax in general, even on actual exact RK tableaux with
all nonzero grade-five coefficients. Neither adding all
composed one-hole stumps nor optimizing their sparse packing
can recover this specific missing multilinear constraint.

The frozen gap-control.json contains both rational tableaux
and rank-one witnesses. The replay independently checks all
seventeen tree conditions for each, their full polynomial,
the sign Gram constraints, and the rational inequalities in
the quantitative proof. It does not assert Lean formalization
or add synthetic controls to application coverage.
