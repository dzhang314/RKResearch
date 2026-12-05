# Exact Euclidean L1 saturation at grade five

Use Euclidean norms, with every derivative norm through four
(including the value of the vector field) at most one. Denote the
value and the next four derivatives at the point in question by
$\mathbf f,J,H,T,U$. Thus $H,T,U$ are symmetric multilinear maps.
List the nine elementary differentials in the following order:

|Index|Elementary differential|
|---:|---|
|1|$J^4\mathbf f$|
|2|$J^2H(\mathbf f,\mathbf f)$|
|3|$JH(J\mathbf f,\mathbf f)$|
|4|$JT(\mathbf f,\mathbf f,\mathbf f)$|
|5|$H(J^2\mathbf f,\mathbf f)$|
|6|$H(H(\mathbf f,\mathbf f),\mathbf f)$|
|7|$H(J\mathbf f,J\mathbf f)$|
|8|$T(J\mathbf f,\mathbf f,\mathbf f)$|
|9|$U(\mathbf f,\mathbf f,\mathbf f,\mathbf f)$|

Let $e_i$ be the conventional signed principal error coefficients
(in particular, divided by the rooted-tree symmetries).
The sharp Euclidean minimax $\mathcal E_5(\mathbf e)$ is the
largest norm of their linear combination of elementary differentials
over the unit derivative class, in arbitrary finite dimension.

**Theorem.** If all nine coefficients are nonzero, then

$$
 \mathcal E_5(\mathbf e)=\|\mathbf e\|_1
 \quad\Longleftrightarrow\quad
 \operatorname{sgn}(e_5)=\operatorname{sgn}(e_2),\qquad
 \operatorname{sgn}(e_6)=\operatorname{sgn}(e_1).
 \tag{1}
$$

The two conditions are independent; 128 of the 512 full-support
sign patterns attain L1. If some coefficients vanish, extension
of their specified signs to one of these 128 patterns is sufficient
for saturation, but necessity is not asserted.

## Necessity

It suffices to prove that equality implies both relations in (1).
The finite-dimensional attainment theorem in the
[earlier Euclidean minimax packet](../erk-accuracy-euclidean-minimax)
justifies taking a maximizing jet, even when dimension is unrestricted.
Equality in the triangle inequality forces all nine elementary
differentials to have unit norm and, after division by their prescribed
relative signs, to equal the same vector.

Write

$$
 \mathbf u_j\coloneqq J^{j-1}\mathbf f,\qquad 1\le j\le5.
 \tag{2}
$$

All five are unit vectors, since $J$ is a contraction and
$\|\mathbf u_5\|=1$. The linear contraction $J$ is an isometry
on $\operatorname{span}\{\mathbf u_1,\mathbf u_2,\mathbf u_3,\mathbf u_4\}$:
indeed, the positive semidefinite operator $I-J^*J$ vanishes on
each listed vector. Consequently $J^2$ is an isometry on the
span of the first three chain vectors. Pulling the equalities
for differentials 2 and 3 back through $J^2$ and $J$ gives, for
some $a,b,c,d\in\{-1,1\}$,

$$
 \begin{aligned}
 H(\mathbf u_1,\mathbf u_1)&=a\mathbf u_3,\\
 H(\mathbf u_1,\mathbf u_2)&=b\mathbf u_4,\\
 H(\mathbf u_1,\mathbf u_3)&=c\mathbf u_5,\\
 H(\mathbf u_2,\mathbf u_2)&=d\mathbf u_5.
 \end{aligned}
 \tag{3}
$$

For example, if $J^2 H(\mathbf u_1,\mathbf u_1)=a\mathbf u_5$,
then $J^2$ preserves the norms of both $H(\mathbf u_1,\mathbf u_1)$
and $\mathbf u_3$, so is isometric on their span; their images
being equal up to sign yields the first equality. Relative to
the sign of differential 1, the signs of differentials 2, 3, 5,
and 7 are respectively $a,b,c,d$; differential 6 has sign $ac$.

We need a constraint on the three unit vectors
$H(\mathbf x,\mathbf x)$, $H(\mathbf x,\mathbf y)$,
$H(\mathbf y,\mathbf y)$ when $\mathbf x,\mathbf y$ are unit.
For abbreviating this calculation, denote them by $\mathbf A$,
$\mathbf B$, $\mathbf C$ and put $\tau=\langle\mathbf x,\mathbf y\rangle$.
The contractions $H(\mathbf x,\cdot)$ and $H(\mathbf y,\cdot)$
preserve the inner product on the span of $\mathbf x,\mathbf y$.
Therefore $\langle\mathbf A,\mathbf B\rangle=
\langle\mathbf B,\mathbf C\rangle=\tau$.
On the other hand, contraction on $\mathbf x+\mathbf y$ twice gives

$$
 \|\mathbf A+2\mathbf B+\mathbf C\|^2
 \le (2+2\tau)^2.
$$

Expanding yields
$\|\mathbf A+\mathbf C\|^2\le4\tau^2$; projection onto
the unit vector $\mathbf B$ gives the reverse inequality.
Thus

$$
 \mathbf A+\mathbf C=2\tau\mathbf B.
 \tag{4}
$$

Apply (4) with $\mathbf x=\mathbf u_1,\mathbf y=\mathbf u_2$.
Equation (3) gives
$a\mathbf u_3+d\mathbf u_5=2\tau b\mathbf u_4$.
Pull this back through the isometry $J^2$ and apply
$H(\mathbf u_1,\cdot)$ to obtain successively

$$
 \begin{aligned}
 a\mathbf u_1+d\mathbf u_3&=2\tau b\mathbf u_2,\\
 \mathbf u_3+dc\mathbf u_5&=2\tau\mathbf u_4.
 \end{aligned}
$$

Subtract $a$ times the original identity:

$$
 d(c-a)\mathbf u_5=2\tau(1-ab)\mathbf u_4.
$$

If $|\tau|<1$, then $\mathbf u_4,\mathbf u_5$ are linearly
independent, so $c=a$. If $|\tau|=1$, then
$\mathbf u_2=\pm\mathbf u_1$ and
$\mathbf u_3=\mathbf u_5=\mathbf u_1$; equation (3) again gives
$c=a$. Hence $ac=1$. These are exactly the two sign relations in
(1).

## Sufficiency

Identify the Euclidean plane with $\mathbb C$ as a real vector
space; its orthonormal basis is $\mathbf e_1=1,\mathbf e_2=i$.
After multiplying every prescribed sign by the sign of differential
1, write $s_j$ for the resulting signs, so $s_1=1$,
$s_5=s_2=a$, $s_3=b$, $s_7=d$, and $s_6=1$.
Let $\rho=-ad$ and choose

$$
 \mathbf f=\mathbf e_1,\qquad
 J\mathbf e_1=\mathbf e_2,\qquad
 J\mathbf e_2=\rho\mathbf e_1.
$$

Define $H$ as complex multiplication followed by the orthogonal
map sending $1$ to $a\rho\mathbf e_1$ and $i$ to
$b\rho\mathbf e_2$. Define $T$ as the triple complex product
followed by the orthogonal map sending $1$ to
$s_4\rho\mathbf e_2$ and $i$ to $s_8\mathbf e_1$.
Define

$$
 U(\mathbf x,\mathbf y,\mathbf z,\mathbf w)
 =s_9 x_1y_1z_1w_1\mathbf e_1.
$$

All the multilinear maps are symmetric contractions, because
absolute values multiply in $\mathbb C$ and all postmaps are
orthogonal (the last map is a signed rank-one contraction).
They are the derivatives of a polynomial real vector field with
these prescribed Taylor tensors. Substitution gives differential
$j$ equal to $s_j\mathbf e_1$ for all nine indices. The resulting
principal error has norm $\sum_j|e_j|$, proving (1).

The same construction extends any partially specified signs
consistent with (1). For grades through four it proves unrestricted
L1 attainment: through grade three one can choose independent
scalar derivative signs; at grade four take $\rho=1$ above and
choose the two orthogonal images of $H$ to give the desired
signs for $JH(\mathbf f,\mathbf f)$ and $H(J\mathbf f,\mathbf f)$.
The arbitrary sign of $T(\mathbf f,\mathbf f,\mathbf f)$ is
obtained by a signed rank-one trilinear contraction. Normalize
all signs relative to the chain as before. 

## Consequences for classical methods

With the tree order fixed above, the classical RK4 coefficients are

$$
 \left(-\frac1{120},\frac1{480},-\frac1{240},
 -\frac1{720},\frac1{120},-\frac1{480},\frac1{160},
 \frac1{480},\frac1{2880}\right).
$$

Both required relations hold, so its sharp Euclidean minimax is
exactly $101/2880$. The 3/8 method coefficients are

$$
 \left(-\frac1{120},-\frac1{720},\frac1{360},
 -\frac1{1620},\frac1{120},\frac1{720},\frac1{360},
 -\frac1{720},\frac1{6480}\right).
$$

Neither relation holds, so its true minimax is strictly smaller than
its conventional L1, namely $11/405$. Its exact minimax value is not
determined here. The stump Gram relaxation attains L1 for both.

The proof is algebraic and mathematical, not Lean-formalized.
The replay grade5_signs.py checks the exact rational RK residuals
and all 128 attaining two-dimensional integer constructions.
