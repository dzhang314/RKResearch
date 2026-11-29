# A one-parameter family of minimal real DIRK11 tableaux

The optimal [13-stage D360 tableau](../dirk11-thirteen-k3-short-flag/REAL-ORDER11.md)
is not an isolated ordered tableau. Fix a real embedding of its clock
field $L$, the old-root order, and a Radau orientation $(x,y)$.
For **every** real $T$ other than $0$ or $y$, there is a 13-stage
ordinary DIRK tableau of exact order eleven, with second physical
clock $T c_a$ instead of $c_a$. In fact the construction is defined
over $L[T,1/(T(T-y))]$. Its entire matrix differs from the tied
matrix by **at most two rank-one matrices**. Distinct values of $T$
give distinct ordered tableaux. The family even gives uncountably
many different one-step maps on the scalar linear test equation, as
shown below (without claiming pairwise distinction for every two parameters). There is no claim about the two excluded
parameter values.

## Explicit rank-two update

Use **physical row order**. Write $\mathbf u_o,\mathbf u_d,\mathbf u_y$
for the coordinate vectors at the origin, dirty stage and earlier
Radau ghost, i.e. stages 1, 2 and 3 in one-based physical notation.
The later Radau ghost has normalized clock $x$ and the pure weighted
stage 5 has clock $\gamma=c_a\ne0$. In the tied tableau $A_1$, write
$\mathbf q$ for a vector supported on the five unweighted ghosts:
it equals $\mathbf h/h_y$ for the barycentric vector of the
[dual flag](../dirk11-thirteen-k3-short-flag/REAL-ORDER11.md).
Equivalently, on those five ghosts only,
$q_i=(A_1)_{i,d}/(A_1)_{y,d}$. In particular $q_y=1$ and
$q_x=\rho=-N_{y,a}/N_{x,a}$. All these denominators are
nonzero in the original tied construction. Put
$$
 d(T)=\frac y2+\frac{y^2}{6(T-y)},\qquad
 \lambda(T)=-\frac{y^3}{6T(T-y)} .
$$
Retain $\mathbf b$ and set
$$
 \begin{split}
 A_T=A_1
  &+\gamma\,\mathbf q
      \big[(d(T)-d(1))(\mathbf u_y-\mathbf u_o)
          +(\lambda(T)-\lambda(1))(\mathbf u_d-\mathbf u_o)\big]^{\mathsf T}\\
  &+\frac{\gamma(T-1)}2\,
                 \mathbf u_d(\mathbf u_d+\mathbf u_o)^{\mathsf T}.
 \end{split}
$$
This formula by itself defines the family from the tied answer. It
also reproduces the general $\eta=T$ source of the older
[finite builder](../dirk11-thirteen-f331-k3/build.py): at the $y$-receiver
row of the reversed $N$, checking the three earlier ghost-source
columns requires a Vandermonde solve. The changed normalized $x,y$
columns in that row are respectively $\rho[d(T)-d(1)]$ and
$d(T)-d(1)$. Extending them by $[d(T)-d(1)]\mathbf q$ on all five
ghost columns solves those same three reads, since
$\sum_i g_iq_iX_i^k=0$ for $k=0,1,2$ and $V_i=g_i$ on the ghosts.
The solution is unique. The dirty receiver changes by
$[\lambda(T)-\lambda(1)]\mathbf q$ on the same columns, and the
origin receiver balances each column sum. The two dirty trapezoid
taps change from $\gamma/2$ to $\gamma T/2$. All fixed weighted
source solves stay unchanged: their right sides at the dirty stage
are zero since $w_d=g_d=0$, and nowhere else does its label enter a
weighted source. These are exactly the two displayed outer products,
after transposition and rescaling. In particular the only additional
parameter denominators are $T$ and $T-y$; collision with the other
Radau clock $x$ is harmless.

## Why the complete order proof persists

The second clock is now $\gamma T$ while **all other clocks and all
weighted rows are unchanged**. Indeed summing the outer products
against $\mathbf1$ changes only the dirty component of the row-sum
vector, by $\gamma(T-1)$. The support of $\mathbf q$ starts at the
$y$ stage, so the update is lower triangular. Its second diagonal
is $\gamma T/2\ne0$. The first diagonal remains zero.

Work first in $L(T)$. Every homogeneous dual space $D_j$ of the
tied proof is the same for this family: both systems of moment probes
ignore the dirty label since $b_d=g_d=0$. The origin is unchanged.
The crucial facts are $D_3=\langle\mathbf u_d\rangle$,
$D_4=\langle\mathbf u_d,\mathbf q\rangle$, and
$A_1\mathbf u_d\in D_4$. The bands are increasing as the moment
ceilings fall. Since $\operatorname{im}(A_T-A_1)\subseteq D_4$,
every $A$-action into grade four or higher stays valid; the source
bands for earlier actions are zero. Clock multiplication now adds
only a multiple of $\mathbf u_d$, so its required inclusions also
persist. Product and output-silence checks have not changed at all.

For $E_m(T)=m A_T\mathbf c_T^{\,m-1}-\mathbf c_T^{\,m}$, expand the
difference from $E_m(1)$. The change of any clock power is supported
only at the dirty stage. Thus the part acted on by $A_1$ is in
$\langle A_1\mathbf u_d\rangle$; the $A_T-A_1$ image is in $D_4$;
and the final clock-power difference is in $D_3$. Consequently
$E_m(T)-E_m(1)\in D_4$ for every $m$. All primitives of grade
$m\ge4$ are therefore settled immediately.

For the remaining small grades: $E_1(T)=0$ by row sums.
On the dirty row the two trapezoid taps give $E_2(T)=0$. At the
earlier Radau row the dirty/self taps in units of $\gamma$ are
$\lambda(T),d(T)$, respectively. Directly
$$
 d(T)y+\lambda(T)T=y^2/2,\qquad
 d(T)y^2+\lambda(T)T^2=y^3/3 .
$$
Thus $E_2(T),E_3(T)$ vanish on that row. Since $q_y=1$, any vector
of $D_4$ vanishing at $y$ is supported only on the dirty stage.
We obtain $E_2(T)=0$ and $E_3(T)\in D_3$. This proves every primitive
and action needed for the [rooted-forest induction](../dirk11-thirteen-k3-short-flag/REAL-ORDER11.md).
It does not presume that a former primal pivot is still live at
each $T$. The eleven scalar moments are unchanged. Since the resulting
order equations have coefficients in $L[T,1/(T(T-y))]$ and vanish
in its fraction field, they are identities in that localization.

The normalized order-twelve bush defect remains
$J_5(z)/(152460J_4(z))$, a nonzero **constant** in $L$: only the
seven-node rule is involved; no positivity of its weights is used.
In particular this constant is a unit in every nonzero algebra over
the parameter ring. Under any real specialization the recovered
ratio $c_2/c_5=T$ distinguishes the members of the family.

## Distinction as one-step methods

On the scalar linear test equation the stability function is
$1+z\mathbf b^{\mathsf T}(I-zA_T)^{-1}\mathbf1$. Its coefficient
of $z^{12}$ is the rational function
$C(T)=\mathbf b^{\mathsf T}A_T^{11}\mathbf1$.
At the pinned 331 place the original tied literal gives $C(1)=304$
and the independently rebuilt $T=2$ literal gives $C(2)=45$,
modulo 331. Both parameters are regular there. Hence $C(1)-C(2)$
is nonzero in $L$, proving that $C(T)$ is not constant.
The same rational function remains nonconstant under every real field
embedding. A fixed real value has only finitely many preimages
(the numerator of $C(T)-v$ is a nonzero polynomial).
Consequently each real embedding yields uncountably many distinct
stability functions, distinguished already at order twelve.
No inference of characteristic-zero equality from finite residues is used.

## Exact finite and $p$-adic specializations

At each of the [ten split primes](../dirk11-thirteen-all-powers/) use
its already certified integral tied tableau, choice of $x,y$, unit
$\gamma$, and unit ghost normalizing denominators. The formula has
entries in $\mathbb Z_p[T,1/(T(T-y))]$ and its order-eleven
identities hold there by the exact proof. To guarantee exact
order in all residue characteristics (including 1277, where the
order-twelve bush vanishes), use **one different order-twelve tree**:
at the root it has five leaf children and one six-vertex bush child.
Its normalized defect is
$$
 72\,\mathbf b^{\mathsf T}
      \big(\mathbf c_T^{\,5}\mathbin{\odot}(A_T\mathbf c_T^{\,5})\big)-1 .
$$
Here $\odot$ means coordinatewise multiplication. Every weighted row
of the matrix is unchanged and has zero tap to the dirty stage.
The last property follows from $A_1\mathbf u_d\in D_4$ (all $D_4$
vectors vanish on weighted stages); it is also direct in the builder.
Thus this entire scalar is independent of $T$. At the ten primes
in increasing order, its residues are
$$
 79,\ 357,\ 1,\ 471,\ 333,\ 8,\ 331,\ 270,\ 1064,\ 606 .
$$
These are units, so every $\eta\in\mathbb Z_p$ with $\eta,\eta-y$
units, and its reductions to all exponents, give exact order eleven.
The same conclusion holds over every nonzero algebra of the parameter
ring by the same unit. At 331 the previously tabulated separated
integer $\eta$ is congruent to 1, and $y\equiv109$; thus this
**does** prove all exponents for that older separated path as well.
The earlier tied-only assertion did not cover it. Different $\eta$
may also be chosen separately in CRT factors.

Over the [degree-360 unramified integer ring at 9049](../dirk11-thirteen-unramified-all-powers/),
the same family works in each of its twelve old/Radau orientations:
take any $\eta$ with $\eta,\eta-y$ units and any positive reduction
exponent.
Here the constant bush itself is a unit since $9049\nmid152460$,
$J_4,J_5$ are nonzero of degree below 360, and $z$ generates
$\mathbb F_{9049^{360}}$ in the residue field. This assertion about
algebras receiving the coefficient ring is not an assertion about
the prime field $\mathbb F_{9049}$.

## Replay

Use Python with SymPy and python-flint 0.9.0.

    python3 -B radau.py
    python3 -B check_specializations.py

The first script checks the normalized Radau identities (including
the redundant quartic ratio) directly in the rational function
field. The second checks the explicit rank-two update entrywise
against the old builder, at $\eta=2$ and $\eta=x$ for each of the
ten primes, and the builder checks all 3,047 tree equalities at
each of those twenty specializations. It separately recomputes
the parameter-invariant next-order defect; see [residue.txt](residue.txt).
These finite checks supplement rather than prove the universal
parameter identities.
