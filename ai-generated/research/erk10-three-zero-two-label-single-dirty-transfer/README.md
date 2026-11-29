# Exactly three zero weights: two hidden labels transfer to a sole dirty stage

Over a characteristic-zero field, from any fourteen-stage strict order-ten tableau with exactly three zero weights, every quadratic defect invisible, and two distinct dirty labels one can construct another genuine fourteen-stage strict order-ten tableau with the **same three zero weights**, in which **only physical 2 has nonzero quadratic defect**. This is an existence reduction, not an exclusion of the latter family or an assertion that the original third defect vanishes.

The [repeated-dirty theorem](../erk10-three-zero-repeated-dirty-exclusion/README.md) gives the actual physical dirty rows 2 and 3, with $F_3=\langle e_2,e_3\rangle$. Put $\theta=c_2\ne0$, $\eta=c_3\ne\theta$, $s=A_{32}$ and $d_3=\theta s-\eta^2/2\ne0$. From $Ad\in F_3$ we have $A_{i3}=\kappa A_{i2}$ at all $i>3$, with $\kappa=-d_2/d_3=\theta^2/(2d_3)$. In particular at physical 4 (whether its weight is zero or not), the quadratic and cubic primitive errors vanish, giving for $r=A_{42}$,
$$
             r(\theta+\kappa\eta)=c_4^2/2,\qquad
             r(\theta^2+\kappa\eta^2)=c_4^3/3 .
$$
Both clock factors cannot vanish, since subtracting $\eta$ times the first from the second gives $\theta(\theta-\eta)\ne0$. If $c_4=0$ then $r=A_{43}=A_{41}=0$ would duplicate the origin. Thus both factors are nonzero. The second equals $\theta^3 s/d_3$, so $s\ne0$.

Keep $T$ the identity except for its third row. For $\eta\ne0$, let $D(z)$ be the quadratic interpolant of the actual defect readings $0,-\theta^2/2,d_3$ at $0,\theta,\eta$. Its second root is
$$
 N=2\theta s-\eta(\eta-\theta)=2d_3+\eta\theta,
 \qquad z=2\theta^2 s/N .
$$
Indeed $N\theta=2d_3(\theta+\kappa\eta)\ne0$, and
$$
     2\eta(\eta-\theta)D(X)=X(NX-2\theta^2s).
$$
Besides $z\ne0$, one has $N(z-\theta)=\theta\eta(\eta-\theta)\ne0$ and $N(z-\eta)=(\theta-\eta)2d_3\ne0$. Take the third row of $T$ to be quadratic Lagrange evaluation at $z$ on the first three old clock sites. Its third diagonal coefficient is $z(z-\theta)/[\eta(\eta-\theta)]\ne0$, while $(Td)_3=D(z)=0$; $T1=1$ and $T(c^2)=(Tc)^2$.

For $\eta=0$ quadratic Lagrange on three distinct clocks would be invalid. Instead set $(Tx)_3=x_2+\mu(x_3-x_1)$ with $\mu=-d_2/d_3\ne0$. Its third diagonal is nonzero, all clock polynomials are reproduced at the new clock $\theta$ because physical 1 and 3 both have old clock zero, and $(Td)_3=d_2+\mu d_3=0$.

In both cases use $A'=TAT^{-1}$ and $b'=bT^{-1}=b$ (the changed third row has output weight zero). Strictness follows from invertible lower triangularity and $c'=Tc$. For the [original graded conjugacy induction](../erk10-two-invisible-graded-conjugacy/README.md#1-rooted-transfer-including-composite-pure-errors), the premises are just $e_3\in F_3$, $T1=1$, nonzero third diagonal and quadratic reproduction, not that there were only two zero weights. Unary advances transport exactly. A product error is supported on $e_3$; with two positive grades and total degree two the inputs are affine clocks so the error is zero. Every higher discrepancy is paid by $Te_3=T_{33}e_3\in T F_3$. The induction on arbitrary composite pairs therefore places every new rooted stage input in the transported old model space with its correct model. Thus all new rooted tests through order ten hold. Finally $d'=Td$ by quadratic reproduction; besides the now-clean row 3 only old 2 was dirty and it remains unchanged.

Together with the [three-distinct-label exclusion](../erk10-three-distinct-hidden-complete/README.md), at exactly three weights that hide every quadratic defect it now suffices, **for the existence question**, to consider only a single dirty numerical clock. The new tableau constructed from two labels even has a single dirty physical stage. A one-label tableau originally given need not have a single dirty physical stage.

The [stock Lean ring receipt](../../lean/RKCert/ReviewedNative/ERK10ThreeGhostSecondRoot.lean) checks the cleared interpolant at its three inputs, the two noncoincidence identities, and the stage-four factors over a commutative ring. The field nonvanishing and the grade transfer are the mathematical argument above, not a fully formalized RK exclusion.
