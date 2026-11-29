# A guarded first high row in the twenty-stage DIRK14 fold

This pays the first **three of the six** chronological order-fourteen
gates in the [twenty-stage repeated-pair family](../dirk14-twenty-repeated-pair-gates/README.md).
The paid row is part of an actual real twenty-stage lower-triangular
tableau with fourteen scalar labels and fifteen nonzero physical
weights. The literal method still has **exact order thirteen**:
the two remaining reverse rows have strict nonzero quotient minors
(two potential gates at row 10 and one at row 11), and an actual
nested order-fourteen tree fails. This is not a new order-fourteen
upper bound. An opportunistic numerical agreement is not used to
assert any of the paid equalities.

With SymPy and python-flint, run the following from this directory:

    python3 -B paid_first.py --all-trees

The optional first positional argument selects a different research
directory. A checkout must contain both predecessor packets. The
independent full-size enclosures are optional, not the equality proof.

## Exact first high entrance

Use the source's rational opening $r=7/5,\ z=-3/10$ and its selected
radical branch, at $w=-1/12$. The first eight literal reversed stages
are fully fixed, including nonzero fifth and sixth proper interpolation
pivots. Retain the earlier notation for $p,M,q_j$, and let
$\mathcal L^{[0]},B^{[0]}$ be the exact quotient polynomials at affine
slope zero. The four-vector correction direction $d$ of the
[previous proof](../dirk14-twenty-repeated-pair-gates/README.md)
satisfies $d_0\ne0$. The order-fourteen target at the ninth reverse
row is
$$
 E(t,\eta)=(t^j\eta+q_j(t))_{j=0}^3,\quad
 V_0(t,\eta)=B^{[0]}(t)+\eta\mathcal L^{[0]}(t),\quad
 V=V_0+\frac{\mu h}{t(1+\mu t)}d,\quad
 h=p(t)+\eta M(t).
$$
Thus payment of all twelve requested reads means $V=\rho E$ for
one scalar $\rho$, which is this first appended row's actual diagonal.

Project each vector to the three coordinates $u_j-(d_j/d_0)u_0$
for $j=1,2,3$, and use the last projected coordinate of $E$ as
pivot. The other two projected equality tests are quadratic in
$\eta$:
$$
 f_1=A\eta^2+B\eta+C=0,\qquad
 f_2=A'\eta^2+B'\eta+C'=0 .
$$
Every coefficient here is a particular polynomial in $t$, obtained
by the cross-product with the chosen projected pivot; the replay
writes the coefficients directly, without root fitting. Put
$D=A'B-AB'$ and $N=AC'-A'C$. The univariate eliminant
$A N^2+BND+CD^2$ has opposite strict signs at the two rationals
$$
   6.63860245359591855172075081103225193474,\quad
   6.63860245359591855172075081103225193476 .
$$
Select its real root in this interval. The derivative is guarded on
the refined sign bracket. The true selected branch has $A,D\ne0$,
so $\eta=N/D$ solves both quadratic equations exactly. Use
$\rho=\bar V_{0,3}/\bar E_3$ and
$\theta=(\rho E_0-V_{0,0})/d_0$. Then
$\mu=\theta t/(h-\theta t^2)$ gives
$\mu h/[t(1+\mu t)]=\theta$, with every denominator guarded.
Hence $V=\rho E$ exactly. This is not a projection through a
vanishing pivot. In particular $h\approx358.639749$,
$\mu\approx1.94893200$, and $\rho\approx1.61205680$.
The actual row uses the seven scalar monomials $1,Y,\dots,Y^6$
plus $g,h$ as its nonzero nine-tap basis; taking the first nine
features of the control tableau in the predecessor is not needed.

## Matching the same row to scalar quadrature

We now have **seven**, not six, prescribed proper labels $Y_i$
and their nonzero pooled amplitudes $h_i^{\rm pool}$. For their monic
normalized hull $L_7$, set
$\ell_i=Y_i(1+\mu Y_i)/(h_i^{\rm pool}L_7'(Y_i))$. To take a
degree-five density $T$, impose the single extra scalar moment
$$
       \sum_i \ell_i P_6^{(1,1)}(2sY_i-1)=0.
$$
The replay checks opposite strict signs for this literal polynomial
of degree at most six at the rational scale endpoints
$.077752844135715395590$ and $.077752844135715395613$. Thus its
selected real root satisfies the equation exactly; none of the
dimension is paid by numerical near-zero. The first six Jacobi
coefficients uniquely determine $T$ from the first six moments,
with the factor $s^{-5}$ for the reflected physical scale.
Orthogonality now extends the density equation through degree six
and therefore pays all seven cofactor ratios, including the same
actual $h(t)$ on the ninth chronological row.

The five simple real density roots, in increasing order, are near
$.1199614660,.3357434451,.5735476988,.7808525127,.9312920555$.
Use roots 5,4,3 for the last three new proper reverse labels, and
the first two by reflection for the two old proper copies. With
$X=0,1$, the seven prescribed labels and five density roots, there
are fourteen distinct scalar sites. Their ordinary cardinal-integral
weights give exact quadrature through degree thirteen. The replay
checks all masses, actual old-bank poles, new tap determinants and
the restoration column divisor. No $U$ guard is inferred from the
scalar midpoint approximation.

## Physical scope and the failure at order fourteen

The exact row-nine quotient identity pays its twelve reads. The
remaining rows use explicit available tap solves that preserve the
nine low reads. The restoration changes only the last reverse row,
so row nine's high equalities survive literally. Together with
the proved old-bank identities, the low transpose-flag proof
supplies all 20,299 conditions through order thirteen. On the same
literal tableau the true mixed tree has strict defect
$$
  980\, b^T[c^3\odot A(c^2\odot A(c^6))]-1
      \approx -0.000355154194707461959 .
$$
The requested order-fourteen high projections are not asserted on
this tableau. The two late quotient tests in the exact gate theorem
remain unpaid even though the scalar degree-six primitive is already
paid here. The proof uses the signed co-site chart and does not rule
out adjusting the opening or choosing a different scale branch.
