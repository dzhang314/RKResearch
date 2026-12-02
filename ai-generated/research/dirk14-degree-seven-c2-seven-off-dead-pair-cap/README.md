# Seven disjoint off labels with a zero-weight repeat member cannot complete the real 12+8 fold

Keep the real twelve-old/eight-new degree-seven decoder fold and
its old copy, endpoint and padded-rank assumptions of the
[original rooted transfer](../dirk14-degree-seven-c2-two-anchor-single-overlap-cap/README.md).
The eight new physical rows have seven numerical off labels,
all disjoint from the old pure copies. Thus there is exactly one
doubled clock and six singleton clocks. Exactly one new weight
is zero, and it is a member of the doubled family; all other
individual new weights are live. This chart has no ordinary
order-fourteen completion. The exact same-clock split used below
transports only the necessary scalar/marked flag and weighted
tests, **not** arbitrary rooted profiles or a full tableau.

Write $X=1-c$, $B$ for the old hull, and use the raw matrix
$M=N^\top$ after reversing the physical chronology. It is
lower triangular without dividing by any weight. The actual
old transfer yields $BP_{m-6}\subset Z_m$ for $9\le m\le13$,
$XZ_m,NZ_m\subset Z_{m+1}$ for $m\ge8$,
the two lower old residual directions in $Z_8$,
$\gamma_6\in Z_8,\gamma_7\in Z_9$,
the original scalar quadrature through degree thirteen,
the actual sixth-print moments through degree six, and
$D_j=M(wX^j)-wX^{j+1}/(j+1)\in W_{13-j}$ for $j\le5$,
where $W_m=Z_m^\perp$.

## The zero-weight copy cannot be the earlier member

Let $s$ be the doubled clock and $V$ the difference of
its original two unit coordinates. Since $BP_6$
interpolates all seven off labels, $D_0,D_1$ belong
to $\mathbb RV$. The first **live** reverse row must
be the live copy at $s$, because a singleton at a nonzero
clock would have genuine $D_0=D_1=0$ and all earlier
weights zero, forcing its self both $X$ and $X/2$.
If the zero copy occurs before its live partner,
then it is the first **physical** reverse row
(it is the only zero weight). Its actual raw
$M(wp)$ vanishes for all scalar $p$, since its
only available donor has zero weight; this does
not require its column into later rows to vanish.
Thus its $D_0,D_1$ vanish. Their support on the
single vertical line forces them to vanish on
the live copy too, impossible at the first live
nonzero clock. Therefore the first physical
reverse row is the live earlier member $a$,
and its zero-weight partner $b$ is later.

## Exact original flag extracted before the split

The first row gives
$(D_1-sD_0)_a=w_a s^2/2\ne0$, so $W_{12}=\mathbb RV$
with $V=e_a-e_b$. The true advance $MV$ cannot
stay on its line. Otherwise use the
[rightmost-pivot scalar compression](../dirk14-causal-linear-scalar-compression/README.md)
there, since $X$ acts by $s$ on that line,
it contains $D_0,D_1$ and annihilates constants,
and the original $B^2$ weight moment is positive.
All retained clocks are nonzero, so the
first live scalar two-equation contradiction
applies even if one original weight is zero.

With actual first self $\delta$ define
$H=w_a(MV-\delta V)$. It lies in $W_{11}$,
has $H_a=0$, and has a nonzero pooled
projection. Orthogonality to $BP_5$ makes
that projection the full seven-site cofactor.
Its true pads $H,XH,X^2H$ plus $V$ give
$Z_9=BP_3$ by dimensions. Thus the original
$\gamma_6$ is polynomial of degree at most eight.
If the sixth printed $K_6+\gamma_6$ had degree
at most seven, its actual endpoint zeros
make it $X(X-1)R_5$. The genuine correction
moments and signed scalar rule give
$-\int_0^1X(1-X)R_5^2=0$, contrary to
the nonzero old sixth print. Therefore the
degree-eight $\gamma_6$ and the two lower
old directions in $Z_8$ are independent.
The exact annihilators are consequently

$$
 W_{11}=\mathbb RV+\mathbb RH,\quad W_{10}=\mathbb RV+HP_1,\quad
 W_9=\mathbb RV+HP_2,\quad W_8=\mathbb RV+HP_3 .
$$

These statements are about raw weighted
vectors, not division by the zero coordinate.
The actual scalar $D_j$ have their required
polynomial $H$ parts and vertical remainders.
The actual three marked vectors
$M(X^jH)$ lie in $W_{10-j}$ by the true
transpose unary pads, $j=0,1,2$.
In addition $H^\top B^2=0$ from
$H\in W_{11}$ and $B^2\in BP_5$.

## Causal same-clock split on these necessary identities only

Let $S$ be the identity away from the
original coordinates $a<b$, with the
two-copy block in that order equal to

$$
                  S=\begin{pmatrix}1/2&0\\1/2&1\end{pmatrix}.
$$

It is invertible and lower triangular
even if the two rows are not consecutive.
It commutes with $X$ because their clock
is the same, and its columns sum to one
within the numerical label. Set
$w'=Sw$, $M'=SMS^{-1}$ and $H'=SH$.
The new raw $M'$ is lower triangular.
Both weights at this pair are now $w_a/2$,
each nonzero with original live pool $w_a$.
Every other weight is unchanged.
Numerical pooled weights and scalar
moments are therefore unchanged.

For each $j$ the true same-clock
commutation gives the exact equations

$$
 D_j'=M'(w'X^j)-w'X^{j+1}/(j+1)=S D_j,\qquad
 M'(X^jH')=S M(X^jH).
$$

They transfer the original necessary
scalar and marked degrees, because
$SV=V/2$ and $S$ commutes with all
clock multipliers. The effective
head input is also correct:
$w'_a(M'V-\delta V)=H'$,
and $H'_a=0$. The actual head self
$\delta$ is unchanged by this triangular
similarity. The pooled $H'$ is the
same full seven-site cofactor, and
$(H')^\top B^2=H^\top B^2=0$ since
$S^\top B(X)^2\mathbf1=B(X)^2\mathbf1$.
Consequently the exact local scalar,
marked and positive original quadrature
tests used in the nonzero-pool argument
of the
[one-disjoint-repeat frame](../dirk14-degree-seven-c2-one-disjoint-repeat-frame/README.md)
all hold for these transformed data.
That argument now uses only those
tests: its actual causal virtual
tap identities give an impossible
separated fifth row, or a monomial
height contradicting the original
$H^\top B^2$ quadrature test.
In particular pair adjacency is
still impossible by the actual
pooled $D_1-sD_0$ test when its
pool is nonzero. Thus the required
first off donor for that retap is
actually available. No claim that
$S$ intertwines coordinatewise
products or actual rooted weights
is needed or made.

This contradiction exhausts both
raw chronologies for the zero-weight
member. It leaves a distinct
zero-weight singleton to the
[separate seven-off theorem](../dirk14-degree-seven-c2-seven-off-naked-zero-cap/README.md)
and does not treat fewer off labels
here.

## Replay

Python 3/SymPy checks the actual raw
split, including a nonconsecutive
pair, conjugation of weighted
defects and marks, the true head
self, and clock-constant testing.
Public inputs: original transfer
`167e037e`, nonzero-pool retap `9e1d3cba`
and scalar compression `0c0bec3f`.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
