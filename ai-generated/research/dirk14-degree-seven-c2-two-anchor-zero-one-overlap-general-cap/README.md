# Zero or one overlap cannot attach this real twelve-old endpoint fold

This closes the ordinary order-fourteen attachment of the
degree-seven 12-old/8-new fold under the old hypotheses of
the [single-endpoint theorem](../dirk14-degree-seven-c2-two-anchor-single-overlap-cap/README.md):
square old decoder with $\ker D=F_6$, five distinct actual
pure evaluation copies containing both endpoints and carrying
all old output weight, original old clock-padded ranks
$5,6,7$ from $F_7,F_7+cF_7,F_7+cF_7+c^2F_7$, and the actual
sixth primitive defect $\rho_6$ zero at both old endpoints
but nonzero at one pure copy. The eight new physical clocks
are distinct and individually live. **At least two overlaps
with the old pure labels are necessary** in this frame.
Neither the old tilted nor the old non-tilted correction
shape is assumed. Repeated or zero-weight new stages,
different old endpoint/rank conditions and unrestricted
width twenty are not covered.

Write $X=1-c$, $B$ for the monic five-copy hull,
$Z_m$ for the original rooted residual span through
size $m$, and $W_m=Z_m^\perp$ in the eight new physical
coordinates. The original clock/unary transfer in the
single-endpoint theorem applies in all the cases here.
It gives $BP_3\subset Z_9$, its clock pads up to
$BP_7\subset Z_{13}$, $X Z_m,N Z_m\subset Z_{m+1}$
for $m\ge8$, and $\gamma_6=k_6-K_6\in Z_8$.
Here $K_6=D(\rho_6)$ actually matches all old
printed sixth corrections. The true padded order
tests give $D_j\in W_{13-j}$ for $0\le j\le5$,
where $D_j=N^\top(wX^j)-wX^{j+1}/(j+1)$.
The printed sixth corrections have weighted
moments zero through degree six.
All scalar quadrature tests below are paid by
the original degree-thirteen rule.

The one-overlap case at $X=0$ is already the
single-endpoint theorem. We close the two remaining
cases without any tilted-correction assumption.

## Disjoint clocks already force a contradiction in $Z_8$

Here $BP_7$ spans all eight original coordinates,
so $D_0=0$. If $D_1=0$ as well, the true reversed
C(2) first row has clock zero, yet $0$ is an old
copy and the new sites are disjoint. Hence $G=D_1$
is nonzero. It annihilates $BP_6\subset Z_{12}$,
so on the eight distinct new sites

$$
G_i B(X_i)=\frac{\kappa}{Q_8'(X_i)},\qquad
Q_8(t)=\prod_i(t-X_i),\ \kappa\ne0.
$$

The **five** actual clock pads $G, XG,\ldots,X^4G$
lie in $W_8$ and are independent by full support.
Their annihilator is exactly $BP_2$: the cofactor
kills every polynomial of degree at most six,
and $BP_2$ has dimension three. Hence
$\gamma_6\in Z_8\subseteq BP_2$. On all weighted
sites the true printed sixth correction is now
a polynomial $S=K_6+\gamma_6$ of degree at most
seven. It vanishes at both endpoints, and the
true correction moments through degree five
give $\int_0^1 X^jS=0$ for $0\le j\le5$.
Factor $S=X(X-1)R_5$ and test $R_5$ to obtain
$-\int_0^1 X(1-X)R_5^2=0$. Thus $S=0$,
contrary to the live actual old $\rho_6$.

## Proper one-overlap: use the original head column

Let the unique shared clock be $s\ne0$. Use the
[actual head-column argument](../dirk14-degree-seven-c2-two-anchor-proper-overlap-cap/README.md)
only through its conclusion $Z_9=BP_3$. The first
reverse row is the actual shared head and
$e_s\in W_{12}$; its real tap into the first
off row is nonzero by the true C(2) equations.
Thus $H=(N^\top e_s)_{\rm off}$, extended by
zero at the head, is a nonzero member of
$W_{11}$ after the local unit is removed.
It has full seven-site off support, by the
$BP_5$ cofactor. Its pads give $Z_9=BP_3$;
none of this uses a special form of $\rho_6$.

Consequently $S=K_6+\gamma_6$ has degree at most
eight, vanishes at both endpoints, and is
orthogonal to $P_5$ by true moments. Its old
values show $S\ne0$. The same square argument
as above excludes degree at most seven.
Hence $\gamma_6$ itself has degree eight
and is off-independent of the two known
degree-at-most-seven clock-padded old
directions in $Z_8$. On the seven off
coordinates, the restrictions are therefore

$$
        W_8|_{\rm off}=HP_3,\qquad W_9|_{\rm off}=HP_2,
        \qquad W_{10}|_{\rm off}=HP_1,\qquad W_{11}|_{\rm off}=\mathbb RH .
$$

These follow from actual polynomial constraints
and the matching lower bounds from true pads.
There is no assumption about the value of
$D_2$ at the head, or whether its off multiplier
vanishes.

## An exact causal translation of the actual proper head

Let $\widehat A$ be the lower triangular matrix
obtained by reversing $N^\top$ with its actual
nonzero weight conjugation. On proper new rows
write $h_i=\widehat A_{i,s}$ for the **actual**
tap into the first head, and set $h_s=0$ as an
input vector. Thus off $h$ is a fixed nonzero
multiple of $H/w$. The first two scalar actions
are pure off the head. The other scalar defects
for $j=2,3,4,5$ there are $hT_j$ with
$\deg T_j\le j-2$, by the displayed proper
annihilators and the true $D_j$.
The true marked actions of $X^j h$, $0\le j\le2$,
are $hR_j$ off the head, with $\deg R_j\le j+1$:
this is the transpose of unary closure on
the genuine clock pads of $H$. At the head
the marked actions are zero because its
lower triangular row has only its self
and its mark is zero.

Normalize the first off clock to $1$ by scaling
clock and rows by its nonzero value. Denote the
rescaled head clock still by $s$, necessarily
$s\ne0,1$. Use the rescaled physical head tap
as $h_i$. At the first off row the true two
scalar equations give
$h_1=1/(2(1-s))$, self $1-h_1$, and therefore
$c^2$ correction divided by $h_1$ equal to
$(1-s)(1-3s)/3$. Since that correction has
constant multiplier on all off rows, this is
its exact multiplier throughout the off bank.

Make an **auxiliary** lower triangular reverse
matrix, for the local impossibility calculation
only. Replace the first head clock by $0$ and
its row by zero. For each off row, replace its
old head tap $h_i$ by $(1-s)h_i$ into that origin
and add $s h_i$ to its tap into the first off
clock $1$. That first off donor is already
available in every such row, including its
own self. All other coefficients remain
unchanged. Its action change on a polynomial
$p$ is exactly

$$
            h_i\big((1-s)p(0)+sp(1)-p(s)\big).
$$

The constant and linear actions are unchanged.
For the quadratic the multiplier adds $s-s^2$,
so the **actual** new cubic defect is
$\widetilde h=(1-s)h/3$, nonzero on every
proper row. Its first height is $1/6$.
For the higher scalar primitive degrees the
new differences are fixed multiples of $h$,
so their allowed multiplier degrees are
unchanged. For the marked actions of
$X^j\widetilde h$, $0\le j\le2$, the auxiliary
origin input is zero and the changed tap
to clock $1$ adds just $s h_i\widetilde h_1$,
also an allowed constant multiplier. The
auxiliary head row satisfies all these actions.
This is a literal verification of the auxiliary
local flag, not an assertion of order
preservation under clock replacement.

There was no new site at $X=0$ (the unique
overlap was proper). Thus all these auxiliary
clocks are distinct. The algebraic part of
the [separated fifth calculation](../dirk14-eight-old-diffuse-d2-separated-five-cap/README.md)
applies to exactly these six scalar and
three marked actions. Its nonmonomial case
forces a collision at the fifth proper
row. In its monomial case, converting the
constant rescalings back gives actual
$H_i/w_i=\ell X_i^m$ on the seven proper
coordinates, for $\ell\ne0$ and $1\le m\le3$.
Although the auxiliary origin replaced a
proper original clock, the original head
is a root of $B$ and contributes zero to
the following **original** weighted test:

$$
             0=H^\top B^2
              =\ell\int_0^1 X^m B(X)^2\,dX .
$$

The first equality is from $B^2\in BP_5\subset Z_{11}$.
All old weighted sites are roots of $B$;
the integral equality uses true scalar degree
$m+10\le13$. The integrand is positive apart
from finitely many roots on $(0,1)$, independent
of the signed individual weights. This also
contradicts the monomial case and closes the
proper one-overlap branch.

## Replay

Python 3/SymPy checks the exact split and true
degree arithmetic. The source arguments use
the published preceding transfers at
`167e037e`, `59a50d40`, and `b54bd6d7`.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
