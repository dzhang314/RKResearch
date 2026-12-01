# Literal polar D2 copies can have unequal heights in two repeated groups

This is a positive **partial** seven-reverse-row construction,
not a real order-fourteen tableau. It uses the actual scalar
and two-origin-transfer flag of the
[five-row origin-return construction](../dirk14-eight-old-diffuse-d2-origin-return-prefix/README.md).
It shows that a genuine proper-repeat direction can coexist
with a genuine origin-repeat direction even though the
first five numerical donors and the actual flag are fixed.
No degree-13 scalar attachment, complete old/late restore
or additional ordinary order is claimed for this fixture.

In normalized weighted reverse coordinates write $h=H/w$,
$H=D_2$. The six true scalar reads are
$\widehat A X^j=X^{j+1}/(j+1)+hT_j(X)$,
$0\le j\le5$, and the three actual marks are
$\widehat A(X^j h)=hR_j(X)$, $0\le j\le2$,
with the degree bounds in the pinned predecessor.
The physical row order built here is

$$
         0,\ 1,\ r,\ 0,\ z,\ z,\ 0,\qquad
         r=(3\pm\sqrt5)/2,\quad z=1+r .
$$

The predecessor specializes here to heights
$0,1/6,-1/6,1,h_z$, $h_z=r/3-1/2\ne0$,
on the first five physical rows. Its original third
clock is $z=-r(r+1)/(r^2-4r+1)=1+r$, since
$r^2-4r+1=-r$ in either real embedding.
The two distinct proper interior clocks $1,r$
have sum $z$ and product $z^2/5$.
Thus they form the true degree-five Lobatto
primitive contacts for the endpoint $z$.

Let $C_4=t(t-1)(t-r)(t-z)$, and $P_1,P_2$ be
the degree-at-most-three interpolation of the
actual values of $Xh,X^2h$ at the four distinct
donor labels. Their values are single-valued
there even though there are two earlier origins:
the clock factor annihilates both origin heights.
The pure oriented primitives at $z$ of
$C_4,tC_4,P_1,P_2$ all vanish. For the last
two, the exact Lobatto weights are $5z/12$
at the interiors and $z/12$ at the endpoint.
With the opposite interior heights, this gives
$J(P_2-z P_1)(z)=0$; also
$J P_1(z)=0$ by $6z h_z=5(r-1)$.

Choose the next physical $z$ height to be
$-h_z$. Use scalar cardinals through $P_3$
on the four **earlier** numerical donors,
and keep the new self tap zero. The pooled
scalar taps are uniquely defined; the vanished
primitives of $C_4,tC_4$ and their actual zero
defect coefficients at the old live $z$ make
scalar degrees four and five hold as well.
The marks $Xh,X^2h$ use the earlier donor
polynomials $P_1,P_2$ (not the new self's
height) and their primitive parts vanish.
Their actual coefficients therefore still
give the new height times $R_1,R_2$. Adjust
the split between the two earlier origin taps
to pay the first mark $\widehat A h$; this
does not change scalars or either of these two
marked actions.

Finally take one more origin, of height $-1$,
whose physical row is the negative of the
first live origin-return row, padded by zero
taps. Its scalar primitive at origin is zero
and all scalar/marked actions scale by its
declared new height. So with equal nonzero
weights within the origin group and within the
$z$ group, their physical $H=w h$ sums are
zero: $0+1-1$ and $h_z-h_z$. This is a true
signed-height cancellation, not a projection
that identifies the unequal heights as one
stage profile. These weight statements only
refer to the two repeated groups; they are not
a full scalar rule.

The exact replay checks all nine claimed
actions on each physical row in **both**
real embeddings of $\mathbb Q(\sqrt5)$.
The positive fixture is distinct from any
condition on its next separated row.

## Replay

Run python3 -B replay.py with SymPy, compare
expected.txt and run sha256sum -c SHA256SUMS.
The earlier exact causal.py is pinned separately.
