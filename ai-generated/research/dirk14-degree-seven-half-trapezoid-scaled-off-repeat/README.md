# A nonflat repeated-off reverse prefix with a live numerical pool

This is a different physical overlap pattern for the real
scaled half-trapezoid 12+8 architecture. The exact old bank
and twelve numerical scalar labels of the
[scaled-Jacobi proper-overlap fixture](../dirk14-degree-seven-half-trapezoid-scaled-jacobi-overlap/README.md)
are unchanged. But the previously shared old label is
now **old-only**, and a proper new off label occurs
twice in genuinely different physical rows. The first
four reverse rows are

$$
                   0,\qquad q=1/7,\qquad r=3/7,\qquad q .
$$

This is a positive scalar attachment and four-row reverse
prefix with actual pooled marked reads. It is not a full
tableau, an order claim, or a statement about all placements
of the repeat.

Let $B$ be the old reflected hull and $Q_6$ the six
distinct proper off-label hull. Keep the 12 numerical
cardinal masses and their degree-thirteen moments. There
is no new copy at the old numerical $1$; its original
mass is restored entirely to its actual old stage. Split
the live scalar mass $W_q$ at $q$ equally between the two
new physical copies, with nonzero individual weights
$w_a,w_b$, $w_a+w_b=W_q$. Define the proper group cofactor
$\theta_y=1/(B(y)Q_6'(y))$. Both $\theta_q,\theta_r$ are live.

## The true second physical copy and its independent diagonal

Use the weighted reverse matrix $\widehat A$ in actual reverse
chronology, and raw transpose
$M=\operatorname{diag}(\mathbf w)\widehat A\operatorname{diag}(\mathbf w)^{-1}$.
Its first row is the actual origin with zero self. The first
$q$ row is the literal trapezoid. The intervening $r$ row is
the original pure $P_2$ rule on $0,q,r$. It reads the first,
not the later, physical $q$.
Put $H=w_a q^3/6$ and prescribe the local raw second
defect $\mathbf H=H(\mathbf e_a-\mathbf e_b)$, so the
first and second copies must have actual scalar quadratic
errors $H/w_a$ and $-H/w_b$. The intervening proper
row's original squared input is pure.

The returned $q$ row has the three distinct scalar
donors $0,q,r$, with the actual two $q$ columns still
separate. Its scalar aggregate is the unique solve on
$1,X,X^2$ with outputs $q,q^2/2,q^3/3-H/w_b$.
The $r$ tap is nonzero in this fixture. The aggregate
$q$ coefficient $\bar a$ is fixed, but the new physical
self $d$ and the first-$q$ tap $\bar a-d$ are not
identified. Their actual contribution to the pooled
$M\mathbf H$ component at $q$ is

$$
 H\big(q/2+(w_b/w_a)(\bar a-d)-d\big).
$$

The coefficient of $d$ is $-H W_q/w_a\ne0$.
The genuine $M\mathbf H$ component at $r$ is
$w_r\widehat A_{ra}H/w_a$, nonzero. Use its
ratio to $\theta_r$ to prescribe the actual common
cofactor at $q$, and solve the above equation for
the real literal self. This does not alter the
three scalar moments of the returned row.

The pooled true cubic defect at $q$ is also paid.
Indeed the cubic input on the two copies is determined
by the vanishing physical hull $X(X-q)(X-r)$ on
the available donors. Summing the two actual outputs,
including their distinct quadratic contributions,
gives exactly

$$
 \overline{D_{3,q}}=W_q q^3(q-2r)/12 .
$$

The first $r$ output is $w_r r^3(r-2q)/12$.
Let $\Lambda_y=\int X B(X)Q_6(X)/(X-y)\,dX$ be the
true cardinal numerator. Their actual ratio to the
available cofactor matches by the already certified
symmetric affine gate
$(q^2-qr+r^2)\mu_1-qr(q+r)\mu_0=0$, since the
unweighted ratio uses $W_y/\theta_y=\Lambda_y/y$.
Here $\mu_j$ are the two moments for the hull of
the four other proper off sites from the predecessor.
No assumption about future actual rows was used.

The two new $q$ stages have opposite nonzero raw
second defects, unequal actual quadratic primitive
outputs, and independently live physical weights.
They are not a numerical stage alias. The replay
checks original scalar moments through degree thirteen
and each actual raw and pooled feature described
above. The four other physical reverse rows remain
unconstructed in this packet.

## Replay

Requires Python, SymPy, python-flint, the pinned
proper-overlap fixture and its two upstream old banks.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
