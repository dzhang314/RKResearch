# Fully disjoint new labels cannot complete the all-live real degree-seven 12+8 fold

Use the real twelve-old/eight-new degree-seven decoder fold of the
[original rooted transfer](../dirk14-degree-seven-c2-two-anchor-single-overlap-cap/README.md).
The old square decoder has kernel $F_6$, there are five distinct
literal old pure evaluation copies through rooted size seven including
both endpoints, all old output weight is on those copies, the exact
old clock-padded ranks are $5,6,7$, and the old sixth primitive
defect vanishes at both endpoints but is nonzero at one pure copy.
All eight new **physical** weights are individually nonzero and
all their numerical labels are disjoint from the five old pure
labels. Then no ordinary order-fourteen completion exists,
regardless of numerical multiplicities, signs, or zero pair or
larger family pools. This is a restriction only on that original
12+8 fold. Other old ranks, old/new overlaps, individual zero
new weights and unrestricted width twenty are not ruled out.

Write $X=1-c$, use the old monic hull $B$, and let $Z_m$ be
the original rooted residuals, $W_m=Z_m^\perp$, and $N$ the
actual residual action, as in the cited transfer. It gives

$$
 BP_{m-6}\subset Z_m\ (9\le m\le13),\qquad
 XZ_m,NZ_m\subset Z_{m+1}\ (m\ge8),\qquad
 \gamma_6\in Z_8,\quad \gamma_7\in Z_9.
$$

Here polynomial spaces are evaluated on physical coordinates;
the inclusion is valid even when evaluation is not injective.
The original $Z_8$ contains two independent old lower directions
of degree at most seven before evaluation. The true scalar rule
pays degree thirteen, and the actual printed sixth corrections
$\delta_{6,i}$ have weighted moments zero through degree five.
On old pure copies $\delta_6$ is the original $\rho_6$; on new
rows it is the actual printed $k_6$. The original padded scalar
tests give $D_j=N^\top(wX^j)-wX^{j+1}/(j+1)\in W_{13-j}$
for $0\le j\le5$.

## Four or five numerical new labels: sharp vertical rank

Write $n$ for the number of new numerical labels. In this
section $n=4$ or $5$. Let $\mathcal V$ be the kernel of
pooling original new vectors by numerical label, of dimension
$8-n$. It includes all separate zero-sum directions within
a numerical group, not only differences of a single pair.
$BP_{n-1}$ interpolates every clock-constant vector since
$B$ is nonzero at all the labels, so $W_{n+5}\subseteq\mathcal V$.
The first physical reverse row at clock $s$ has a live
weight and
$(D_1-sD_0)_1=w_1s^2/2\ne0$; no new clock is zero.
Thus $W_{12}\ne0$.

If two adjacent grades in the chain
$W_{12}\subseteq W_{11}\subseteq\cdots\subseteq W_{n+5}$
are equal, their common space is invariant under $X$ and
$N^\top$ by the true pads. It contains $D_0,D_1$
and is orthogonal to constants. The
[rightmost-pivot scalar compression](../dirk14-causal-linear-scalar-compression/README.md)
then contradicts the original positive $B^2$ weight moment.
This compression is only a projection of the two true
scalar equations and does **not** assume the annihilator
of a partial triple block is a product algebra or imposes
equality of physical stage profiles. The section reconstructs
discarded forward coordinates from earlier same-clock
coordinates, preserves constants by the actual zero-sum
constraints, and has at least one live reduced weight by
$\sum_{\rm new}w_iB(X_i)^2=\int_0^1 B(X)^2\,dX>0$.

The chain therefore has strictly growing dimensions
$1,2,\ldots,8-n$ and $W_{n+5}=\mathcal V$.
Also $N^\top\mathcal V$ cannot be contained in
$\mathcal V$ by the same scalar compression, so
there exists $H\in N^\top\mathcal V\subset W_{n+4}$
whose numerical pooled projection is nonzero.

For $n=5$, $W_{10}=\mathcal V$, and the new direction
gives $\dim W_9\ge4$. Since $BP_3$ is injective on
these five numerical labels, $Z_9=BP_3$ and
$W_9=\mathcal V+\mathbb RH$. For $n=4$,
$W_9=\mathcal V$ already gives $Z_9=BP_3$.
Then the actual printed sixth correction coincides at
every weighted site with $S=K_6+\gamma_6$, a polynomial
of degree at most eight with both old endpoint zeros.
If its degree were at most seven, factor
$S=X(X-1)R_5$. The actual weighted moments for
$\delta_6$ through degree five give $\int SR_5=0$
by scalar exactness. The real square
$-\int X(1-X)R_5^2$ forces $S=0$, contrary to the
live old value. Thus $\gamma_6$ has degree eight and
is independent of the two lower old directions in
$Z_8$; all three lie in $BP_3$, and four distinct
off-$B$ coordinates preserve their independence.
Consequently $W_8=\mathcal V+\mathbb RH$ in this case.
Neither case assumes that every numerical component
of $H$ is nonzero.

## Literal last-copy vertical input for any group size

Reverse the physical new chronology and all its coordinates.
Write $M=N^\top$ in that chronology and
$A=\operatorname{diag}(w)^{-1}M\operatorname{diag}(w)$,
lower triangular. Every individual weight is live, including
any last copy used here. For a repeated numerical group
$q$, let $\ell(q)$ denote its **last actual reverse
physical copy**, and $\overline w_q$ its original total
weight. On all eight actual reverse inputs define

$$
 u_q=\mathbf1_q-\frac{\overline w_q}{w_{\ell(q)}}e_{\ell(q)} .
$$

The vector $w u_q$ is supported on the physical copies
of $q$ with zero sum:
$\sum_{i\in q}w_i(u_q)_i=\overline w_q-\overline w_q=0$.
It therefore lies in $\mathcal V$ even if the group has
three, four, or more copies. Before its last copy the
input $u_q$ is literally the numerical indicator on
every **available** donor, regardless of how many earlier
copies exist. If its full pool is zero it is the
numerical indicator on **all** copies even after the last.
For a singleton set no such input and make no retap
from its column.

Since $M(wu_q)\in W_{n+4}$, that true vector is
$\alpha_q H$ modulo $\mathcal V$ for a real
constant $\alpha_q$. On an original singleton it gives
$A u_q=\alpha_q H_i/w_i$; on a group it gives the
original weighted sum $\alpha_q\overline H_y$.
The true original scalar actions through degree four
are $wAp=wJp+HK(p)+V(p)$ for $p\in P_4$,
$V(p)\in\mathcal V$, where $K(t^j)=0$ for $j\le3$
and $K(t^4)$ is constant. In the four-site case
$K(t^4)$ is zero as well. No higher $h$ marked law is used.

Make a virtual scalar row at every original singleton
and at the last original copy of every repeated
group having nonzero pool. In the latter case
take the exact weighted average of **all** its
physical rows on numerical donor labels, dividing
by the live pool. In either convention the available
weighted-copy donors are no later than the row's
last original copy. The new scalar action is
$Jp+g K(p)$ with $g=\overline H_y/\overline w_y$,
possibly zero, and the actual averaged effective
tap to $u_q$ is $\alpha_q g$.
A group with zero pool contributes no separate
virtual row. Its total scalar tap at every virtual
row is exactly its effective tap $\alpha_q g$,
by the numerical-indicator identity on all copies.
This is not deletion of its individual original
physical profiles or marked values.

There are at least two nonzero-pool labels to process:
if there are none the positive degree-ten polynomial
$B^2$ vanishes at all weighted numerical sites, and
if just one $y$ then $B^2(X-y)^2$ does so with degree
twelve. This contradicts the original signed scalar
rule. Normalize the first processed proper label
to $1$ and use the actual last-copy chronology
for the virtual rows. At each virtual row:
subtract $\alpha_q g$ from the total numerical
tap to each repeated label $q$, and add $c_0g,c_1g$
to a single auxiliary zero origin and the first
proper label, respectively, where
$c_1=\sum_q\alpha_q q$, $c_0=\sum_q\alpha_q-c_1$
in the normalized units. If a repeated donor's
last physical copy has not occurred, the total
tap is exactly the effective one, so none is left.
If its pool is zero the same remains true
forever. Otherwise its last copy has occurred and
its virtual row is available, including its own
self. A singleton donor is already available
because the original raw matrix was lower triangular.
Thus the result is actually lower triangular,
not a fit in which late unavailable clocks are used.

The scalar-action change is $g\Xi(p)$, with
$\Xi(p)=c_0p(0)+c_1p(1)-\sum_q\alpha_qp(q)$.
It kills the constant and linear polynomials.
The true auxiliary first proper row is therefore
the origin/self trapezoid, with cubic height $1/6$.
As the original cubic primitive was pure, this
height is $\sigma g_1$ for $\sigma=\Xi(t^2)\ne0$.
Let $\widetilde h=\sigma g$ and
$\mathcal K=(K+\Xi)/\sigma$. On all virtual
rows the actual scalar first five laws become
$A^\circ p=Jp+\widetilde h\mathcal K(p)$:
$\mathcal K(1)=\mathcal K(t)=0$,
$\mathcal K(t^2)=1$, and its cubic and quartic
multipliers are constant, with actual
first-row values $3/2,9/5$.

At the second proper label $r$ the donor hull
$C_3=t(t-1)(t-r)$ and its multiple $t C_3$
are both paid scalar inputs and vanish on
all actual auxiliary donors. Hence, with
$h=\widetilde h_r$ (allowed to be zero), the
two equations are
$JC_3(r)+h(1/2-r)=0$ and
$J(tC_3)(r)+h(3/10-r/2)=0$.
Their undivided difference after canceling $h$ is

$$
 (1/2-r)J(tC_3)(r)-(3/10-r/2)JC_3(r)
   = r^3(r-1)^3/20\ne0 .
$$

Both clock factors are live by actual disjointness
and normalization. This closes every four- or
five-label multiplicity, with arbitrary pooled
$H$ support and zero family pools.

## At most three numerical new labels: actual scalar weights and correction aggregates

For at most two numerical new labels there are
at most seven potential weighted labels total,
including old endpoints $0,1$. The polynomial

$$
 X(1-X)\prod_{\substack{y\ {\rm potential\ label}\\y\ne0,1}}(X-y)^2
$$

has degree at most twelve, vanishes at every weighted
stage and has strictly positive integral on $[0,1]$.
The actual scalar rule contradicts this independently
of any signed or canceling duplicate masses.

For exactly three new labels there are exactly eight
potential labels, including $0,1$ and six others.
For each nonendpoint label $y$, the individual
cardinal-square test

$$
 P_y(X)=X(1-X)
       \prod_{\substack{z\ {\rm potential\ label}\\z\ne0,1,y}}(X-z)^2
$$

has degree twelve and positive integral. At all
labels except $y$ it vanishes, and $P_y(y)\ne0$
by distinctness. Thus the actual numerical pool
$\overline b_y$ satisfies
$\overline b_y P_y(y)=\int_0^1P_y(X)\,dX>0$,
so it is nonzero. This holds even with signed
duplicate physical masses (and does not need
$y$ to lie within the integration interval).
At an old pure $y$ the pool is exactly its
original individual old weight because of the
old-only weight support and new disjointness.

At each numerical label form **one aggregate**
$C_y=\sum_{i:X_i=y} b_i\delta_{6,i}$.
No equality of the individual printed new
corrections is assumed, and we do not divide
by their pool. The genuine correction moments
group literally as $\sum_y y^j C_y=0$ for
$j=0,\ldots,5$. The two endpoint aggregates
are zero by their original actual old values,
since no new stage intersects them. The remaining
six numbers $C_y$ therefore vanish by the
degree-five Vandermonde on the six distinct
nonendpoint labels. At an old pure nonendpoint
with nonzero $\rho_6$, however,
$C_y=\overline b_y\rho_6(y)\ne0$.
This contradiction completes the sparse case.

## Coverage by the number of new numerical labels

| Number | Possible patterns and exact scope |
| --- | --- |
| 8 | Eight distinct; disjoint case of the [zero/one overlap theorem](../dirk14-degree-seven-c2-two-anchor-zero-one-overlap-general-cap/README.md). |
| 7 | One double and six singleton labels; [nonzero pool](../dirk14-degree-seven-c2-one-disjoint-repeat-frame/README.md) and [zero pool](../dirk14-degree-seven-c2-one-disjoint-repeat-zero-pool/README.md). |
| 6 | One triple and five singleton labels via [single higher multiplicity](../dirk14-degree-seven-c2-single-multiple-group-cap/README.md), or two doubles and four singleton labels via the [two-pair cap](../dirk14-degree-seven-c2-two-disjoint-pairs-cap/README.md). |
| 5 | All partitions by the last-copy retap above, including $(3,2,1,1,1)$; the [three-pair proof](../dirk14-degree-seven-c2-three-disjoint-pairs-cap/README.md) is one specialization. |
| 4 | All partitions by the last-copy retap above; the [four-pair proof](../dirk14-degree-seven-c2-four-disjoint-pairs-cap/README.md) is one specialization. |
| 1–3 | All partitions by the original scalar and correction-aggregate tests above. |

## Replay

Python 3/SymPy checks the group-input identities including
a several-copy family, the exact undivided scalar factor,
and the degree and partition ledgers. The general causal
linear compression input is public `0c0bec3f`; prior
specializations are already public through `1668d8cd`.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
