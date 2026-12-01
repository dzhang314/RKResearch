# Shared labels with four through six off labels in the real 12+8 decoder fold

Use the real degree-seven twelve-old/eight-new decoder fold of the
[original rooted transfer](../dirk14-degree-seven-c2-two-anchor-single-overlap-cap/README.md).
The old twelve-stage bank has a square decoder with kernel $F_6$,
five distinct literal pure evaluation copies through size seven
including both endpoints, all old weights on those copies, old
clock-padded ranks $5,6,7$, and an actual old sixth primitive defect
zero at both endpoints but live at some pure copy. All eight new
**individual physical weights** are nonzero. Numerical new labels,
including ones shared with the old pure copies, may repeat with
arbitrary signed or zero pools. In these hypotheses there is no
ordinary order-fourteen completion with four, five or six
numerical new labels **off** the five pure old sites. The three-off
case for the certified non-tilted old bank is a separate corollary
below. No unrestricted width-twenty or individual-zero exclusion
is asserted.

Write $X=1-c$, $B$ for the five-copy old hull and $n$ for the number
of numerical new off labels. The true rooted residuals $Z_m$, their
annihilators $W_m$ and the actual new residual action $N$ satisfy

$$
 BP_{m-6}\subset Z_m\ (9\le m\le13),\qquad
 X Z_m,N Z_m\subset Z_{m+1}\ (m\ge8),\qquad
 \gamma_6\in Z_8,\quad \gamma_7\in Z_9 .
$$

The actual $Z_8$ contains the two independent old lower polynomials
of degree at most seven. The true scalar rule pays degree thirteen.
The original sixth-print moments vanish for exponents
$0,\ldots,6$, including the true extra six-leaf moment. The
original weighted $D_j=N^\top(wX^j)-wX^{j+1}/(j+1)$ belong to
$W_{13-j}$ for $0\le j\le5$.

## Four or five off labels: masked ranks and a true scalar collapse

Let $\mathcal L$ consist of vectors with zero numerical pooled
sum at each off label, but no constraint on any shared block.
This has dimension $8-n$. Vandermonde on the off labels,
where $B$ is live, gives $W_{n+5}\subseteq\mathcal L$.
In reverse physical chronology write $M=N^\top$,
$A=\operatorname{diag}(w)^{-1}M\operatorname{diag}(w)$.

No $X,M$-invariant $L\subseteq\mathcal L$ containing
$D_0,D_1,D_2$ is possible. Indeed the
[rightmost-pivot scalar section](../dirk14-causal-linear-scalar-compression/README.md)
works on the same-clock constraint blocks by the spectral
projectors of $X$, and has $XE=EX'$, $NE=EN'$ with $N'$
lower triangular in forward order. It need not
preserve the bare constant on a shared block.
But $B(X)^2\mathbf1\in L^\perp$ since $B$ is zero on
every shared clock and $B(X)^2$ is constant on each
off block. Hence this **exact** vector is reconstructed
from the retained $B(X')^2\mathbf1$. The reduced
weights $w'=E^\top w$ thus have positive
$(w')^\top B(X')^2\mathbf1=\int_0^1B(X)^2\,dX$,
using the original scalar rule and old weight support.
At least one off-clock reduced weight is live.
Projection gives $D_j'=E^\top D_j=0$ for $j=0,1,2$
by the actual intertwiners (no constant preservation
is needed in this equation). The first live reduced
reverse row of **nonzero** clock $x$ has only
zero-clock live predecessors, even if some earlier
weights cancel. The true $D_1'=0$ and $D_2'=0$
would make its self both $x/2$ and $x/3$.
This is a scalar contradiction only; no product
closure is assumed for arbitrary triple blocks.

If $W_{12}\ne0$, put $\mathcal U=\mathbb R^8$.
The grade chain from $W_{12}$ to $W_{n+5}$ grows
strictly by the plateau test (any equal adjacent
space contains $D_2$ as well as $D_0,D_1$ and is
$X,M$-invariant). Its length is $8-n$, so
$W_{n+5}=\mathcal L$. If $W_{12}=0$, then
$D_0=D_1=0$ and the first literal physical reverse
row must be a genuine zero origin. In particular
there must be an actual shared origin for this case.
Let $\mathcal U$ be the hyperplane zero on **that
first physical coordinate only**. It is invariant
under $X,M$, and all $D_j$ are in it by the zero
row. At the first nonzero actual clock $x$ the
true $D_1=0$ fixes its self to $x/2$, and hence
$D_2$ is live there even if several zero-clock
physical copies already appeared.
Put $W_j^*=W_j\cap\mathcal U$,
$\mathcal L^*=\mathcal L\cap\mathcal U$.
The chain from $W_{11}^*$ to $W_{n+5}^*$
now grows strictly from this live axis and has
length $7-n=\dim\mathcal L^*$, so again
$W_{n+5}^*=\mathcal L^*$.
Use the same starred notation in the whole-space
case. No later shared-zero coordinate was masked
in defining this grading.

By the same scalar compression,
$M\mathcal L^*\not\subseteq\mathcal L^*$.
Take $H\in M\mathcal L^*\subseteq W_{n+4}^*$
with nonzero off pooled projection.
For $n=4$, $W_9^*=\mathcal L^*$, and for $n=5$,
the extra $H$ and the upper rank bound from
$BP_3$ give $W_9^*=\mathcal L^*+\mathbb RH$.
In either case $W_9^*=\operatorname{Ann}_{\mathcal U}(BP_3)$,
since its dimension is $\dim\mathcal U-4$.
So the projection of the true $\gamma_6$ onto
$\mathcal U$ belongs to $BP_3$, with no independent
local value at a shared **nonzero** label.
Only the first actual origin, when masked, may
have an exceptional printed correction.

Thus $S=K_6+\gamma_6^{\rm poly}$ of degree at most
eight agrees with the actual sixth prints on the
weighted sites except that possible first origin.
It has the literal old endpoint zeros and a live
old value. If $\deg S\le7$, factor $S=X(X-1)R_5$
and use the actual printed test against $X R_5$.
This has degree at most six and kills the origin
exception; the true scalar rule turns it into
$-\int_0^1 X^2(1-X)R_5^2=0$, contradicting the
live old value. Thus $\gamma_6^{\rm poly}$ has
degree eight, independent of the old two lower
directions by injectivity of $BP_3$ at $n\ge4$
off labels. Comparing the resulting upper
bound on $W_8^*$ with the $H$ pads gives
$W_8^*=\mathcal L^*+HP_{n-4}$.
No coordinatewise support assumption on $H$
is made.

At off singleton rows, or after averaging
all physical rows of an off family with live
pool, the true scalar action through degree four
is $Jp+gK(p)$ where $g=H_i/w_i$ or
$g=\overline H_y/\overline w_y$ respectively.
Here $K(t^j)=0$ for $j\le3$ and $K(t^4)$
is constant, zero too when $n=4$.
This comes from the exact $D_j\in W_{13-j}^*$
and the off pooling of $\mathcal L^*$.

For each **nonzero shared** label $q$, use the
ordinary indicator $u_q=\mathbf1_q$ on all its
copies. Its weighted vector belongs to
$\mathcal L^*$, including in the hyperplane
case since only a zero coordinate was masked.
Thus its entire original numerical tap on
an averaged off row is $\alpha_q g$ for a
fixed $\alpha_q$, because $M(wu_q)\in
W_{n+4}^*=\mathcal L^*+\mathbb RH$.
At every repeated **off** label use the genuine
last-copy indicator
$u_q=\mathbf1_q-(\overline w_q/w_\ell)e_\ell$
with $\ell$ the last physical reverse copy.
Its weighted vector has zero label sum, so
it has a true effective tap $\alpha_qg$ by
the same grade. Before $\ell$ that is the
whole numerical tap on available donors;
if $\overline w_q=0$ it remains the whole
tap forever. At shared zero labels simply
keep the total numerical donor tap into the
auxiliary zero origin. No shared group pool
is used as a divisor.

There are at least two nonzero **off** scalar
pools, by the positive degree-ten $B^2$ or
degree-twelve $B^2(X-y)^2$ test if there were
respectively none or only one at $y$.
Give each of these live-pool off rows its
actual last-copy chronology (a singleton
uses its own row). After normalizing the
first such row to clock $1$, remove the
effective tap from each nonzero shared or
repeated off source and put $c_0g,c_1g$ into
origin and clock $1$, where
$c_1=\sum_q\alpha_q q$ and
$c_0=\sum_q\alpha_q-c_1$.
A shared nonzero source leaves no remaining
tap. The same is true at a zero-pool or
not-yet-returned off label by its indicator
identity. Other off donors have already
completed their actual last copy, including
a virtual row's self. The result is thus a
causal auxiliary scalar array. This does
not identify original higher rooted profiles.

The change is $g\Xi(p)$ with
$\Xi(p)=c_0p(0)+c_1p(1)-\sum_q\alpha_qp(q)$.
It kills $1,t$, so the actual first auxiliary
proper row is a trapezoid. Its cubic height
$1/6=\sigma g_1$ makes $\sigma=\Xi(t^2)\ne0$.
With new height $\widetilde h=\sigma g$, the
new scalar laws have $\mathcal K(t^2)=1$
and constant $\mathcal K(t^3)=3/2$,
$\mathcal K(t^4)=9/5$ by that first true row.
The second distinct nonzero proper $r$
must kill both $C_3=t(t-1)(t-r)$ and $tC_3$
on its actual donors. The induced two true
equations eliminate that row's height without
division and give the literal nonzero residual

$$
 (1/2-r)J(tC_3)(r)-(3/10-r/2)JC_3(r)
   =r^3(r-1)^3/20.
$$

This uses no sign, slope, or later-height
guard besides the actual distinct nonzero
clocks. It closes $n=4,5$ for every number
and multiplicity of shared labels.

## Six off labels: exact physical multiplicity dispatch

With eight physical new slots and six off labels
there are at most two shared physical copies.

- With none, the [complete disjoint theorem](../dirk14-degree-seven-c2-fully-disjoint-all-live-cap/README.md)
  covers the only possible multiplicities.
- With one shared numerical label, either it is
  doubled and the six off labels are singletons,
  or it is a singleton with one off pair. The two
  placements with shared nonzero label are proved
  in the [six-off nonzero overlap theorem](../dirk14-degree-seven-c2-one-nonzero-overlap-six-off-cap/README.md);
  if the shared label is zero, the
  [unique shared origin proof](../dirk14-degree-seven-c2-unique-shared-origin-cap/README.md)
  handles all pools with the first-physical-zero
  hyperplane. Their two genuine marked laws, unlike
  the scalar clause above, are part of those proofs.
- With two shared numerical labels there is one
  copy each and every off label is a singleton,
  so all eight new physical labels are distinct.
  This is precisely the [distinct two-overlap theorem](../dirk14-degree-seven-c2-two-anchor-two-through-four-overlap-cap/README.md).

No selection of overlaps by chronology or their
sign is required in this finite dispatch.

## Separate three-off corollary for the non-tilted Jacobi old bank

If there are **three** off labels, the union of the
old pure sites and new numerical labels has exactly
eight labels, including $0,1$. Let $L_6$ be the
monic six-nonendpoint hull. The original signed
degree-thirteen scalar rule pays
$X(1-X)L_6 p$ for $p\in P_5$, of degree at most
thirteen. Each such polynomial is zero at every
potential numerical weighted site, including any
zero or signed duplicate pool, so its integral is
zero. Thus $L_6$ is the unique monic degree-six
polynomial orthogonal to $P_5$ for the strictly
positive interior weight $X(1-X)$. Uniqueness
follows by testing the degree-five difference of
two monic candidates against itself. It is the
monic normalization of the shifted $P_6^{(1,1)}$.

For the certified
[non-tilted old bank](../dirk14-degree-seven-c2-two-anchor-nontilt-old-fixture/README.md),
the actual sixth correction at each pure old
copy is $\rho_6=\lambda\Lambda(X)$ with
$\Lambda=X(X-1)P_6^{(1,1)}(2X-1)$ and a live
original old proper value. But every old pure
label is now an actual root of $\Lambda$.
This contradicts that live published old print.
This three-off claim relies on the specific
old Jacobi contact; it is **not** a no-go for
a changed old correction that does not have it.

Together with the positive degree-at-most-twelve
entire nonendpoint-hull-square test for $n\le2$,
the preceding general $n=4,5,6$ theorem, and the
[disjoint](../dirk14-degree-seven-c2-fully-disjoint-all-live-cap/README.md)
and [distinct sole overlap](../dirk14-degree-seven-c2-two-anchor-zero-one-overlap-general-cap/README.md)
cases for $n=7,8$, this excludes **every all-live new
attachment of the published non-tilted old bank**.
For $n\ge7$ a shared label is necessarily the sole
repeat-free overlap. Individual zero new weights
and changed old banks outside the stated hypotheses
are not resolved by this corollary.

## Replay

Python 3/SymPy checks the exact scalar residual, split
last-copy/shared indicator algebra, grade counts, and
the true shifted Jacobi orthogonality. Public prerequisites
are the causal compression at `0c0bec3f`,
the six-off overlap results through `925cd88d`,
and the old non-tilted certificate at `e8a08859`.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
