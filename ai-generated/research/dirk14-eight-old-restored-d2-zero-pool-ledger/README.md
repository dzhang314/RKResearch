# Zero-pooled true D2 in the restored 8+12 frame: exact reductions

The [nonzero-pooled diffuse exclusion](../dirk14-eight-old-diffuse-d2-complete-cap/README.md)
does not concern the case where true $H=D_2$ sums to zero
inside every proper off group. This packet records the
reductions in that complementary case. It does not assert
a complete exclusion for zero-pooled nonlocal directions
or a new lower bound for general DIRK14.

## The true zero defect is already impossible

In fact this part does not require the old decoder,
restore, $D_0=0$, or individually live weights.
Let $N$ be any actual real lower triangular block, and let
$D_j=N^\top(wX^j)-wX^{j+1}/(j+1)$ in literal coordinates.
If some weighted coordinate has $w_iX_i\ne0$, the original
two identities $D_1=D_2=0$ cannot both hold.

Choose the latest such coordinate $i$ in forward chronology
(equivalently the earliest in the reversed transpose).
All later summands have $w_jX_j^k=0$ for $k=1,2$,
whether their zero is in the clock or in the weight.
Thus the two identities would force $N_{ii}=X_i/2$ and
$N_{ii}=X_i/3$, respectively. Equivalently, at that
coordinate $X_i D_{1,i}-D_{2,i}=-w_i X_i^3/6\ne0$.
This never changes or drops a physical matrix row.
The restored frame has live weights at its two nonzero
old overlaps, so it meets the nontriviality hypothesis.
In particular $D_1=0$ forces $H\ne0$ there.

## At most four genuinely vertical off groups

Now keep the real [restored rank-four frame](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md):
three distinct old-copy labels $1,a,b$ with $a,b\ne0$,
one actual late occurrence at $a$ and at $b$, none at $1$,
twelve individually live late weights, literal restore,
true $D_0=D_1=0$, and ordinary order fourteen for applying
the stated grades. Call all ten other physical rows off.
Their pooled defect sums are assumed zero at every off
numerical clock; no assumption on pooled **scalar weights**
is made. The first physical reverse row has $X=0$
and zero diagonal from $D_0,D_1$, hence $H=0$ there.

Let $\ell$ be the number of off numerical groups with at
least one nonzero physical $H$ entry, $r_{\mathrm{off}}$
the total number of distinct off numerical groups, and
$\eta=1$ if the origin group carries such an $H$ entry,
otherwise $\eta=0$. Every counted nonzero group needs at
least two actual nonzero $H$ entries to cancel its sum.
A counted origin group thus has at least three rows,
including the original zero-height origin. Counting the
initial group representatives and the additional actual
rows gives

$$
  10\ \ge\ r_{\rm off}+\ell+\eta\
      \ge\ (\ell+1-\eta)+\ell+\eta=2\ell+1 .
$$

Consequently $\ell\le4$. The total number $m_H$ of
different numerical labels carrying nonzero $H$, including
the at most two old-overlap entries, lies between one and
six. When $\ell=0$, either $H$ is on both overlap axes
(the separate local-D2 cap applies) or on just one; the
zero case was ruled out above. This step does not conflate
signed defects with (possibly zero) pooled scalar masses.

## Consequences of the grade-eight rank

Say a vector is pure if all its grouped sums at off sites
are zero; arbitrary entries at the two overlaps are allowed.
Thus $H$ and all its clock pads are pure, and
$HP_3\subseteq W_8$ has dimension $\min(m_H,4)$ by distinct
evaluation on the physical support. If some $V\in W_j$
for $8\le j\le11$ is not pure, its nonzero grouped $BV$
projection has at least $j-2$ distinct supporting sites,
by the actual $BP_{j-4}$ tests and Vandermonde.
The $j-7$ pads $V,XV,\ldots,X^{j-8}V$ are all in $W_8$
and independent modulo pure vectors. Since the genuine
restored $W_8$ has dimension four, there can be no such $V$
if $\min(m_H,4)+(j-7)>4$. Equivalently:

| Actual grade | Entire space is pure if |
| --- | --- |
| $W_{11}$ | $m_H\ge1$ |
| $W_{10}$ | $m_H\ge2$ |
| $W_9$ | $m_H\ge3$ |
| $W_8$ | $m_H\ge4$ |

For $m_H\ge5$ one also has the exact
$W_8=HP_3,\ W_9=HP_2,\ W_{10}=HP_1,\ W_{11}=HP_0$:
a higher-degree element at a smaller grade would, on
padded inclusion into $W_8$, make a fourth-degree
polynomial agree with a cubic at the five distinct actual
support labels. For $m_H=4$, only the equality at $W_8$
follows without further analysis. In that case $W_8$
localizes to one line at each of four numerical support
groups, by cardinal interpolation of $HP_3$.
At a row with $H_i=0$, every vector in $W_8$ is then zero
in that coordinate. This distinction is relevant for the
remaining signed repeat cases.

## Replay

Run python3 -B replay.py (SymPy), compare expected.txt,
and run sha256sum -c SHA256SUMS. The checked arithmetic
is only the self conflict, the finite count and the rank
inequalities; the original necessary grades and graph
implications are stated explicitly above.
