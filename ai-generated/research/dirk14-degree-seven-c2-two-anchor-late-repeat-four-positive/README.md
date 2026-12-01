# Four actual reverse rows for a moving disjoint repeated late clock

This is a new **partial** real 12-old/8-new fold construction.
It is not a 20-stage order-fourteen method, and no new stage
bound is claimed. Retain the published non-tilted old bank,
but change the entire prospective late scalar geometry from
the earlier
[three-reverse-row fixture](../dirk14-degree-seven-c2-two-anchor-late-repeat-three/README.md).
The first **four** original physical reverse rows now satisfy
the actual low scalar, vertical and cofactor-mark gates.
The remaining four reverse rows and total ordinary order
are not certified.

Let $X=1-c$, $B$ be the monic hull of the five original old
pure copies, and use the original printed upper corrections
of the [non-tilted old bank](../dirk14-degree-seven-c2-two-anchor-nontilt-old-fixture/README.md).
The seven distinct numerical new sites are disjoint from all old
pure sites. There is one genuinely split physical repeat, with
reverse initial chronology

$$
       s=t/2,\qquad t,\qquad s=t/2,\qquad x=6t/7,
       \qquad 327/1000<t<329/1000.
$$

All six singleton weights are nonzero, the $t$ weight is
positive, and the $x$ weight is negative. The true pooled
weight at $s$ is negative and nonzero. Split it into the
actual two individually nonzero weights $1$ and $b=\overline
w_s-1$. The two copies are separated by the actual stage $t$.
The exact first-off and fourth self coefficients are zero;
these are genuine ordinary DIRK rows and not dropped pivots.

## A linear scalar solve with a real root

Use $G=(X-s)(X-t)(X-x)$ and let the monic new numerical hull
be $Q_7=G R_4$ with $R_4$ monic degree four. Put

$$
M(y)=\int_0^1 B(X)\frac{Q_7(X)}{X-y}\,dX
     =\overline w_y B(y)Q_7'(y)
\quad\text{at each of its live roots }y.
$$

The three true scalar constraints are

$$
\int BQ_7=\int X BQ_7=0,\qquad
\int X^2 BQ_7=-1/154594440 .
$$

The scalar rule is the degree-eleven cardinal rule on the
12 distinct combined labels, with the actual repeat split.
The three identities pay true scalar degree thirteen and
degree-fourteen excess $1/154594440$ by division by $BQ_7$.

For the first three reverse stages the true returned
quadratic relation, with $r=s/t=1/2$, is
$M(t)(1-3r)=M(s)r^2(r-3)$, as independently obtained
by their original scalar powers in the
[late-repeat three-row calculation](../dirk14-degree-seven-c2-two-anchor-late-repeat-three/README.md).
For the fourth, the actual forced clock is $x/t=6/7$
and its cofactor height scaled by $t$ must be $360/343$;
the first off normalized height is $1$. Thus its true
additional cofactor relation is $(360/343)M(x)=M(t)$.
These five equations are linear in the **unnormalized**
five coefficient columns of $R_4$. The degree-fourteen scalar
excess is placed in the top coefficient column, so after
setting that coefficient to one the original augmented
five-by-five determinant must vanish.

At the certified algebraic $t$, a strict sign bracket
and an outward nonzero derivative give the actual
determinant root. A four-by-four minor of the first
four coefficient columns is nonzero, using equations
zero, two, three, four in the above order. Solve
those four equations and normalize the top
coefficient to one. The determinant enforces the
remaining original equation, rather than a near-zero
tolerance. The four roots of $R_4$ have separate
strict rational sign brackets, all live.
Factored cardinal derivatives prove every necessary
old/new and new/new separation. Their actual signed
weights are checked, including the nonzero pool.

## The four literal physical rows

Set $u=(1,0,-1/b,0)$ on these four physical rows (zero
at all other singleton rows). Normalize the reverse
array by dividing its taps and clocks by $t$.
Use normalized clock vector $C=(1/2,1,1/2,6/7)$.
Write

$$
P=-\frac{1+b}{4b},\quad L=-\frac{24b}{343(1+b)},\quad
h=\left(0,1,\frac{5(1+b)}{4b},\frac{360}{343}\right).
$$

The normalized actual reverse matrix prefix is

$$
\frac{\widehat A_{\le4}}{t}=
\begin{pmatrix}
1/2&0&0&0\\
1&0&0&0\\
1-P&P&-1/2&0\\
48/49-L&-6/49&L&0
\end{pmatrix}.
$$

All inversions use individually live $b$ and a genuinely
nonzero pooled $1+b$. The separate head and return taps,
and the nonzero prescribed heights, are checked directly.
The pooled fourth taps at the numerical $(s,t,x)$
are exactly $(48/49,-6/49,0)$ in the normalized units.
The split shown above is the **true** physical resolution
of the $u$ action, not a replacement by three pooled rows.

Write $\mathcal A=\widehat A_{\le4}/t$. Its actual low
scalar and marked actions are verified by exact
symbolic rational substitution for arbitrary live $b$:

$$
\begin{aligned}
\mathcal A\mathbf 1&=C,\qquad
\mathcal A C-C^2/2=u/8,\\
\mathcal A C^2-C^3/3&=(u-h)/12,\\
\mathcal A C^3-C^4/4&=3u/64+h(C/40-3/20),\\
\mathcal A u&=u/2+h,\qquad
\mathcal A h=(7/5)h(C-1).
\end{aligned}
$$

The true scalar/cofactor relations from the previous
section make the indicated $h$ values agree with the
cofactor scale on **all** these rows: it is fixed by
the first off entry, the summed $s$ coordinate is
placed on the second copy, and the fourth is the
actual prescribed height. Thus these are the real
low actions of the original four physical taps,
not free interpolant values.

The printed two upper correction vectors use the
same non-tilted polynomial forms as the old bank.
Consequently their weighted moments vanish through
degree six for correction six and through degree
five for correction seven (using the true scalar
excess at the one degree-fourteen moment).
The allowed higher scalar and marked degrees at
these four rows are also compatible: first head
height is zero, the local vertical coefficient is
fixed by its actual row, and the other three
distinct marked clocks give the needed quadratic
interpolants. This verifies only their restriction
to the built rows, not a common extension to
all remaining stages.

## Replay

Python 3, SymPy and python-flint. Use the exact
old-data predecessor `e8a08859`, its rank-loss
predecessor `0dd33627`, and the published scalar
and three-row helper at `e6ba81f3`. The replay
refines the same old common-root and final-node
sign branch before the smaller moving scalar
determinant is enclosed. It does not modify
any of those frozen sources.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
