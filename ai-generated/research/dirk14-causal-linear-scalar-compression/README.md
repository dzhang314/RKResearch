# A causal linear compression for the first two reverse scalar equations

This finite-dimensional real lemma does **not** claim to preserve
rooted-tree order. Its contradiction uses only the actual first
two weighted primitive equations projected from the original
tableau. In particular a same-clock linear constraint on three
or more coordinates need not be a multiplicatively closed
equality of stage profiles.

Let $N$ be lower triangular in the original forward stage order,
$X$ diagonal with each numerical clock $X_i\ne0$, and $w$ any
real weight vector on those stages. Let $L$ be a subspace with

$$
 XL\subseteq L,\quad N^\top L\subseteq L,\quad
 L\perp\mathbf1,\quad D_0,D_1\in L,\qquad
 D_j=N^\top(wX^j)-wX^{j+1}/(j+1).
$$

Then $w^\top f(X)=0$ for every polynomial $f$.
Thus whenever a genuine scalar condition supplies
$w^\top f(X)\ne0$, such an invariant $L$ is impossible.
All weights in this statement can be signed or zero;
no coordinate weight division appears.

## Rightmost-pivot causal section

The spectral projectors of the diagonal $X$ are polynomials
in $X$: the Lagrange cardinal polynomials of its distinct
numerical labels. Invariance decomposes $L$ into its
same-clock constraint blocks. In each block the equations
have zero row sums because $L\perp\mathbf1$.

At a block, write its constraints as $\sum_i C_i v_i=0$,
where $C_i$ are the columns of a basis matrix for the
constraint space, indexed by the actual forward chronology.
Starting from the **rightmost** physical column, retain a
pivot column exactly when it is independent of the already
chosen pivot columns. The chosen pivots are independent and
span the column space. Each nonpivot column $C_j$ is a
combination $\sum_{p>j} a_{pj}C_p$ of pivots to its right,
because that is the span in which it was dependent at the
moment of the scan. Therefore the constraints are exactly

$$
              v_p=-\sum_{\substack{j<p\\ j\ {\rm free}}}a_{pj}v_j
$$

at pivot indices $p$. Reconstruct each pivot by this
formula and let $E$ be the resulting injection of the free
coordinates, kept in forward order. Every reconstructed
coordinate depends only on earlier retained coordinates
at the **same physical clock**. The map $P$ selecting the
retained rows satisfies $PE=I$ and $EP=I$ on $L^\perp$.

Because each actual constraint has zero sum, $\mathbf1\in
L^\perp$. Its retained coordinates are $\mathbf1$,
so $E\mathbf1=\mathbf1$ (equivalently every reconstructed
row sums to one). Also $XE=EX'$ for the retained clock
diagonal $X'$. The invariance $N^\top L\subseteq L$ gives
$N(L^\perp)\subseteq L^\perp$, hence $NE=EN'$ for
$N'=PNE$. In a retained row $i$, each original donor
coordinate $k$ has $k\le i$ by triangularity of $N$.
Its replacement only uses retained coordinates no later
than $k$. Thus $N'$ is itself lower triangular in the
retained chronological order, not just an arbitrary
similarity.

## Projected weighted equations without claiming rooted transport

Set $w'=E^\top w$. Since $XE=EX'$ and $E\mathbf1=\mathbf1$,
for every polynomial $f$ we have

$$
 w^\top f(X)\mathbf1=(w')^\top f(X')\mathbf1 .
$$

In particular if the left side is nonzero for some $f$,
then $w'$ has a live entry. Transposition of $NE=EN'$
and clock commutation give

$$
 D_j'=N'^\top(w'(X')^j)-w'(X')^{j+1}/(j+1)=E^\top D_j .
$$

Thus $D'_0=D'_1=0$. Pick the **last live row in forward
order**, equivalently the first live reverse row, with
nonzero clock $x$. Every possible larger forward donor
in $N'^\top$ has zero weight; the genuine $D'_0=0$
equation then forces its self tap to be $x$.
Its $D'_1$ is consequently $w_i' x^2/2\ne0$,
contrary to the projected equation. No statement about
commuting with coordinatewise products was used.

For the 12+8 degree-seven fold with disjoint numerical
new labels, zero is an old copy and all retained clocks
are nonzero. Let $B$ be the monic hull of the five pure
old copies. The original genuine degree-thirteen scalar
rule and the old weight support give

$$
 \sum_{\rm new} w_i B(X_i)^2=\int_0^1 B(X)^2\,dX>0 ,
$$

since $B^2$ has degree ten and all old weighted values
are zero. This proves that some reduced new weight is
live even if there is no original singleton and some
new numerical pools cancel.

## Replay

The exact example exhibits a weight- and clock-compatible
linear chronological compression on a genuine triple
constraint which fails closure under coordinatewise
products. It also checks the projected defect identity.
The mathematical result is independent of the example.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
