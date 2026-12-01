# A single disjoint higher-multiplicity group cannot complete the real 12+8 fold

Use the real twelve-old/eight-new degree-seven decoder fold of the
[original rooted transfer](../dirk14-degree-seven-c2-two-anchor-single-overlap-cap/README.md),
with its five literal pure old copies including both endpoints,
actual old clock-padded ranks, and all old output weight on the
pure copies. The eight new physical weights are individually live
and all new numerical labels are disjoint from the five old pure
labels. Suppose exactly one new numerical label is repeated, with
multiplicity at least three, and there is at least one singleton.
There is no ordinary order-fourteen completion in this scope.
The repeated family may have any signed or zero pooled weight.
The proof does **not** assume that an annihilator line on three
or more copies imposes pairwise profile equality; such a line
need not define a multiplicatively closed space.

Let $X=1-c$, $B$ be the monic five-copy hull, $Z_j$ the actual
rooted residual space and $W_j=Z_j^\perp$ on physical new
coordinates. In this application there are at most six distinct
numerical new labels, so $BP_5$ evaluates onto all their
clock-constant coordinates. The original rooted transfer yields
$BP_5\subset Z_{11}$ as an inclusion of evaluated vectors, even if
this evaluation is not injective. Its proof uses the two original
old clock pads and size-nine corolla, then two true further clock
pads; polynomial evaluation need only preserve the inclusion, not
the polynomial dimensions. The same commute and unary transfer give
$N^\top W_{12}\subset W_{11}$, and actual padded scalar tests give
$D_0\in W_{13}$, $D_1\in W_{12}$, for
$D_j=N^\top(wX^j)-wX^{j+1}/(j+1)$.

Write $s$ for the one repeated clock. As $B$ is nonzero at
each new label, everything in $W_{11}$ is zero at the singleton
coordinates (and sums to zero over all physical copies at $s$).
Thus $D_0,D_1$ vanish at the singletons. Reverse the physical
chronology and conjugate $N^\top$ by all actual individual
weights to get a lower-triangular $A$ with true first two
primitives $A\mathbf 1=X$ and $AX=X^2/2$ on the singletons.
The first reverse row cannot be a singleton: its nonzero clock
could not satisfy both with only its own diagonal. Therefore the
first singleton $x$ comes after one or more copies at $s$ and
no other labels. Both $s,x$ are nonzero since zero is old.

Use the **actual** weighted stage input

$$
 U=\frac{2}{s^2}\frac{D_1-sD_0}{w}
$$

with coordinatewise division only by individual weights.
At each preceding copy at $s$ every donor has that same clock,
so $AX=sA\mathbf1$ there, regardless of its actual taps.
It follows from the defining defects that
$(D_1-sD_0)_i=w_i s^2/2$ there, and hence $U_i=1$.
At the first singleton both $U_x=0$ and $(AU)_x=0$:
the latter is the actual transpose pad of
$D_1-sD_0\in W_{12}$ into $W_{11}$.
Consequently the total genuine tap from that row into the
already available copies of $s$ must be zero.
But subtracting its first two primitive equations gives
that same combined tap as $x^2/[2(x-s)]\ne0$.
No two physical copies were identified or deleted.

For completeness, if **all** eight new physical clocks have
just one numerical value $s$, the first-singleton argument
does not apply. The independent scalar rule already excludes
this case: the nonzero polynomial $B(X)^2(X-s)^2$ has degree
twelve, vanishes at every weighted stage, and has strictly
positive integral on $[0,1]$. The original degree-thirteen
scalar exactness makes this impossible for any signed masses.
This last statement does not require individually live weights.

Neither argument applies to several distinct repeated labels
with six or fewer numerical sites, or to repeated clocks
overlapping an old pure copy.

## Replay

The exact SymPy receipt verifies the two true primitive identities
and their live divisor scopes. The rooted-transfer source is at
public `167e037e`.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
