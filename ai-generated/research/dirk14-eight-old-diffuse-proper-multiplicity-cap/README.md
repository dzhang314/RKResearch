# The first nonflat repeat in the restored diffuse 8+12 fold must be at origin

Use the real [regular restored fold](../dirk14-eight-old-restored-forced-origin/README.md).
All individual late weights are nonzero. A nonzero numerical
pool of the true $H=D_2$ is present at some label off the old
copy hull $B$. Allow arbitrary signs, old-copy overlaps, proper
repeat multiplicities, and zero scalar pools. If ordinary order
fourteen holds, the first change of height between two actual
rows at the same numerical label must occur at $X=0$. In
particular, a unique origin or arbitrarily many origin copies
all flat in $h=H/w$ are impossible in this diffuse branch. Purely vertical $H$ and individual zero weights
are not covered.

## The original read flags and first nonflat event

The previous rank and forced-origin proof gives $D_0=D_1=0$
and $\dim W_8=4$, without assuming any multiplicity pattern.
Also $H\perp BP_7$. The off numerical projection of $HB$
must have at least nine nonzero supports by the exact
Vandermonde dimension; overlap labels contribute zero to
this particular test. Their first four clock pads are
independent. The true flags are therefore
$W_{11}=\mathbb R H$, $W_{10}=HP_1$,
$W_9=HP_2$, $W_8=HP_3$. In particular all six scalar
and three true marked reads of the
[proper pair calculation](../dirk14-eight-old-off-diffuse-one-proper-repeat-cap/README.md)
hold with their original degrees. These marks use the
actual stage heights, not weighted averages across copies.

Until the first nonflat event, every origin copy is zero
in $h$ by the original first physical row. A flat repeated
donor label before this event can be retapped to
its earliest copy in the six scalar/three marked reads.
This never changes their inputs, chronology or targets.
The same holds for any repeated flat column afterward.
This is not a claim that arbitrary rooted products
or the original tableau survive stage deletion.

If no nonflat event occurs before the first five different
proper labels, the separated fifth proof applies after this retap. Its original weighted
monomial contradiction also survives because the actual
heights at all removed equal-label copies agree. If the
first nonflat repeat is proper, the pure row obtained
by canceling the two actual output heights pays $P_5$
on the same numerical donor set, with zero original
marks. As in the one-pair proof, at most one other
proper label fails a degree-four hull square, and
exactly two fail by the two centered marks on the
two live cardinal taps. If five proper labels are
already present the separated fifth has failed
before the first nonflat event. Thus it follows
exactly four distinct proper labels.

As proved in that one-pair leaf, only a return to
the fourth label $w$ can be nonflat. Its representative
old cubic $H_3=(aY+bY^2+cY^3)/6$ obeys $a\ne0$,
$bw=-5a,cw^2=5a$. At this causal cut the other three
proper labels are $1,r,z$, with their original
heights equal to the $H_3$ values. The special branch
is genuinely realizable up to this cut, but has
the checked next-row collision factor.

## More copies cannot supply the missing fifth clock

All further repeats at $w$ may now have different
actual heights. The next separated-row proof uses
only $(Y-w)h$ and $(Y-x)(Y-w)h$, where $x$ is
the prospective new clock. Both vanish on **every**
$w$ copy, whatever its actual height or tap.
On each other physical donor, even if repeated,
they use the unchanged $H_3$ values. The proof
therefore gives the very same centered scalar
polynomial interpolation and strict collision
factor, independent of the number of $w$ rows.

Consider now a first nonflat change at
one of the other earlier proper labels $y\in\{1,r,z\}$
before any new separated clock. Take the old and
new physical $y$ rows and eliminate their unequal
heights affinely. This gives pure scalar precision
five with zero marks, even with arbitrary earlier
$w$ copies. Its actual marked input
$(Y-y)(Y-w)h$ vanishes on both the $y$ group and
the entire $w$ group. Among all other actually
available donors it equals the degree-at-most-five
polynomial $(Y-y)(Y-w)H_3$. Hence its exact
pure integral must vanish. But writing
$p=(Y-w)H_3$ gives the explicit
\[
 \int_0^y (Y-y)p(Y)\,dY
       =-J^2p(y)=-a y^3(y-w)^3/(36w^2)\ne0 .
\]
No choice of taps between any same-clock copies
can affect this read.

Finally suppose the first subsequent new height is at origin.
The original difference of the two marks $Y^2h$ and $wYh$
has input $Y(Y-w)h$. This is exactly the polynomial $Yp$
on every available physical donor: it kills every $w$ and
origin copy, including the prospective marked self. The
same original scalar and mark equation as in the one-pair
proof gives $h_0 C_1(0)=0$ (its pure integral is zero).
But with $C_1=(Y-w)V$, the exact previous coefficient
calculation gives the identity
\[
         5w V(0)=12 r z (w^2-5w+5) k\ne0,
\]
with all factors guarded by original distinctness and
the cubic chart. This excludes the nonzero origin height.
No new denominator or scalar sign condition was used.

Thus none of the needed further causal events can occur
after a first unequal proper repeat. The original moment count guarantees
at least eight distinct proper off support labels, even
if a nonzero origin pool is planned later. Thus another
separated proper label is required. The contradiction leaves only an
actual nonflat origin as the first nonflat event. No
assertion is made about different restores or that remaining
origin-first case.

## Replay

With Python/SymPy:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```

The source checks the original centered pure-integral
identity, repeats the pinned one-pair factor check,
and verifies the actual nonzero origin coefficient.
The written proof supplies the extended real donor
and chronology implications.
