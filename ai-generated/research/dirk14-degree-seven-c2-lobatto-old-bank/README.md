# A literal changed twelve-old bank at three Lobatto copies with both printed cofactor contacts

This is a **positive partial old bank**, not a full tableau or
a new stage bound. We retain only the first nine literal physical
rows of the
[generic two-anchor twelve-old fixture](../dirk14-degree-seven-c2-two-anchor-twelve-old-fixture/README.md).
Replace its final three physical rows by exact pure clock
evaluations at three chosen shifted interior Lobatto nodes.
No new reverse rows and no old output weights are assigned.
The old sixth prints on these nodes are genuinely nonzero,
so this is not the earlier non-tilted $\lambda\Lambda$ contact.

## Literal first nine and exact Lobatto copy clocks

The first-nine original rooted census is replayed exactly
through size seven over $\mathbb Q(\sqrt{14})$.
The true cubic anchor $h=Ac^2-c^3/3$ is supported on the
two historical anchor coordinates. The actual normalized
$q$ mark has five distinct live numerical labels and is
disjoint from the anchor support. Its lower spaces are
$F_6=hP_1+qP_1$, $F_7=hP_1+qP_2$ with actual ranks
four and five. Rows 1 and 8 remain genuine pure evaluations
at physical $c=0,1$; their actual sixth primitive
$\rho_6=Ac^6-c^7/7$ is zero exactly. The original scalar
copy at $c=1$ is a physical row distinct from the dirty
preceding row also at $1$.

Let $J_6(c)$ be the monic shifted Jacobi
$P_6^{(1,1)}(2c-1)$. Use its first, third and fifth
increasing real roots as the new physical $c$ clocks:
the corresponding locations are in
$(.063,.065)$, $(.394,.397)$, $(.794,.798)$.
The exact replay isolates all six real simple roots
by disjoint strict outward rational brackets and verifies
Jacobi orthogonality under the positive weight $c(1-c)$.
The chosen clocks and all old physical separations
except the intentional endpoint double are live.

Write $X=1-c$ and let $Q_8(X)=X(X-1)J_6(X)$,
the monic eight-label Lobatto hull in this reflection
(the six interior roots are reflection symmetric).
Let $\beta_x$ be the exact integral on $[0,1]$ of the
degree-seven cardinal polynomial at each of its eight
roots $x$. These exact scalar cardinals are individually
positive, with strict signs checked outward.
They integrate through degree thirteen: division by
$Q_8$ leaves degree-seven interpolation plus a quotient
of degree at most five, and the quotient times $Q_8$
integrates to zero by the actual Jacobi moments.
These are numerical Lobatto masses, **not** an
assignment of physical old or new weights.

## Actual 8/9/10 donor rows and two distinct printed tests

At the first appended proper row, use the seven
available non-anchor physical donors of the original
first nine rows plus its own self. The literal
eight-by-eight system pays the six scalar primitives
of $1,c,\ldots,c^5$ and the two original marked reads
$Aq=A(cq)=0$. The actual $h,ch$ reads are zero
because the two anchor taps are absent.
This leaves its actual $\rho_6=Ac^6-c^7/7$ and $\rho_7=Ac^7-c^8/8$
defined by the resulting genuine row.
At its reflected copy $x_1$, set the live number
$\Gamma=\beta_{x_1}Q'_8(x_1)\rho_6(x_1)$.

On the second appended row include the first
appended physical pure donor, and add the true
$c^6$ primitive to the six lower scalar and two
marked reads, with target
$\rho_6(x_2)=\Gamma/(\beta_{x_2}Q'_8(x_2))$.
The literal nine-by-nine system is live and its
tap to the first appended row is live.
Read its actual seventh defect from that genuine
row. Let $L_1(X)$ be the affine polynomial whose
values at $x_1,x_2$ are their actual
$\beta_xQ'_8(x)\rho_7(x)$.

On the third appended row include **both** earlier
appended physical pure donors. In addition to
the previous six scalar and two marked reads,
set the actual sixth and seventh scalar targets
by

$$
 \rho_6(x_3)=\frac{\Gamma}{\beta_{x_3}Q'_8(x_3)},\qquad
 \rho_7(x_3)=\frac{L_1(x_3)}{\beta_{x_3}Q'_8(x_3)} .
$$

The original ten-by-ten system and both added
causal donor taps are strictly live. All three
actual own diagonals are also guarded. These
targets are equations in the actual physical
rows, not surrogate conditions imposed on
pooled numerical stages.

The full old decoder feature matrix $P_7+F_6$
is square of exact rank twelve, as its actual
pivot enclosures prove. Purity of the three
appended stages through size seven follows by
rooted induction: a smaller child through size
six on the unchanged old prefix is its scalar
monomial plus an $F_6$ defect by the exact census.
On already pure appended coordinates and on
the current self for that smaller child it is
pure by induction. The new literal row kills
$F_6$ and integrates that child's monomial
degree at most five. Taking the root product
then gives the exact pure output. Thus the
same true $F_6,F_7$ descriptions hold on all
twelve rows. The padded ranks are exactly
$5,6,7$ since the two anchor directions are
disjoint from the five distinct live $q$
coordinates, which detect $qP_2,qP_3,qP_4$.
The replay independently checks the original
endpoint actions kill all four $F_6$
generators and have zero printed sixth defect.

## Scope of the old-side gain

On these three genuine old interior copies,
their weighted sixth prints are proportional
to the *constant* full eight-site cofactor
$1/Q'_8$; their weighted seventh prints are
proportional to its *affine* version $L_1/Q'_8$.
Those are the correct scalar functional
forms for the sixth printed moments through
degree six and seventh through degree five
on the eight-site rule. The zero sums for
these target **aggregate** forms are just
the leading-coefficient Lagrange identity.
This says that the fixed three old proper
values meet those cofactor contacts.
It does not produce the required new
prints at the endpoints, any actual
new signed weight split, a causal new
reverse row, or higher rooted closure.
There is no order-fourteen result here.

## Replay

Python 3, SymPy and python-flint. Use the
canonical generic first-nine source
and its pinned manifest (the
[original twelve-old fixture](../dirk14-degree-seven-c2-two-anchor-twelve-old-fixture/README.md)).
Exact rooted prefix identities and
Jacobi orthogonality precede the outward
pivot and liveness checks. Actual equation
equalities on the appended rows are from
their guarded real linear solves;
small interval residuals are an independent
audit, not a floating equality test.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
