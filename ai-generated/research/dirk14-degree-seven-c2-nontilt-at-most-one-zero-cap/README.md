# The certified non-tilted twelve-old bank needs at least two zero-weight new physical rows

In the original real degree-seven 12-old/8-new decoder fold,
fix the published
[non-tilted twelve-old bank](../dirk14-degree-seven-c2-two-anchor-nontilt-old-fixture/README.md)
with its five actual pure old copies carrying all old weight,
its square decoder and old padded ranks, and the actual
sixth correction $\rho_6=\lambda\Lambda$ on those copies.
Then a real ordinary order-fourteen completion, if one exists
in this fold, needs **at least two zero new physical weights**.
In particular there is no attachment with exactly one zero
weight, even if its scalar label is shared, repeated, or
numerically distinct. Families of signed opposite weights
are still counted separately as individually live coordinates.
This is not an unrestricted lower bound for twenty-stage
DIRK, and two or more genuine zero-weight helpers and
different old banks remain outside this dispatch.

The all-live case is the
[shared-label theorem and its non-tilted corollary](../dirk14-degree-seven-c2-all-live-shared-label-cap/README.md).
For the exactly-one-zero case, write $n$ for the number
of distinct numerical new labels off the five old pure sites.
Here $X=1-c$, and the old hull $B$ contains endpoints $0,1$.
The following proof inventory handles all label counts.

| Off labels $n$ | Exact case |
| --- | --- |
| 8 | Every new physical label is distinct and disjoint. The raw first-live cofactor proof is given below. |
| 7 | With a shared site or a disjoint double, the zero may be at the shared coordinate ([shared zero](../dirk14-degree-seven-c2-one-zero-at-shared-cap/README.md)), at a singly occurring off coordinate ([naked off zero](../dirk14-degree-seven-c2-seven-off-naked-zero-cap/README.md)), or a member of the only doubled family ([dead pair member](../dirk14-degree-seven-c2-seven-off-dead-pair-cap/README.md)). |
| 4–6 | The one zero is either at a [shared label](../dirk14-degree-seven-c2-one-zero-at-shared-cap/README.md) or at an [off label](../dirk14-degree-seven-c2-one-off-zero-four-six-cap/README.md). Both proofs cover every physical multiplicity and all signed/zero pools in their scopes. |
| 3 | The eight potential scalar labels consist of both endpoints and six others. Orthogonality of their monic interior hull to $P_5$ for the positive weight $X(1-X)$ forces the Lobatto hull. This uses the actual scalar rule through degree thirteen even with signed/zero physical weights. Every old copy is then a root of $\Lambda=X(X-1)P_6^{(1,1)}(2X-1)$. The actual non-tilted contact $\rho_6=\lambda\Lambda$ contradicts its live value at an old pure copy. This is the old-specific three-off part of the shared-label theorem. |
| 0–2 | The positive polynomial $X(1-X)$ times the square of the hull of all potential nonendpoint labels has degree at most twelve, integrates strictly positively, and is zero at every weighted site. This contradicts true scalar exactness. |

For $n=7$, to see that no multiplicity is omitted, seven
distinct off labels use seven of the eight physical slots.
The other slot either adds one shared site or doubles a single
off label, with no other change. A dormant member of a double
is not automatically deleted; the referenced proof treats
the **raw** earlier-dead and later-dead orders separately,
transporting only necessary scalar/marked identities in its
later-dead causal split. Likewise the four-to-six off case
uses all original raw output rows when pooling a family.

## Eight distinct disjoint labels: exact weighted first-live proof

Use the
[original rooted transfer](../dirk14-degree-seven-c2-two-anchor-single-overlap-cap/README.md)
for $BP_{m-6}\subset Z_m$ ($9\le m\le13$),
$XZ_m\subset Z_{m+1}$, and $\gamma_6\in Z_8$.
These derive before any division by weights.
Write $W_m=Z_m^\perp$, and $M=N^\top$ in actual
reverse chronology. The true
$D_j=M(wX^j)-wX^{j+1}/(j+1)$ have
$D_0\in W_{13}$ and $D_1\in W_{12}$.
Since $BP_7$ interpolates the eight distinct off labels,
$D_0=0$. At the first individually live reverse weight
all earlier weights vanish and the clock $x$ is nonzero.
Its true $D_0=0$ fixes the original self to $x$.
Thus the coordinate of $D_1$ is $w_i x^2/2\ne0$.
This argument does not require the first *physical* row
to have live weight.

Let $G=D_1$ and $Q_8$ be the eight-off-site monic hull.
The true $G\perp BP_6$ gives the full unique cofactor
$G_i B(X_i)=\kappa/Q_8'(X_i)$ with $\kappa\ne0$.
Consequently the five actual clock pads
$G,XG,\ldots,X^4G$ in $W_8$ are independent.
The annihilator of these five pads is exactly $BP_2$:
this dimension-three space annihilates them by the
true $BP_6$ test, and has the full complementary
dimension. Thus $\gamma_6\in Z_8\subseteq BP_2$.
The real printed sixth correction is therefore given
at every weighted site by $S=K_6+\gamma_6^{\rm poly}$
of degree at most seven, with its actual old endpoint
zeros and a live old value. Since the old endpoint
zeros give $S=X(X-1)R_5$, the true printed
$R_5$-moment and degree-thirteen scalar integral give
$-\int_0^1X(1-X)R_5^2=0$. This contradicts the
live old sixth correction. No naked zero coordinate
was divided by or removed.

The inventory now rules out exactly one zero, and the
separate all-live theorem rules out none. It does not
settle existence with two or more individual zeros,
nor change the currently verified unrestricted stage
bounds. The independently certified
[dead-off four-row prefix](../dirk14-degree-seven-c2-dead-third-off-prefix/README.md)
retains its scalar rule and literal local checks;
its completion was a distinct claim and is excluded.

## Replay

Python 3/SymPy checks the new eight-label weighted
identities and rank model exactly, the degree ledger,
and the immutable source manifests of the other
cases. The first-live, cofactor and positivity proof
is given above. The replay is an inventory, not
another application of local marks to unbuilt rows.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
