# The restored 8+12 DIRK14 fold forces the genuine first two reverse defects to vanish

Use the regular real
[three-copy eight-old bank](../dirk13-two-free-copy-eight-bank/README.md)
with its actual degree-five decoder and reflected old copy
labels $1,a,b$ (distinct, $a,b\ne0$). Old weights are supported
on those physical copies. Use exactly twelve physical late
rows in the literal split
\[
 Av\big|_L=JD(v_O)+N Z(v),\quad Z(v)=v_L-ED(v_O),\qquad
 N\sigma=B^2,\quad B=(X-1)(X-a)(X-b),\quad
 \sigma=-(B^2)'(X),\quad X=1-c .
\]
Here $J$ is the forward primitive, $E$ evaluates at the
actual late physical clocks, and $N$ is lower triangular
in forward chronology. We permit **all late overlap and
weight patterns**, including arbitrary signed weights, physical
zero weights, repeated labels, old-copy overlaps, and
zero-pooled groups. We assume no first-clock or diagonal
normalization. Both the old bank and the literal restore
are substantive premises.

If ordinary order fourteen holds, then in physical reverse
chronology ($M=N^\mathsf T$ with permutation understood,
and $\mathbf w$ the late weights)
\[
 \mathbf D_j=M(\mathbf w X^j)-
                 \mathbf w X^{j+1}/(j+1),\qquad
 \mathbf D_0=\mathbf D_1=0 .
\]
The **first individually nonzero late reverse weight** is
at clock $X=0$ with zero self tap. Thus one cannot delete
the only reverse origin, even while retaining a proper
repeat, arbitrary changes to all late taps and weights, and
arbitrary other overlaps in this same restored fold.
Unweighted physical rows are not deleted by the proof.

## The original grade-eight rank needs no flatness or weight guard

The true scalar rule has degree thirteen. There must be
at least five off numerical labels with nonzero pooled late
mass, where off means $B(X)\ne0$. If there are at most
four, multiply $1-X$ by the square of the hull of those
labels and the other two old sites $a,b$. This nonzero
polynomial has degree at most thirteen, vanishes on the
entire original weighted rule after summing at equal
clocks, and has strictly positive real integral. The
argument uses no positivity of the weights and permits
any numerical positions on the real line. In particular
$BP_4$ has independent evaluations.

Let $Z_m$ be the actual span of all late residuals through
size $m$, and $W_m=Z_m^\perp$. The literal decoder and
restore give pure profiles through seven on late and
measured old sites, $Z_7=BP_3$ and
$Z_8=BP_4+N(BP_3)$. For example, a rooted size-eight
tree either has pure smaller primitives or is unary
on a size-seven input. The true bushes give the next
degree and the unary residual differs from $NZ$ by a
polynomial in the existing band. More generally
$BP_{m-4}\subseteq Z_m$ and $X,M:W_{m+1}\to W_m$
for $m\ge7$. The derived original rooted identities
are $\mathbf D_j\in W_{13-j}$ for $0\le j\le6$,
by the physical split and integration by parts on the
degree-five decoder.

Here are the parts of the published
[grade-eight rank proof](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md#exact-restored-grade-eight-rank)
needed to transfer it without the earlier clock hypotheses.
If $p\in BP_3$ and $Np=q\in BP_4$, the seven true scalar
adjoint tests on $p$ give
\[
 \int_0^1 X^j q(X)\,dX
     =\int_0^1 X^j\mathcal J p(X)\,dX\quad (0\le j\le6),
 \qquad \mathcal J p(X)=\int_X^1 p(t)\,dt .
\]
All degrees are at most thirteen and the old values that
were absent from the late sums are zero. Both polynomials
have degree at most seven and vanish at one. Test with
$(q-\mathcal Jp)/(X-1)$ to conclude by the strictly
signed polynomial square that $q=\mathcal Jp$.
The remaining two old-copy primitive conditions at
$a,b$ are independent: between consecutive sorted
roots of $B$, its sign is constant and the two
$B$-weighted barycenters on the two intervals are
distinct. Their common kernel in $BP_3$ is therefore the
two-dimensional space spanned by $\sigma$ and
$\zeta=-(XB^2)'=X\sigma-B^2$.

The literal restore gives $N\sigma=B^2$. If $N\zeta=XB^2$
also held, use the first forward late row off the old
hull. All prior $\sigma,\zeta$ inputs vanish and the
physical diagonal $d$ gives $d\sigma=B^2$ and
$d(X\sigma-B^2)=XB^2$ at this row. These imply both
$d\ne0$ and $dB^2=0$, impossible. Thus the kernel of
$BP_3\xrightarrow{N}\mathbb R^{12}/BP_4$ has exactly
dimension one. It follows that $\dim Z_8=5+3=8$ and
$\dim W_8=4$, without any assumption on the first
reverse clock or the individual late weights.

## Causality makes four consecutive nonzero inclusions strict

Assume $W_m=W_{m+1}\ne0$ at some $8\le m\le11$.
Their common subspace is invariant under both $X$ and
the original reverse $M$, and contains the true
$\mathbf D_1,\mathbf D_2$ by their rooted grades.
Spectral projection of the diagonal $X$ separates
numerical groups: each projector is a Lagrange
polynomial in $X$, so the subspace is a direct sum
of its pieces within those groups. As $B\in Z_m$,
each piece at an off group has zero sum, since $B$
equals a nonzero constant on that group.

Form a quotient at each group by eliminating
leftmost pivots of the corresponding coordinate
relations. Each removed basis vector is expressed
by a linear combination of later retained vectors
at the same clock; this follows by ordinary row
echelon elimination from earliest to latest and
back-substitution. Hence the quotient maps both
$M$ and $X$ to a lower triangular reverse matrix
and its diagonal clock, in the retained physical
order: projecting a column never creates any earlier
index. It carries $\mathbf w X^j$ to the quotient
weight vector times its clock power. In particular
the quotient's two genuine scalar defects of degrees
one and two vanish.

A proper off numerical group of nonzero scalar mass
must survive this quotient. In the original rule
$(XB)^2$ has positive integral and vanishes at the
old sites and any zero-label group; some proper off
pool is therefore nonzero. Its numerical mass is
unchanged since the eliminated relations there
have zero sum. At the **first live proper quotient
coordinate** all earlier weighted first and second
powers are zero, even if earlier live origin weights
or other unweighted coordinates remain. Its two
vanishing raw equations demand self $X/2$ and
$X/3$ at a nonzero clock, a contradiction. This
quotient only transports scalar reads, not arbitrary
products or rooted stage values.

Were $W_{12}$ nonzero, descent to $W_8$ would now
give four strict inclusions and dimension at least
five for $W_8$. Thus $W_{12}=W_{13}=0$; the stated
$\mathbf D_0=\mathbf D_1=0$ follows. Some late weight is
live by the same square test. At its first physical
reverse occurrence all earlier actual weights are
zero, so the true $\mathbf D_0,\mathbf D_1$ equations
give self $X$ and $X^2=X^2/2$. Thus that physical
clock and self tap are both zero.

## Two immediate applications, with original hypotheses retained

- The
  [complete two-proper-overlap, all-live dispatcher](../dirk14-eight-old-restored-d0d1-complete-cap/README.md)
  no longer needs to assume the first two defects
  vanish. Its other hypotheses, including exactly one
  row at each of $a,b$, no row at $1$, and all late
  weights individually nonzero, remain unchanged.
- The fully disjoint **distinct** all-live chart is
  also excluded. The physical first row is the flat
  origin and the next proper trapezoid has nonzero
  $\mathbf H=\mathbf D_2$. As $\mathbf H\perp BP_7$
  and every late label is off and distinct, it has at
  least nine live coordinates by scalar interpolation.
  Its first three clock pads and the strict dimension
  argument give $W_{11}=\mathbb R\mathbf H$,
  $W_{10}=\mathbf H P_1$, $W_9=\mathbf H P_2$,
  $W_8=\mathbf H P_3$. Thus the original six scalar
  and three marked reads needed by the
  [actual fifth-separated proof](../dirk14-eight-old-diffuse-d2-separated-five-cap/README.md)
  hold. Its local cubic/quartic/fifth calculations use
  only these reads and distinct early rows, not any
  existence of overlap donors. Its monomial branch
  uses the true scalar integral of $XB^2$ times a
  nonnegative power, which also has the three old
  contributions zero here. There are at least five
  separated proper rows, so that same contradiction
  applies. This corollary does not discard a zero
  physical stage or rule out all repeated off charts.

The result has no force without the fixed actual
decoder/restore premises. It does not change the
verified real DIRK14 interval of 19 to 21 stages.

## Replay

With Python/SymPy, run

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```

The replay pins the public predecessors, checks the
primitive and degree ledger and runs the exact
separated-fifth identities for the distinct corollary.
The original causal quotient and dimension argument is
the written proof above.
