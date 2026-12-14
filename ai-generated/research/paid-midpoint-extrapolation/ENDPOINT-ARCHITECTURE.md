# Stage sharing and optimality within the unsmoothed endpoint architecture

For the [explicit midpoint construction](PAID-MIDPOINT-EXTRAPOLATION.md)
allow arbitrary endpoint weights over a nonzero commutative unital ring
inverting $p!$ and the chosen levels $n$. Use one common macrostep.

## What can actually share a derivative

On $y'=\lambda y$ with $y=1$, stage $j$ has degree $j$ in $x=H\lambda$,
linear coefficient $j/n$ and, for $j>0$, leading coefficient $2^{j-1}/n^j$
by the recurrence. Only $j=0$ can be shared across distinct levels over
the reals. This persists under every allowed specialization for the
constructed levels: for $p\ge2$ the leading coefficients and differences
$j(1/n-1/m)$ at equal positive indices are units. Each noninitial stage
lies on the consecutive chain to a final derivative of unit output weight.

## Even and odd levels cannot trade their missing mesh moments

Write $E_k,O_k$ for the weighted sums of $n^{-2k}$ over even and odd levels.
Order through $p$ is equivalent to
$$
 E_0+O_0=1,\qquad E_k=0\ (1\le2k<p),\qquad O_k=0\ (1\le2k\le p).
$$
Indeed the [shared proof](../MIDPOINT-CENTERED-PRIMITIVE.md#a-complete-linear-test-for-all-mixtures-of-these-endpoints)
gives sufficiency by degree. With no Euler or implicit branches, its
tall product alone forces $O_k$ at size $2k$, then $E_k$ at size $2k+1$,
without normalizing the weights.

At least one parity has nonzero total weight. With $K$ vanishing positive
moments it needs $K+1$ distinct nodes $1/n^2$: otherwise the monic node
polynomial has zero weighted sum but a unit constant times nonzero total
weight. Over the reals the shared Vandermonde argument also covers active
classes of zero total weight.

For $p\ge2$ choose one level per node for $K+1$ nodes in increasing order.
In level number $i$ count positive indices through $2i-1$ for even levels
or $2i-2$ for odd. These exist and are at most $p$, so degree and $j/n$
distinguish all counted stages even if larger indices could coincide.
Including the origin gives $1+(K+1)^2$ or $1+K(K+1)$ respectively.
The cheaper count, $1+\lfloor p^2/4\rfloor$, is attained by the parity of
$p$. At $p=1$ consistency requires one stage. This is optimal only for
these endpoints and literal sharing, not for general explicit tableaux.
