# Stage sharing and optimality within the unsmoothed endpoint architecture

This is a companion to [the paid-ring construction](PAID-MIDPOINT-EXTRAPOLATION.md).
It concerns affine combinations of unsmoothed explicit midpoint
endpoints, all run across the same macrostep $H$. It does not bound explicit methods that use other stage
equations and does not compare numerical efficiency.

## What can actually share a derivative

For $y'=\lambda y$ and $y=1$, write $x=H\lambda$ and let
$Y_{n,j}(x)$ denote the stage polynomial of branch $n$. Its
degree is exactly $j$ and the leading coefficient, for
$j\ge1$, is $2^{j-1}/n^j$ by the two-step recurrence.
The linear coefficient is $j/n$. Consequently stages of
different positive indices differ by degree, while at a fixed
positive index $j$ stages of distinct $n$ differ already in
the linear coefficient. Only $j=0$ is shared. Endpoints at
different $n$ differ in degree, and none is used as a new
derivative evaluation. For the levels in the paid-ring
construction, the same argument survives every allowed
nonzero specialization: the leading coefficients are units,
and the linear difference at equal $j>0$ is
$j(1/n-1/m)$, again a unit when $j,n,m\le p$ and $n\ne m$.
Thus a coincidence modulo a permitted residue characteristic
does not allow more literal reuse either.

## Even and odd levels cannot trade their missing mesh moments

Combine any finite collection of distinct positive integers
$n$ with weights $w_n$; merge equal levels and drop zero
weights. Define the two sets of scalar moments for $k\ge0$:
$$
 E_k\coloneqq\sum_{n\ {\rm even}}w_n n^{-2k},\qquad
 O_k\coloneqq\sum_{n\ {\rm odd}}w_n n^{-2k}.
$$
The exact necessary and sufficient conditions for cleared rooted
order through $p$ over any commutative unital ring inverting $p!$
and the chosen levels $n$ are
$$
 E_0+O_0=1,\qquad
 E_k=0\quad(1\le k\le\lfloor(p-1)/2\rfloor),\qquad
 O_k=0\quad(1\le k\le\lfloor p/2\rfloor).
$$
Sufficiency is the [centered primitive](../MIDPOINT-CENTERED-PRIMITIVE.md)
degree bound for each parity. Through order $p$ its triangular elimination
uses only integers through $p$ and powers of two; $p=1$ is just consistency.

For necessity fix a parity and $1\le q\le p$. Over $\mathbb Q$ the
factorial-scaled tall-tree coefficient $q![x^q]Y_{n,n}(x)$ is a polynomial in $s=1/n^2$
with constant term one. Its degree bound is exactly the number of
positive $m<q$ of that parity. Each such $m$ gives a root $1/m^2$,
since the $m$-stage explicit endpoint has degree $m$. Hence
$$
 q![x^q]Y_{n,n}(x)=
 \prod_{\substack{1\le m<q\\m\equiv n\pmod 2}}(1-m^2s).
$$
This identity descends to $\mathbb Z[1/n]$ and then to the ring.
Every leading coefficient is a unit. After consistency and lower
moments, $q=2k$ forces $O_k=0$ and $q=2k+1$ then forces $E_k=0$.

For the stage count take a nonzero ring and $p\ge2$. A parity with
nonzero total weight and $K$ vanishing positive moments needs at
least $K+1$ distinct nodes $s$: otherwise its monic node polynomial
has zero weighted sum but a unit constant times nonzero total weight.
Over $\mathbb Q$ even a zero-total active parity needs that many:
the first as-many positive moments as nodes form an invertible
Vandermonde matrix times an invertible diagonal.
Choose one level per node for $K+1$ nodes, in increasing order.
In the $i$th such level count positive indices $j$ only through
$2i-1$ for even levels or $2i-2$ for odd levels. These indices exist
and $j\le p$. Different $j$ give different degrees; at equal $j$
the coefficients $j/n$ differ since $j$ is a unit. Thus the stages
cannot coincide, even if some larger indices could.
At least one parity has nonzero total weight. Including the origin,
the even and odd alternatives cost at least $1+(K+1)^2$ and
$1+K(K+1)$ respectively, with their own values of $K$ above.
The cheaper count is $1+\lfloor p^2/4\rfloor$, attained by the
[chosen levels](PAID-MIDPOINT-EXTRAPOLATION.md) of the same parity as
$p$. For $p=1$ consistency already requires a stage. This is optimality within the
endpoint architecture, not a general explicit RK minimum.

For the selected paid-ring tableau there is no inactive branch
to remove, either: each noninitial derivative stage lies on
the consecutive branch chain to that branch's final derivative,
whose output weight is a unit. This does not rule out another
tableau with fewer stages and different full rooted series.
