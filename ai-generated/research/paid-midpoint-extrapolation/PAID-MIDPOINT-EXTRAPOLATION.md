# Exact explicit midpoint extrapolation over the paid coefficient ring

For every $p\ge1$ there is a strict explicit Runge–Kutta tableau
over $U_p\coloneqq\mathbb Z[1/p!]$ with exact cleared rooted order
$p$ and
$$
                  s=1+\left\lfloor\frac{p^2}{4}\right\rfloor
$$
stages. Its cleared tall-tree defect at order $p+1$ is the unit
$-1$. Thus the same claim holds under base change to every
nonzero commutative unital ring with $p!$ invertible. Conversely
the tall tree of order $p$ already forces that unit condition.

## Literal stages and denominators

Fix the macrostep $H$ and starting value $y$. For a positive
integer $n$, take the unsmoothed explicit midpoint sequence
$$
 \begin{split}
 Y_{n,0}&=y,\qquad Y_{n,1}=y+(H/n)f(Y_{n,0}),\\
 Y_{n,j+1}&=Y_{n,j-1}+(2H/n)f(Y_{n,j})\qquad (1\le j<n).
 \end{split}
$$
Use the endpoint $Y_{n,n}$, without evaluating $f(Y_{n,n})$.
The branch has $n$ derivative stages, at indices $0,\ldots,n-1$.
Unrolling the recurrence, the row for $Y_{n,j}$, including the
output when $j=n$, has coefficient $1/n$ at the initial stage
if $j$ is odd and $2/n$ at each positive index $k<j$ with
$k\equiv j-1\pmod2$. All other entries are zero. Thus the branch
is an explicit RK tableau with rational coefficients.

Take $r=\lceil p/2\rceil$ levels of the same parity as $p$:
$$
 n_i=2i\quad(p=2r),\qquad n_i=2i-1\quad(p=2r-1),
 \qquad 1\le i\le r.
$$
Let $z_i=1/n_i^2$. Return
$$
 \sum_{i=1}^r\lambda_i Y_{n_i,n_i},\qquad
 \lambda_i=\prod_{j\ne i}\frac{n_i^2}{n_i^2-n_j^2}.
$$
These are the Lagrange weights for evaluation at zero on
polynomials of degree at most $r-1$ in $z$. In particular
$\sum_i\lambda_i=1$, so the affine combination is one RK
method: share the initial derivative, list the remaining
branch stages without cross-branch edges, and add the
weighted output rows. The stage count is $1+\sum_i(n_i-1)$,
giving $r^2+1$ for even $p$ and $r(r-1)+1$ for odd $p$.

All $n_i$ are at most $p$. The node denominators use
$$
 n_i^2-n_j^2=
 \begin{cases}
  4(i-j)(i+j),&p\text{ even},\\
  4(i-j)(i+j-1),&p\text{ odd}.
 \end{cases}
$$
For distinct $i,j$ the sum factor is at most $p-1$.
Every prime in a denominator is therefore at most $p$.
For $p=1$ there is only the Euler branch and no denominator.
The tableaux and the $\lambda_i$ belong to $U_p$; the
$\lambda_i$ are units there. The auxiliary polynomial coefficients in the proof need not
be evaluated or inverted in the target ring.

## Even mesh dependence for each parity, with the correct order window

The [shared centered-primitive proof](../MIDPOINT-CENTERED-PRIMITIVE.md)
applies directly to these rows and to implicit midpoint. For the chosen
endpoint parity the branch output for every tree of order at most
$p$ is a polynomial of degree at most $r-1$ in $h^2$, with
constant term $1/t!$. Thus extrapolation at zero gives **all** the
cleared rooted order identities over the paid ring. Choosing even
levels instead for an odd target would generally pay the next even
order too; that is not the odd construction used here.

## Literal all-tree verification and exact first unpaid tree

The linked proof establishes rooted order without using a formal
flow expansion or independence of elementary differentials. The
[earlier flow proof](https://github.com/dzhang314/RKResearch/blob/4190fb361ac86e9ce4bcd3fc064ab63bc481e397/ai-generated/research/paid-midpoint-extrapolation/PAID-MIDPOINT-EXTRAPOLATION.md#even-mesh-dependence-for-each-parity-with-the-correct-order-window)
remains available at its original revision.

Every directed stage path belongs to a single branch
after leaving the shared initial stage, and has at most
$p$ vertices. Hence $A^p=0$ globally, despite the larger
number of stages. For the first unpaid tall tree,
$$
 (p+1)!\,\mathbf b\cdot\boldsymbol{\Phi}_{\operatorname{tall}(p+1)}(A)-1
             =(p+1)!\,\mathbf b\cdot A^p\mathbf1-1=-1.
$$
This proves exact order $p$ in all the stated rings,
without making $(p+1)!$ invertible. The paid tall tree
also requires a path of length at least $p$ in vertices;
the construction attains that dependency depth.

## Counts and scope

The shared-initial Euler extrapolation baseline has
$1+p(p-1)/2$ stages, compared with the counts here:

| Order $p$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Midpoint stages | 1 | 2 | 3 | 5 | 7 | 10 | 13 | 17 | 21 | 26 |
| Euler stages | 1 | 2 | 4 | 7 | 11 | 16 | 22 | 29 | 37 | 46 |

| Order $p$ | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Midpoint stages | 31 | 37 | 43 | 50 | 57 | 65 | 73 | 82 | 91 | 101 |
| Euler stages | 56 | 67 | 79 | 92 | 106 | 121 | 137 | 154 | 172 | 191 |

This is a uniform family, not a stage minimum among all
explicit RK methods. In particular it does not improve
the separate ring tableaux of six, seven, and ten stages
at orders five, six, and seven. The companion
[architecture note](ENDPOINT-ARCHITECTURE.md) proves the
precise optimum for fixed-macrostep linear combinations
of these unsmoothed endpoints and the absence of further
literal stage sharing.

## Prior formulations

[Ketcheson and bin Waheed, §2.1.2, Algorithm 2 and equation (7)](https://doi.org/10.2140/camcos.2014.9.175)
already give the same unsmoothed even sequence and its
$p^2/4+1$ stage count; their §2.1.1 gives the Euler count.
[Hairer, Nørsett and Wanner, §II.9, Theorem 9.3](https://doi.org/10.1007/978-3-540-78862-1)
explicitly distinguishes the odd-index expansion from the
even-index one and attributes the former to Gragg.
[Blanes, Casas and Murua, §9.1.1](https://doi.org/10.1017/S0962492923000077)
explain the doubled-state Strang interpretation for
Gragg's smoothed endpoint, crediting Hairer et al. for
the extended system. Our single-coordinate projection
is the unsmoothed one; smoothing would evaluate the
endpoint derivative too. No literature-priority claim
is made. The result here is an explicit odd/even
all-tree proof with paid denominator support and a
unit certificate of the exact order.
