# One polynomial proof for midpoint extrapolation

Unsmoothed explicit midpoint and implicit midpoint extrapolation use the
same centered finite difference. It gives the order of both tableaux
directly from the rooted tree equations. The explicit case needs two
stage polynomials, one for each parity; the implicit case needs only one.

## The shared stage calculation

Work over $\mathbb Q$ in this section. For $d\ge0$, define
$U_d$ by the form and identity
$$
 U_d(X,\delta)\coloneqq
 \sum_{k=0}^{\lfloor d/2\rfloor}u_{d,k}\delta^{2k}X^{d+1-2k},
 \qquad
 U_d(X+\delta/2,\delta)-U_d(X-\delta/2,\delta)=\delta X^d .
 \tag{1}
$$
The centered difference of $X^j$, divided by $\delta$, starts with
$jX^{j-1}$; the remaining terms lower the $X$ exponent by positive
even increments and increase the $\delta$ exponent accordingly.
Triangular elimination determines the coefficients. In particular,
$U_d(0,\delta)=0$ and $U_d(X,0)=X^{d+1}/(d+1)$.

For an [explicit branch](paid-midpoint-extrapolation/PAID-MIDPOINT-EXTRAPOLATION.md#literal-stages-and-denominators),
let $h=1/n$ and $X=jh$. The stage row uses opposite-parity
samples. On the monomial $X^d$, its value is
$$
\begin{aligned}
 j=2i:\quad 2h\sum_{k=0}^{i-1}((2k+1)h)^d
   &=U_d(X,2h),\\
 j=2i+1:\quad h\,0^d+2h\sum_{k=1}^{i}(2kh)^d
   &=U_d(X,2h)-\tfrac12\bigl(U_d(h,2h)+U_d(-h,2h)\bigr).
\end{aligned}
\tag{2}
$$
For the even row, telescope (1) from $0$ to $X$. For the odd row,
telescope from $-h$ to $X$ and subtract half of the interval
centered at zero. Here $0^0=1$ is the constant monomial's value.
The branch output is the row $j=n$ without a derivative evaluation
at the endpoint.

For an [implicit branch](dirk12-factorial-midpoint-21/MIDPOINT-EVEN-FAMILY.md#actual-rooted-upper-proof-by-homogeneous-midpoint-primitives),
let $X=(i+1/2)h$. Telescoping the earlier full intervals and adding the
half interval at $X$ gives
$$
 h\sum_{k=0}^{i-1}((k+1/2)h)^d+\tfrac h2 X^d
   =\tfrac12\bigl(U_d(X+h/2,h)+U_d(X-h/2,h)\bigr).
 \tag{3}
$$
The output uses full intervals and gives $U_d(1,h)$.

## From stage polynomials to order

The row formulas are even in $h$, and are homogeneous of degree $d+1$
when $X$ and $h$ each have degree one. Their value at $h=0$ is the
primitive of $X^d$ from zero. Factors $h^{2k}$ pass through the rows
because $h$ is constant within each branch.

Induct on the rooted tree $t$. The leaf has stage polynomial $1$.
Apply a stage row to each child's polynomial, then multiply the
results. For the explicit method this uses the opposite-parity
polynomial for each child; the implicit method has no parity distinction.
The stage polynomial is homogeneous of degree $|t|-1$, with value
$|t| X^{|t|-1}/t!$ at $h=0$. Indeed the primitive of the child
polynomial at $h=0$ is $X^{|u|}/u!$, where $u$ is that child's
tree. The branch output is therefore a polynomial in $h^2$ with
constant term $1/t!$.

For implicit and even explicit endpoints the output primitive before
setting $X=1$ has a factor $X$. Its degree in $h^2$ is at most
$\lfloor (|t|-1)/2\rfloor$. An odd explicit endpoint can also have
a term independent of $X$, giving degree at most
$\lfloor |t|/2\rfloor$.

For explicit order $p$ use the positive levels $n\le p$ of the same
parity as $p$, with $r=\lceil p/2\rceil$ levels. For implicit order
$p=2r$ use $n=1,\ldots,r$. In each case the degree is below $r$
for $|t|\le p$, so the evaluation-at-zero weights on $1/n^2$,
$$
 \lambda_n\coloneqq\prod_{m\ne n}\frac{n^2}{n^2-m^2},
 \tag{4}
$$
give all the elementary weights $1/t!$. The explicit branches
share their initial stage, whose tree value is $1$ for a leaf and
zero otherwise. Counting $n-1$ further stages per branch gives
$1+\lfloor p^2/4\rfloor$ stages. The implicit branches use
$r(r+1)/2$ stages.

## Coefficient rings

The proof polynomials need only be defined over $\mathbb Q$. The
literal tableau entries lie in $\mathbb Z[1/p!]$. For the explicit
method, the branch denominators divide $n\le p$; the other
denominators in (4) factor as
$4((n-m)/2)((n+m)/2)$, with both half-factors of absolute value
at most $p$. If a difference occurs, $2$ is already invertible.
For the implicit method the branch denominators divide $2n\le p$,
and the two factors of $n^2-m^2$ have absolute value at most $p$.
The cleared tree identities descend through
$\mathbb Z[1/p!]\subset\mathbb Q$, then pass to every unital base
change. No odd-order implicit construction is inferred.

The separate first unpaid tall conditions in the two linked proofs
give exact order over every nonzero target ring. The implicit note
also retains its sharper literal single-factorial denominator bound,
its lower bound, and its rigidity result.

## Forward and backward Euler use a signed mesh

The same primitive gives an exact order-$p$ ordinary DIRK family with
$1+\lfloor p^2/4\rfloor$ stages over every nonzero commutative unital
ring with $p!$ invertible. For $p=1$ this is forward Euler.

For $n$ positive substeps, put
$$
 h\coloneqq 1/n,\qquad
 \eta\coloneqq\begin{cases}h&\text{forward Euler},\\-h&\text{backward Euler}.\end{cases}
 \tag{5}
$$
The sign specifies which end of each interval supplies the derivative.
A forward row at $X=jh$ uses the samples at $0,h,\ldots,(j-1)h$.
A backward row at $X=(j+1)h$ uses $h,2h,\ldots,(j+1)h$, including
its own sample. The coefficients are all $h$. Telescoping the centered
difference (1) gives the same formula in the signed variable:
$$
 U_d(X-\eta/2,\eta)-U_d(-\eta/2,\eta).
 \tag{6}
$$
For the forward row the cell boundaries run from $-h/2$ to $X-h/2$;
for the backward row they run from $h/2$ to $X+h/2$. In both cases the
width is $h$ since $U_d$ is even in its width. The forward output
extends its row formula to $X=1$ without a new derivative evaluation.
The backward output is its last stage.

Expression (6) is homogeneous of degree $d+1$, is divisible by $X$,
and at $\eta=0$ gives the primitive from zero of $X^d$. The same rooted
induction therefore gives, for each tree $t$, **one** polynomial in
signed $\eta$ for both branch types. Its degree is at most $|t|-1$
and its constant term is $1/t!$. Extrapolate to $\eta=0$ on the $p$
signed nodes given by forward levels $1,\ldots,r$ and backward levels
$1,\ldots,\ell$, where
$$
 r\coloneqq\lceil p/2\rceil,\qquad \ell\coloneqq\lfloor p/2\rfloor .
 \tag{7}
$$
The differences between nodes have numerator $\pm(n-m)$ or
$\pm(n+m)$ over $nm$. For opposite signs $n+m\le r+\ell=p$.
Thus the literal tableau lies in $\mathbb Z[1/p!]$, and its cleared
order conditions descend as before. Only the forward origins are
shared. This gives $1+r(r-1)/2+\ell(\ell+1)/2=1+\lfloor p^2/4\rfloor$
stages. For $p\ge2$ the method has both zero and nonzero diagonal
entries, so is neither explicit nor singly diagonally implicit.

For exact order, the branch stability series is
$(1+\eta z)^{1/\eta}$. Its factorial-scaled tall weight of order $p+1$
is $\prod_{j=0}^{p}(1-j\eta)$, with leading coefficient $(-1)^p p!$.
The interpolation value of $\eta^p$ at zero is
$(-1)^{p+1}\prod_i\eta_i$, by subtracting the monic node polynomial.
The cleared first unpaid tall residual is therefore
$-p!\prod_i\eta_i=(-1)^{\ell+1}\binom p r$. This is a unit in
$\mathbb Z[1/p!]$, so exactness does not require $(p+1)!$ invertible.
This construction does not improve the unrestricted DIRK stage bounds.

### Optimality among complete Euler branches

Within this construction, the width is optimal over the reals even
with arbitrary endpoint weights. The scaled tall weights of orders
$1,\ldots,p$ are polynomials in $\eta$ of successive degrees
$0,\ldots,p-1$ with nonzero leading coefficients. Thus the weights
must evaluate every polynomial of degree below $p$ at zero. With
fewer than $p$ distinct nonzero nodes, their monic node polynomial
would contradict that identity. Repeated levels can be combined
before counting.

The scalar linear equation distinguishes all derivative stages except
the common forward origin. Forward stage values are $(1+z/n)^j$
for $0\le j<n$; for $j>0$ their root and degree determine $n,j$.
Backward stage values are $(1-z/n)^{-j}$ for $1\le j\le n$; their
pole and its order determine $n,j$. Consequently $k>0$ forward
and $\ell$ backward levels cost at least
$1+k(k-1)/2+\ell(\ell+1)/2$, attained with consecutive smallest
levels of each sign. Without forward levels the cost is at least
$\ell(\ell+1)/2$. These costs have minimum $1+\lfloor p^2/4\rfloor$
subject to $k+\ell\ge p$, attained with exactly $p$ levels.

For odd $p\ge3$ the optimal split is (7). For even $p=2r$ the
splits are $(r,r)$ and $(r+1,r-1)$; for $p=1$ either Euler method
is optimal. Once the levels are fixed, the Lagrange weights are
forced. This count allows literally identical stages to be merged,
but does not cover independent stage weights or arbitrary tableau
transformations.

### Mixing Euler and implicit midpoint endpoints cannot improve these counts

Over the reals, the tall and bushy conditions force separate mesh
moments for the two types of branches. After pooling identical
levels of each type, define
$$
 e_k\coloneqq\sum_i\lambda_i\eta_i^k,\qquad
 m_j\coloneqq\sum_i\mu_i h_i^{2j},
 \tag{8}
$$
where $\lambda_i$ and $\mu_i$ are the complete-endpoint weights for
Euler and midpoint. Consistency is $e_0+m_0=1$.
At even size $2j$, once the lower moments have vanished, only
$e_{2j-1}$ can enter the tall equation, with coefficient
$-(2j-1)!$. At odd size $q=2j+1$, the factorial-scaled tall and bushy
equations have the following coefficients on $(e_{2j},m_j)$:
$$
 \begin{pmatrix}
 (2j)! & (2j)!/4^j\\
 q B_{2j} & q(2^{1-2j}-1)B_{2j}
 \end{pmatrix}.
 \tag{9}
$$
Here $B_k$ denotes the $k$th Bernoulli number, the coefficient
of $T^k/k!$ in $T/(e^T-1)$. The tall row follows from the Euler
falling product and the leading mesh term
$h^{2j}z^q/(4^j q)$ in the midpoint stability logarithm. For the
bushy row the Euler exponential quadrature is
$((e^z-1)/z)(\eta z/(e^{\eta z}-1))$. Midpoint quadrature is
twice forward Euler quadrature at half mesh minus forward Euler
quadrature at full mesh, giving the second coefficient.

The determinant in (9) is
$(2j)!qB_{2j}(2^{-2j}-1)\ne0$. To see the nonvanishing, the coefficient
$c_j$ of $z^{2j}$ in $W(z)=z\coth z$ satisfies $c_1=1/3$ and
$(2j+1)c_j=-\sum_{i=1}^{j-1}c_i c_{j-i}$, from
$zW'=W+z^2-W^2$. The terms of each sum have the same sign by induction,
so $c_j$ alternates in sign and is nonzero.
Since $B_{2j}=(2j)!c_j/2^{2j}$, induction on the order gives exactly
$e_k=0$ for $1\le k<p$ and $m_j=0$ for
$1\le j\le\lfloor(p-1)/2\rfloor$. These conditions also suffice by
the profile degree bounds above. The moment separation holds in
characteristic zero; no positive-characteristic lower bound is
asserted here.

If an active Euler component had only $a<p$ signed levels, the first
$a$ positive-index moment equations would give an invertible
Vandermonde system after multiplying each column by its nonzero
node. Thus all its weights would be zero, even if its total mass
$e_0$ were allowed to vanish. The presence of midpoint stages cannot
identify two distinct Euler stages. Hence an active Euler component
alone costs at least $1+\lfloor p^2/4\rfloor$ stages. At even order
pure midpoint is cheaper. At odd order $p=2r-1$, a midpoint-only
combination that satisfies order $p$ already satisfies order $p+1$:
both orders have the same mesh-degree bound $r-1$. Therefore a
mixture cannot beat signed Euler for **exact** odd order within
this complete-branch architecture.

## The same rooted induction in a dense-output lift

The [width-one dense-output lift](moenius-localized-upper/README.md)
shares the rooted-profile induction, without using the centered
finite difference. If the old dense output row is exact through
size $k$, append $k+1$ rows evaluating it at distinct sites $\xi_i$.
For a tree $t$ of size at most $k+1$, every child is within the old
budget, so the new Butcher weight vector has entry
$(|t|/t!)\xi_i^{|t|-1}$. Integrating the cardinal interpolant gives
the exact output $\theta^{|t|}/t!$. This requires the integers
through $k+1$ and the site differences to be units. The published
grid $i/p$ also requires $p$ to be a unit. The
[wider lift](moenius-finite-upper-refinement/README.md) uses a
different linear correction for children above the old order;
the width-one induction alone does not pay for them.
