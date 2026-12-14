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

### A complete linear test for all mixtures of these endpoints

Use a nonzero commutative unital ring inverting $p!$ and each branch
denominator.
Let $e_k$ be the weighted moments of signed Euler $\eta$, and $m_j,E_j,O_j$
those of $h^2$ on implicit, even explicit and odd explicit midpoint.
For $p=1$ only consistency is needed. Otherwise first add
$$
 O_1(F_1-X_1)+4E_1(2F_2-F_1-X_2)
 \tag{8}
$$
to the combination, where $F_n,X_n$ denote forward Euler and explicit
midpoint. Both parentheses vanish by the literal rows. This sets
$O_1=E_1=0$. Without normalization even the order-four combination
$(4X_4-2F_2+F_1)/3$ has $E_1=1/12$.

**Criterion.** Through order $p$ require total weight one and, after (8),
$$
 e_k=0\ (1\le k<p),\qquad m_j=E_j=0\ (1\le2j<p),\qquad
 O_j=0\ (1\le2j\le p).
 \tag{9}
$$
These conditions suffice by the degree bounds: through $p$, (1) divides
only by integers through $p$ and powers of two. For necessity put
$C\coloneqq\operatorname{diag}(A\mathbf1)$ and $\mathbf g\coloneqq2A^2\mathbf1-C^2\mathbf1$.
Use only the following time-dependent linear tests on each branch:
$$
 T_q\coloneqq\mathbf b^{\mathsf T}\!A^{q-1}\mathbf1,\quad
 P_q\coloneqq\mathbf b^{\mathsf T}\!A^{q-3}\mathbf g\ (q\ge3\text{ odd}),\quad
 H_q\coloneqq\mathbf b^{\mathsf T}\!A^{q-4}C\mathbf g\ (q\ge4).
 \tag{10}
$$
Their weighted targets are $1/q!,0,0$: the latter two compare the
order-three trees after unary extensions, attaching a leaf at the root
before the extensions for $H_q$.

After consistency, $T_2$ forces $e_1=0$. At $q\ge3$ only the following
moments can be new. Brackets denote coefficients on that moment.
$$
\begin{array}{c|ccc}
 & [T_q] & [P_q]/[T_q] & [H_q]/[T_q]\\\hline
 e_{q-1} &(-1)^{q-1}/q&q/(q-1)&q(q-3)/((q-1)(q-2))\\
 m_j\ (q=2j+1)&1/(4^j q)&q/(q-2)&q/(q-2)\\
 E_{(q-1)/2}\ (q\text{ odd})\text{ or }O_{q/2}\ (q\text{ even})
 & D_q&q/(q-1)&0
\end{array}
\tag{11}
$$
Omit unused tests. Indeed, with $R=1+\sum_{q\ge1}T_q z^q$, Euler gives
$(1+\eta z)R'=R$ and $\mathbf g=-\eta A\mathbf1$, hence
$P_q=-\eta T_{q-1}$ and $H_q=-2\eta T_{q-1}-\eta^2 T_{q-2}$.
Implicit midpoint gives $(1-h^2 z^2/4)R'=R$ and
$\mathbf g=(h^2/4)\mathbf1$, so both values equal $(h^2/4)T_{q-2}$.

For explicit midpoint, $q!T_q=\prod_{1\le a<q,\ a\equiv n\pmod2}(1-a^2h^2)$:
over $\mathbb Q$ the degree bound in $h^2$ equals the number of factors,
each $a$-stage endpoint gives a root by depth, and the constant is one.
The identity descends through $\mathbb Z[1/n]$. Thus the leading coefficient
$D_q$ of $T_q$ for parity opposite $q$ is a unit, and $D_q/D_{q-2}=-(q-1)/q$.
Here $\mathbf g$ is zero at even indices and $-h^2$ at odd ones; each row
switches parity, giving $P_q=-h^2 T_{q-2}$ and $H_q=0$ on this class.

At odd $q$, subtract $q/(q-1)$ times the tall residual from $P_q$'s
residual to isolate the implicit moment by a unit. Then $H_q$ isolates
Euler for $q\ge4$ and $T_q$ finishes. At $q=3$ the explicit moment already
vanishes by (8). This proves (9) by induction.

**Sharp test count.** For $p\ge3$ the span of the tree-weight profiles of these endpoints
through $p$ has a basis of $2p-3+\lfloor(p-1)/2\rfloor$ complete endpoints:
$F_1,\ldots,F_p$, implicit levels $1,\ldots,\lfloor(p-1)/2\rfloor$ and
$X_3,\ldots,X_{p-1}$. Indeed total weight and (9) omitting $E_1,O_1$
determine the tree weights and conversely by the same unit pivots on differences.
The coordinate matrix of these endpoints is block triangular. Euler gives a
Vandermonde block and implicit a positive-power Vandermonde block.
In each explicit parity, (8) gives entries $s(s^{j-1}-s_*^{j-1})$,
$s=1/n^2$, $s_*=1/4$ even or $1$ odd. Factoring $s(s-s_*)$ leaves monic
degrees $j-2$. All pivots are units by the gap factorizations above.
The tests in (10) give exactly that many independent coordinates.

### Optimality among complete Euler branches

For stage counts here work over the reals and pool equal levels.
A class active after (8) with $K$ vanishing positive moments needs at
least $K+1$ nodes: otherwise its first as-many positive moments as nodes
give an invertible Vandermonde system times a nonsingular diagonal.

Hence active Euler needs $p$ signed nodes at least. Forward stages
$(1+z/n)^i$, $0\le i<n$, and backward stages $(1-z/n)^{-i}$, $1\le i\le n$,
are distinguished by their root or pole and multiplicity except at
the shared origin. Thus $k$ forward and $l$ backward levels cost at least
$\mathbf1_{k>0}+k(k-1)/2+l(l+1)/2$. For $k+l\ge p$ this minimizes at
$1+\lfloor p^2/4\rfloor$, with consecutive smallest levels and forced
Lagrange weights: split (7) at odd $p\ge3$, $(r,r)$ or $(r+1,r-1)$ at
$p=2r$, either Euler at $p=1$.

This lower bound survives (8). The origin was already available if
a forward level was added. The only other possible new stage, in $F_2$,
occurs in $X_2$. If that level was absent, introducing $F_2$ requires an
original even $X_n$, $n\ge4$. Its stage $1+2z/n+2z^2/n^2$ differs from
every Euler stage and pays for the missing one.

At odd $p=2r-1\ge3$, exact order requires Euler or odd explicit:
the other classes would also pay $p+1$. Odd explicit needs $r$ levels
and only its shared origin could be added. Thus the minimum is
$1+r(r-1)$. At even $p=2r$ implicit needs $r$ levels when active.
Its distinct stages $(1+z/(2n))^i/(1-z/(2n))^{i+1}$ match Euler only at
$i=0$, the first backward stage of level $2n$. Odd explicit costs at least
$1+r(r+1)$, even explicit at least $1+r^2$ less at most the one added stage,
by the [parity count](paid-midpoint-extrapolation/ENDPOINT-ARCHITECTURE.md).
None beats pure implicit midpoint at $r(r+1)/2$. These minima allow
literal sharing, not arbitrary stage weights or tableau changes.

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
