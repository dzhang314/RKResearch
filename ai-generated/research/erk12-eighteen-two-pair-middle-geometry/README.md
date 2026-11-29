# Exact middle geometry in the two-pair width-eighteen ERK12 chart

**Scope.** Work with a strict real order-twelve tableau at width eighteen,
with all ordinary output weights nonzero, in the
[two literal pair chart](../erk12-eighteen-aligned-endpoint-fit/README.md#3-the-rank-four-two-mask-survivor-has-a-forced-literal-placement).
This covers both possible quadratic-dirt patterns in that chart, but
not the separate three-dimensional core. It shows that all physical
rows 4 through 15 carry a genuine head read. The only middle clock
collisions are genuine doubles at **every** common root of the actual
head denominator and the fixed Lobatto polynomial. There are at most
two such common roots, and the complete signed middle measure has
the explicit form below. The coprime case also obeys a pair of exact
five-dimensional causal cut flags. These are necessary conditions,
not a proof of complete exclusion or a tableau construction.

## 1. Ingress and the true grade-four localized test

Write $C=\operatorname{diag}(c)$, $B=\operatorname{diag}(b)$,
$P_k=\mathbb R[X]_{\leq k}$. The two masks span $U=F_3$,
are literal pairs with opposite output weights within each,
and occupy exactly physical coordinates $2,3,16,17$.
The physical origin and terminal have clocks 0 and 1,
weights $1/42$, and $A_{18,1}=0$ by the
[endpoint detector](../erk12-eighteen-weighted-fibre-detector/README.md).
The actual grade flags, with the head cleared on both masks, are
\[
 F_4=U+w P_1(c),\quad F_5=U+wP_2(c),\quad F_6=U+w P_3(c),
 \quad \operatorname{Ann}(E_6)=BF_5 .
\]
In particular $w$ is zero at both individual endpoint rows and all
four physical mask rows. There are at least ten effective head
labels, as in the endpoint detector. The literal endpoint pair
gives on the twelve physical middle rows
\[
          D(c_i)=w_i q(c_i),\qquad \deg q\leq 2,\qquad
          D=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
Here $q\ne0$ since otherwise all middle clocks would be among the
five roots of $D$. The true weighted reverse is of ordinary order
twelve in this branch, as proved in the
[rank-four reverse argument](../erk12-eighteen-unaligned-backward/README.md).
Its pure flag agrees through $F_6$: inclusion and equality
through $F_5$ are part of that proof; the last equality follows
from both grade-six flags being the clock advance of the common $F_5$.
The reverse advance in the original physical indexing is
$A^\dagger=B^{-1}A^{\mathsf T}B$.

The seven-node Lobatto grid is $\{0,1\}\cup Z(D)$; it is
an exact ordinary scalar quadrature through degree eleven,
with endpoint weights $1/42$ and interior weights denoted
by $\omega_\xi>0$. For this use its exactness also follows
by division by $X(1-X)D$: the quotient has degree at most
four and the integral of that part is zero by the
$X(1-X)$ orthogonality of $D=L'_6/42$.
At any root $\xi$ of $D$ the square
$X(1-X)(D/(X-\xi))^2$ has strictly positive integral and
is supported on that root alone on the grid.
All five roots are simple and interior by the ordinary
Legendre root theorem.

On a middle fibre there are at most two physical rows, and any
two have different $w$ reads. Indeed on that fibre the numerical
$E_6$ bank reads span at most $1,w$, since $U$ has already
been cleared there. A nonzero annihilator supported on that
middle fibre cannot come from $BwP_2(c)$: its coefficient
would vanish on all other effective labels, more than two.
It cannot come from $BU$ either, whose support is disjoint.
Thus no annihilating contrast exists on the middle fibre.
This also works if mask or actual endpoint stages share its clock.
At a clock with $q\ne0$ the reads are fixed by $D=wq$, so
such a middle fibre is a singleton.

Fix any common root $\alpha$ of $D,q$ and put
\[
 P=D/(X-\alpha),\qquad Q=q/(X-\alpha).
\]
The actual vector $E=P(c)-wQ(c)-u$ is a genuine grade-four
pair with scalar model $P$ for the unique $u\in U$ that
clears its mask reads. This uses $\deg Q\le1$ in the full
actual $F_4$ above, not a new model convention. Its numerical
support is confined to literal endpoints and to the physical
middle rows at clock $\alpha$. In particular it is zero at
other common roots too: the relation $(c_i-\alpha)(P(c_i)-
w_iQ(c_i))=0$ applies there. At the endpoint rows its
reads are $P(0),P(1)$.

Let sums with subscript $\alpha$ run only over the middle
rows of that clock. Testing $X(1-X)E$ and $X(1-X)E^2$ by the
actual ordinary output, and evaluating the scalar integrals on
Lobatto, gives
\[
 \sum_\alpha b_i E_i=\omega_\alpha P(\alpha),\qquad
 \sum_\alpha b_i E_i^2=\omega_\alpha P(\alpha)^2.
\]
These have actual costs six and ten, and
$P(\alpha)=D'(\alpha)\ne0$ and $\alpha(1-\alpha)\ne0$.
The separate grade-eight test $Ew$, whose model is zero,
gives $\sum_\alpha b_iE_iw_i=0$. At least one middle row
at $\alpha$ therefore exists.

At the first such row the strict original $A(CE)$ reads
zero: the origin coordinate has been cleared by $C$, all
mask rows have been cleared by $u$, and the literal terminal
or any later middle peer cannot be a predecessor. Its genuine
grade-six primitive model at $\alpha$ is
$\int_0^\alpha XP(X)\,dX\ne0$, by the fixed omitted-factor
gate. Consequently $w$ at that first row is nonzero, since
all genuine $F_6$ would otherwise vanish there.
In reverse use the genuine $(I-C)E$ and $\int_\alpha^1
(1-X)P(X)\,dX$ at the last such physical row. The same scalar
gate applies to $1-\alpha$: $D(1-X)=-D(X)$, so
$P(1-X)=D(X)/(X-(1-\alpha))$. The last row's $w$ is likewise
nonzero. If the fibre had just one row, its nonzero first
$E$ moment and the zero $Ew$ moment would instead force
$w=0$. Thus it has exactly two **genuine middle** rows with
nonzero, distinct reads; both $E_i$ are nonzero too, by the
same two moments. This argument includes $Q(\alpha)=0$
(a double root of $q$), and includes mask clock collisions.
There is no assumption about weights sharing their sign.

The accompanying independent scalar replay checks the special
omitted-factor gate used here (a quartic quotient of $D$),
with exact polynomial normalization and a degree-preserving
split prime. The chart argument is written, not formalized in Lean.

## 2. Exact signed measure, including a repeated denominator root

Let $g=\gcd(D,q)$ be monic, $s=\deg g$, $D_0=D/g$, $q_0=q/g$,
and $H=\prod_\lambda(X-\lambda)$ be the monic hull of the distinct
physical middle labels. The preceding result gives
$\deg H=n=12-s\in\{10,11,12\}$, independent of any possible
coincidences with physical mask or endpoint labels.
At a middle label define actual pooled moments
$M_j(\lambda)=\sum_{c_i=\lambda,\ 4\le i\le15}b_i w_i^j$.

The true head moment tests give $\sum_\lambda M_1(\lambda)\lambda^k=0$
for $0\le k\le8$ and $\sum_\lambda M_2(\lambda)\lambda^k=0$
for $0\le k\le5$, exactly as in the weighted fibre detector.
The ends and masks contribute zero to both. By interpolation,
\[
    M_1(\lambda)=R(\lambda)/H'(\lambda),\quad \deg R\le2-s,\qquad
    M_2(\lambda)=S(\lambda)/H'(\lambda),\quad \deg S\le5-s .
\]
For clarity, this interpolation claim follows from
$\sum_{\lambda} F(\lambda)/H'(\lambda)=0$ for $\deg F\le n-2$,
by taking the coefficient of $X^{n-1}$ in Lagrange interpolation.
The displayed families have exactly the dimensions of the
Vandermonde nullspaces, so are the whole nullspaces.

At $\lambda\notin Z(g)$, divide $D=wq$ by $g$ and multiply
by $bw$ locally to get $D_0 M_1=q_0 M_2$. At a common root
$\alpha$, the just-proved $Ew$ test gives $P(\alpha)M_1(\alpha)
=Q(\alpha)M_2(\alpha)$, and
$P(\alpha)=g'(\alpha)D_0(\alpha)$,
$Q(\alpha)=g'(\alpha)q_0(\alpha)$. This gives the same
identity even when $Q(\alpha)=0$. Its total degree in the
barycentric numerators is at most $7-2s<n$, so
$D_0 R=q_0 S$ as polynomials. The two divided polynomials
are coprime because $D$ is squarefree. The degree cap on $S$
gives the exact normal form
\[
 R=\kappa q_0,\qquad S=\kappa D_0,\qquad \kappa\ne0 .
\]
Indeed some noncommon singleton is head active because
there are at least ten effective labels and $s\le2$.
Its actual nonzero weight makes its first moment nonzero.

A noncommon middle label cannot be a root of $q_0$, since
$D=wq$ and $D_0,q_0$ are coprime. Nor can it be a root of $D_0$:
then the singleton has $w=0$, contrary to
$M_1=\kappa q_0/H'\ne0$. Thus **all twelve physical middle
reads are head active**, and no middle label is a root of
$D_0$. At every noncommon physical middle row the actual
weight is
\[
                 b_i=\frac{\kappa q_0(c_i)^2}{D_0(c_i)H'(c_i)}.
\]
At a common label the first local $E$ moment gives instead
\[
       M_0(\alpha)=\omega_\alpha+
                  \frac{\kappa q_0(\alpha)^2}{D_0(\alpha)H'(\alpha)}.
\]
Equivalently the pooled middle rule is the sum of those
$b$-formula weights at **every** $H$ label and the genuine
Lobatto masses at the common labels. Within a genuine common
pair there is a useful exact local diagonal splitting:
the clean vector
$r_i=E_i/P(\alpha)=1-(q_0(\alpha)/D_0(\alpha))w_i$
has $B$-norm square $\omega_\alpha$ and is $B$-orthogonal
to $w$ there, while the head square is
$\kappa D_0(\alpha)/H'(\alpha)\ne0$. This is a local
bilinear splitting, not a causal reordering or pruning.

Since both mask ordinary pools cancel and the endpoint weights
are the physical Lobatto weights, the residual middle rule
after subtraction of the common masses is exact for the
$5-s$ positive Lobatto masses at the roots of $D_0$ through
degree eleven. Apply this equality to the Lagrange
polynomials of $H$ (degree $n-1\le11$). Multiplication by
$D_0 H'$ gives, first on the $n$ actual labels and then as
a polynomial identity by the degree bound, the comparison
\[
 \kappa q_0(X)^2
 =-\sum_{\xi\in Z(D_0)}\omega_\xi H(\xi)\frac{D_0(X)}{X-\xi}.
\]
In particular
$-\omega_\xi H(\xi)D'_0(\xi)=\kappa q_0(\xi)^2$
at each noncommon Lobatto root. This fixes the signs of $H$
there in an alternating pattern. No physical time versus
clock ordering has been assumed.

For the single-dirt branch, the earlier
[endpoint analysis](../erk12-eighteen-single-dirty-pair-endpoints/README.md)
gives $c_4-c_{15}=1/2$. The fixed $D$ has no two roots differing
by $1/2$: the two degree-preserving split polynomials
$D(X)$ and $2^5D(X-1/2)$ have disjoint roots modulo 181.
Thus at least one of these two actual boundary head rows
is not at a common root. This does not force $q$ to be coprime.

## 3. Two exact causal flags in the coprime branch

Here $s=0$ and all twelve middle clocks $x_1,\ldots,x_{12}$
(in actual chronology) are distinct, avoid $D=0$, and have
$q(x_i)\ne0$. Let $M$ be the literal middle submatrix of $A$,
and $\mathcal T=\operatorname{diag}(q(x_i))\,M\,
\operatorname{diag}(q(x_i))^{-1}$.
For computations treat any polynomial of degree at most
eleven as its reads on these twelve actual nodes.

For every $\Pi\in P_7$, choose the unique $f\in P_5$ with
$f(0)=0$ and $f(\xi)=\Pi(\xi)/q(\xi)$ at the five $D$
roots in the fixed model. Then $\Pi=qf+Dv$, $\deg v\le2$.
The actual grade-five vector $f(c)+w v(c)$, subtracting
its two mask reads by $U$, has physical origin zero and
middle reads $\Pi/q$. Its terminal read does not affect
a middle advance. The true $F_6$ representation of that
advance proves
\[
             \mathcal T \Pi=q\,J f+D\,v_3,\qquad \deg v_3\le3
\]
as the unique polynomial of degree at most eight giving
these actual transformed middle reads, where $J f=\int_0^X f$.
Hence on the five model nodes the projected transform is
the fixed matrix $\mathcal J_0$ which integrates $f$ from
zero after the stated anchor interpolation. The reflected
statement uses the middle adjoint, anchor $f(1)=0$, and
$\mathcal J_1 f=\int_X^1 f$. Its terminal in the reflected
indexing is the old origin, which never affects a middle
advance. These are actual grade-five-to-six tests, not
extrapolation of a numerical grade-seven bank.

Let $H_m^+=\prod_{i\le m}(X-x_i)$ and
$H_m^-=\prod_{i>12-m}(X-x_i)$. For $4\le m\le7$ the strict
support property forces, as subspaces of values on $Z(D)$,
\[
 \mathcal J_0\bigl((H_m^+/q)P_{7-m}\bigr)
       =(H_{m+1}^+/q)P_{7-m},\qquad
 \mathcal J_1\bigl((H_m^-/q)P_{7-m}\bigr)
       =(H_{m+1}^-/q)P_{7-m}.
\]
For example a genuine forward input $\Pi=H_m^+p$ vanishes
on the first $m$ actual middle rows, and its advance has
one more chronological zero. The transformed polynomial
has degree at most eight, so is divisible by $H_{m+1}^+$
with quotient of degree at most $7-m$. This gives inclusion
first. $\mathcal J_0$ is invertible, since a primitive of
an anchored $f\in P_5$ is divisible by $X^2$ and cannot
add five distinct nonzero roots unless zero. The two
evaluation rooms have the same dimension $8-m$ because
no physical middle label meets a $D$ root. This proves equality.
The reflected proof uses the double root at 1 instead.
These flags are suitable small exact tests; they do not by
themselves assert a solution or exclude all chronologies.

For the positive five-point Lobatto form
$\langle u,v\rangle_\omega=\sum_{\xi\in Z(D)}\omega_\xi u_\xi v_\xi$,
the two fixed matrices are adjoints, by exact integration
by parts on the two differently anchored interpolants
(degree at most eleven for each integrand; endpoint terms
in the quadrature vanish). In addition, as operators on
these node values,
\[
 \mathcal J_0+\mathcal J_1
   =1\otimes_\omega 1 - L_6\otimes_\omega L_6 .
\]
In fact passing from the anchored $f(0)=0$ interpolant to
the $f(1)=0$ interpolant subtracts $f(1)D$.
The sum of the two integrals is
$\int f+f(1)(L_6-1)/42$ on the model nodes.
Lobatto exactness gives
$\int f=\langle f,1\rangle_\omega+f(1)/42$ and
$0=\int f L_6=\langle f,L_6\rangle_\omega+f(1)/42$,
which is precisely the stated rank-two identity.


The two displayed causal flags are **dual, not independent**.
Put $U_m=(H_m^+/q)P_{7-m}$ and
$V_k=(H_k^-/q)P_{7-k}$ as model-node rooms.
The weight identity in §2 says
$\omega_\xi H(\xi)/q(\xi)^2=-\kappa/D'(\xi)$.
Consequently for $4\le m\le7$,
\[
 \bigl((H_{m+1}^+/q)P_{7-m}\bigr)^\perp=V_{11-m},
 \qquad U_m^\perp=(H_{12-m}^-/q)P_{m-4}.
\]
Indeed the two hull factors in each pairing multiply to $H$,
and the remaining polynomial has degree at most three.
Barycentric sums on the five roots of $D$ therefore vanish.
The dimensions are complementary. The fixed positive
adjunction shows that the ordered forward equality for $m$
is equivalent to the reverse one for $11-m$. In particular
a dimension count cannot debit these flags twice.

