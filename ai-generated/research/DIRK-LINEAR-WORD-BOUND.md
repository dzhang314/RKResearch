# Time-dependent linear equations already force the 874-stage DIRK bound

The [zero-stage bound](DIRK-ZERO-STAGE-ANCHOR.md) needs only the order
conditions for the bushy, tall, palm, and caterpillar trees. In
particular, a lower triangular Runge–Kutta tableau of order at least
256 on the time-dependent homogeneous linear systems described below
requires at least 874 stages. No nonlinear order condition is used.

More generally, let $p\ge28$, and suppose that the tableau satisfies
the denominator-cleared conditions through order $p$ for those four
classes. Over any nonzero commutative unital ring,
\[
 s\ge W_0(p)+14,\qquad
 W_0(p)\coloneqq\sum_{\substack{k\ge1\\8k^2-2\le p}}(p+4-8k^2).
 \tag{1}
\]
This is a written strengthening of the hypotheses. The
[existing Lean theorem](../lean/RKCert/ReviewedNative/DIRKAnchoredWindowStageBound.lean)
certifies the inequality under full rooted order.

## Proof

The tall condition makes $p!$ a unit. Reduce modulo a maximal
ideal and work over the resulting field, where every integer from
1 to $p$ is invertible. We count independent columns from the stage
equations and independent rows annihilating those columns.

**Forward count.** Put $C\coloneqq\operatorname{diag}(A\mathbf1)$.
Generate pairs from $(\mathbf1,1)$ by applying either $A$ to
the vector and formal integration $J$ from zero to the polynomial,
or $C$ to the vector and multiplication by $x$ to the polynomial.
The grade of a word is its length. Let $V_j$ be the vector
projection of the span of pairs of grade at most $j$, and $D_j$
the vectors paired with the zero polynomial in that span. The word
conditions say that on every such pair $(\mathbf v,f)$ through
grade $p-1$, $\mathbf b^{\mathsf T}\!\mathbf v=\int_0^1 f(x)\,dx$.

If $A$ has a zero row, the corresponding coordinate of every
vector in a pair is $f(0)$. If a polynomial $f$ of degree at most
$d$ has $f(C)\mathbf1\in D_j$, then $f(0)=0$ and $(\mathbf0,f)$
belongs to the span at grade $max(j,d)$. For $d>0$, write
$f(x)=xg(x)$. Multiplying by $x^i$ for $0\le i<d$ gives a
square shifted Cauchy system for the coefficients of $g$, with
entries $1/(i+\ell+2)$. The conditions $j+d\le p$ and $2d\le p$
pay for those moments and make the system invertible. For $d=0$,
$f(0)=0$ already suffices.

Apply the
[chronological rank argument](moenius-asymptotic-lower-refinement/README.md#proof)
to these word profiles. Its matrix estimate on $d+1$ independent
evaluation columns is
$d+1\le(2g+3)(2g+1)$, where $g\coloneqq\dim D_{j+1}-\dim D_j$.
The multiplication and integration errors lie in the next defect
space, because the paired words extend by one letter; this argument
only needs $d\le j+1$. With $d_k\coloneqq4k^2-1$, we get
$g\ge k$ whenever $d_k-1\le j\le p-d_k$ and $2d_k\le p$.

Stop at grade $H\coloneqq p-14$. As in the
[zero-stage layer count](DIRK-ZERO-STAGE-ANCHOR.md#2-count-the-forward-and-backward-directions),
the first layer loses 12 steps, the higher layers lose none, and
all contributing steps start at $j\ge2$. Thus
$\dim D_H\ge\dim D_2+W_0(p)-12$. Degree-14 polynomials supply
another 15 independent columns modulo $D_H$, within $V_H$.

**Backward count.** For $k\ge0$, use the column vectors
\[
 \mathbf r_k\coloneqq(k+1)A^{\mathsf T}(I-C)^k\mathbf b
                       -(I-C)^{k+1}\mathbf b.
 \tag{2}
\]
A paired word of grade at most $j$ satisfies
\[
 \mathbf r_k^{\mathsf T}\!\mathbf v
 = (k+1)\int_0^1(1-x)^k Jf(x)\,dx
   -\int_0^1(1-x)^{k+1} f(x)\,dx
 =0\qquad (j+k+2\le p).
 \tag{3}
\]
The last equality is formal integration by parts; $Jf(0)=0$
and the factor $(1-x)^{k+1}$ vanishes at 1. Define the increasing
sequence of subspaces by
\[
 \begin{aligned}
 R_0&\coloneqq\operatorname{span}\{\mathbf r_0\},\\
 R_{n+1}&\coloneqq R_n+A^{\mathsf T}R_n+(I-C)R_n
             +\operatorname{span}\{\mathbf r_0,\ldots,\mathbf r_{n+1}\}.
 \end{aligned}
 \tag{4}
\]
Since $A$ and $I-C$ send $V_j$ into $V_{j+1}$, $3$ gives
$R_n\subseteq V_j^\perp$ whenever $j+n+2\le p$.

For $n\ge1$, if $R_n=R_{n+1}$, then $R_n$ is invariant under
both operations in $4$ and contains $\mathbf r_1,\mathbf r_2$.
The [two-seed matrix lemma](../lean/RKCert/ReviewedNative/DIRKSeedReduction.lean)
uses only lower triangularity and this invariance to put
$(I-C)\mathbf b$ in $R_n$. But the first two bush conditions
give $\mathbf b^{\mathsf T}\!(I-C)\mathbf1=1/2$, so this is impossible
whenever $n+2\le p$. Hence $R_{12}$ has dimension at least
$11+\dim R_1$ and annihilates $V_H$. Adding the two counts gives
\[
 s\ge W_0(p)+14+\dim D_2+\dim R_1
 \tag{5}
\]
for a tableau with a zero row.

**Remove the zero-row assumption.** The vector
$2A^2\mathbf1-C^2\mathbf1$ is in $D_2$, since its paired
polynomial is zero. If it vanishes, its first component
$a_{11}^2$ vanishes, so the first row is zero. Otherwise append
an isolated zero stage with zero weight. The word conditions
are unchanged, and the existing nonzero defect direction pays
for the added stage in $5$. Each $\mathbf r_k$ is extended by
zero and its generated space keeps the same dimension. This
proves $1$, including $p=28$, for which the three counts are
$12+15+11=38$.

In either case, equality in $1$ over a field forces $R_1=0$.
Let $t$ be the last index with $b_t\ne0$, and write $c_t$
for the corresponding diagonal entry of $C$. The $t$-th
entries of $\mathbf r_0=\mathbf r_1=0$ give
$a_{tt}=1-c_t$ and $(1-c_t)^2=0$, hence $c_t=1$ and
$a_{tt}=0$. Over rings this terminal conclusion applies to
each residue-field image, with its own last nonzero weight.

## Which ODEs detect the conditions?

For nonnegative integers $a_0,\ldots,a_k$, use the chain
$y_i'=t^{a_i}y_{i+1}$ for $0\le i\le k$, with
$y_{k+1}'=0$, starting at $t=0$ with only $y_{k+1}=1$.
Successive integration gives a single monomial in the first exact
component. The RK stage equations can also be evaluated component
by component, even for an implicit tableau. In the first component,
the coefficient of $h^{k+1+\sum_i a_i}$ is
\$\mathbf b^{\mathsf T}\!C^{a_0}A C^{a_1}\cdots A C^{a_k}\mathbf1\$.
The exact coefficient is its paired iterated integral. Every word
appears this way, so one-step order at $t=0$ on these systems
gives all the required conditions over the reals.
