# Stage lower bounds from time-dependent linear equations

The [zero-stage bound](DIRK-ZERO-STAGE-ANCHOR.md) needs only the order
conditions for the bushy, tall, palm, and caterpillar trees. In
particular, a lower triangular Runge–Kutta tableau of order at least
256 on the time-dependent homogeneous linear systems described below
requires at least 874 stages. The same conditions also recover the
exact real minimum of 13 stages at order 11. Neither lower bound
uses a nonlinear order condition.

More generally, let $p\ge28$, and suppose that the tableau satisfies
the denominator-cleared conditions through order $p$ for those four
classes. Over any nonzero commutative unital ring,
$$
 s\ge W_0(p)+14,\qquad
 W_0(p)\coloneqq\sum_{\substack{k\ge1\\8k^2-2\le p}}(p+4-8k^2).
 \tag{1}
$$
The [Lean theorem](../lean/RKCert/ReviewedNative/DIRKAnchoredWindowStageBound.lean)
certifies this inequality under word order alone. The existing
full-order declarations are direct specializations of that theorem.
The [replay](AC-WORD-DIRK-874-REPLAY.json) records the word-only typed
bounds at orders 28, 30, and 256, with the earlier 871 and 874 audits
unchanged on Lean 4.34.1 and 4.36.0.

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
$$
 \mathbf r_k\coloneqq(k+1)A^{\mathsf T}(I-C)^k\mathbf b
                       -(I-C)^{k+1}\mathbf b.
 \tag{2}
$$
A paired word of grade at most $j$ satisfies
$$
 \mathbf r_k^{\mathsf T}\!\mathbf v
 = (k+1)\int_0^1(1-x)^k Jf(x)\,dx
   -\int_0^1(1-x)^{k+1} f(x)\,dx
 =0\qquad (j+k+2\le p).
 \tag{3}
$$
The last equality is formal integration by parts; $Jf(0)=0$
and the factor $(1-x)^{k+1}$ vanishes at 1. Define the increasing
sequence of subspaces by
$$
 \begin{aligned}
 R_0&\coloneqq\operatorname{span}\{\mathbf r_0\},\\
 R_{n+1}&\coloneqq R_n+A^{\mathsf T}R_n+(I-C)R_n
             +\operatorname{span}\{\mathbf r_0,\ldots,\mathbf r_{n+1}\}.
 \end{aligned}
 \tag{4}
$$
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
$$
 s\ge W_0(p)+14+\dim D_2+\dim R_1
 \tag{5}
$$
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

## Fewer conditions at the top order

The same stage inequality (1) holds if all conditions through order
$p-1$ hold and only the order-$p$ words starting with two clock
letters are checked. This keeps five eighths of the conditions.
The argument below proves a smaller sufficient family by combining
pairs of equations instead of checking them separately.

For the reverse count, replace $R_n$ by the sequence
$$
 S_0\coloneqq\{0\},\qquad
 S_{n+1}\coloneqq S_n+A^{\mathsf T}S_n+(I-C)S_n
                        +\operatorname{span}\{\mathbf r_1,\mathbf r_2\}.
 \tag{5a}
$$

**Product-rule lemma.** Suppose $p!$ is invertible and $(\mathbf v,f)$ is
the stage vector and polynomial for a word of grade $j$, with
$j+k+2\le p$. If the word conditions through order $j+k+1$ hold, then
$$
 \mathbf r_k^{\mathsf T}\!\mathbf v
 =(-1)^k\mathbf b^{\mathsf T}\!
       \bigl((k+1)C^kA+C^{k+1}-I\bigr)\mathbf v.
 \tag{5b}
$$
Indeed, the highest-degree terms on the two sides agree by expanding
$(I-C)^k$ and $(I-C)^{k+1}$ in (2). Every term of their difference
therefore has order at most $j+k+1$ and can be replaced by its exact
integral. The exact left side vanishes by (3). The exact right side
vanishes because $(k+1)x^kJf+x^{k+1}f=(x^{k+1}Jf)'$ and the integral
of this derivative is $Jf(1)=\int_0^1 f$. This argument uses only
formal polynomial integration.

Choose a cutoff
$$
 H\coloneqq p-q,\qquad 14\le q\le\min\bigl(34,\lfloor p/2\rfloor\bigr).
 \tag{5c}
$$
It suffices to assume all word conditions through order $p-1$, the
individual order-$p$ conditions starting with $C^{q-1}$, and, for each
canonical word $u$ of length $p-4$, the single relation
$$
 \mathbf b^{\mathsf T}\!(3C^2A+C^3-I)u(A,C)\mathbf1=0.
 \tag{5d}
$$
These are conditions over any nonzero commutative unital ring. The
order-$(p-1)$ tall condition makes $(p-1)!$ a unit, and the retained
order-$p$ bushy condition makes $p$ a unit. Both the cleared equations
and (5d) survive a maximal residue-field map, so the dimension count
can take place over that field.

**Forward count.** At a window $j<H$, a defect probe reaching order
$p$ must attach at least $p-1-j\ge q$ leading clock factors. At
$H$, the degree-$q$ separation uses at most $q-1$ clock factors and
can reach order $p$ only with $q-1$ of them. The pure clock moments
are all retained. Thus the [weak window bound](../lean/RKCert/ReviewedNative/Chronological/DIRKWindowStep.lean)
and the $q+1$ midpoint columns need no other top-order equations.

A layer with degree $d_k$ counts steps $d_k-1\le j\le p-d_k$
when $2d_k\le p$. At the new cutoff, layer one ($d_1=3$) loses
$q-2$ steps. Layer two ($d_2=15$) loses $q-14$ steps: this is zero
at $q=14$, even if the layer is inactive, and $q>14$ implies
$p\ge30$, so the layer is active. Every higher layer ends by
$j=p-35\le H-1$. At any $j$ the active layers form an initial
segment, so their number is a lower bound for the defect increment.
The forward loss is therefore $2q-16$.

**Reverse count.** Use $S_{q-3}$ from (5a). A generating row acts
on a word column in $V_H$ by first applying at most $q-4$
operators $A$ or $I-C$ to the column, then pairing with
$\mathbf r_1$ or $\mathbf r_2$. After expanding $I-C$, the resulting
words have grade at most $H+q-4=p-4$. The $\mathbf r_1$ pairing
is paid below order $p$. For $\mathbf r_2$, only grade $p-4$
needs anything further, and (5b) turns that pairing into (5d).
Hence $S_{q-3}\subseteq V_H^\perp$. The same
[two-seed argument](../lean/RKCert/ReviewedNative/DIRKSeedReduction.lean)
excludes each plateau and gives $\dim S_{q-3}\ge q-3$.

The clock and reverse dimensions replace the lost forward steps
with a net gain of $(q+1)+(q-3)-(2q-16)=14$. A tableau with a zero
row therefore has $s\ge W_0(p)+14+\dim D_2$. The
[isolated-stage padding](../lean/RKCert/ReviewedNative/StagePadding.lean)
preserves (5d) as well as every word condition: the old rows are
unchanged and the new output weight is zero. Thus the quadratic-defect
refund gives (1) also when the original tableau has no zero row.
At $p=28$, $q=14$ gives the direct count $12+15+11=38$.

There are $2^{p-5}$ relations (5d) and $2^{p-q-1}$ individual top
conditions. Each relation has its own unit coefficient $3$ at the word
$C^2Au$, which is never an individual top condition. Exactly
$2^{p-q-1}$ of the other words $C^3u$ also occur as individual
conditions. This overlap does not reduce the rank of the constraints
on formal elementary-weight coordinates. Including the lower orders,
the retained fraction is $9/16+2^{-q}$. At $p=256$, choosing $q=34$
gives $2^{254}+2^{251}+2^{221}$ equations and still forces 874 stages.
This is a sufficient family, not a minimality claim. In particular,
the argument does not assert the terminal-stage conclusion from
equality in the complete-word bound. The Lean certificate still
assumes all word conditions through order $p$.

## The same word conditions suffice at order 11

The [Lean theorem for word order](../lean/RKCert/ReviewedNative/ACWordDIRKUniform.lean)
proves $s\ge p+\lfloor(p-1)/2\rfloor-3$ for every $p\ge5$ over
any nonzero commutative unital ring. At order 11 this is 13 stages,
and the [full-order 13-stage real construction](../lean/RKCert/ReviewedNative/DIRK11RealMinimum.lean)
also attains the minimum on the linear tests. The new theorem shares
the moment-separation and rank arguments with the
[full-order version](../lean/RKCert/ReviewedNative/DIRKUniform.lean).
See the [replay receipt](AC-WORD-DIRK-UNIFORM-REPLAY.json) for the
exact source and Lean versions checked.

For this proof, work over the same residue field and take
$$
 q\coloneqq\left\lfloor\frac{p-1}{2}\right\rfloor,\qquad
 n\coloneqq p-q-2,\qquad
 \mathbf c\coloneqq A\mathbf1 .
 \tag{6}
$$
The same moment separation, now with the ordinary Hilbert matrix
and no zero row assumption, splits $V_q$ into $D_q$ and the
$q+1$ clock polynomial directions. The moments are paid by
$2q+1\le p$.

The forward defect dimension grows by at least one at every
step $2\le j<q$. Indeed a plateau would make $D_j$ invariant
under both $A$ and $C$ and put both $2A\mathbf c-C\mathbf c$
and $3AC\mathbf c-C^2\mathbf c$ in $D_j$: the first belongs to
$D_2$, the second to $D_3\subseteq D_{j+1}$. The forward
[two-seed lemma](../lean/RKCert/ReviewedNative/DIRKSeedReduction.lean)
would then put $\mathbf c$ in $D_j$, contradicting
$\mathbf b^{\mathsf T}\!\mathbf c=1/2$. This supplies
$\dim D_q\ge q-2+\dim D_2$. The reverse argument above gives
$\dim R_n\ge n-1+\dim R_1$, and $R_n$ annihilates $V_q$.
We need one more dimension than the resulting $2q+n-2$;
either of the initial defect spaces supplies it if nonzero.

If both are zero, the first row is zero, and at the last index
$t$ with $b_t\ne0$ we have $c_t=1$, $a_{tt}=0$ by the
same two terminal equations as above. Every seed in (2) vanishes
at and after $t$; both reverse operations preserve this
support restriction. Thus $R_n$ also annihilates $\mathbf e_t$.
It remains to show that $\mathbf e_t\notin V_q$.

Otherwise choose a paired profile $(\mathbf e_t,f)$ of grade
at most $q$. The first coordinate gives $f(0)=0$, since $c_1=0$
and $t\ne1$. Write $f(x)=xg(x)$. Applying $C^i$ to the vector
and multiplying the polynomial by $x^i$ gives
$\int_0^1x^{i+1}g(x)\,dx=b_t$ for $0\le i\le q$, by
$c_t=1$ and $2q+1\le p$. Subtract the moment at $i+1$ from
the moment at zero, and divide by $i+1$. For $0\le i<q$
this gives
$$
 \sum_{\ell=0}^{q-1}\frac{g_\ell/(\ell+2)}{i+\ell+3}=0,
 \tag{7}
$$
where $g_\ell$ are the coefficients of $g$.
This is the [shifted constant-moment argument](../lean/RKCert/ReviewedNative/EndpointCauchy.lean)
used in the full-order proof. The matrix is invertible with the
same moment budget, so $g=0$, contradicting the nonzero $b_t$.
Adding $\mathbf e_t$ supplies the missing direction and
gives $s\ge2q+n-1=p+q-3$.

## Strict triangularity gives the ERK bound

The same word conditions imply $s\ge\lceil3p/2\rceil-2$ for
an explicit tableau when $p\ge5$, over any nonzero commutative
unital ring. The [five-stage argument](../lower-bounds/erk-weighted-five-stage-barrier.md#linear-test-problems-suffice)
is a more elementary way to get $p+1$ under the same assumptions.

As above, work over a residue field. Strict triangularity gives
a zero first row, so for $q\coloneqq\lfloor p/2\rfloor$, the
anchored separation gives $q+1$ clock directions in $V_q$
modulo $D_q$. Unlike the DIRK proof, a forward plateau
$D_j=D_{j+1}$ at $1\le j<q$ needs only the quadratic
defect in $D_{j+1}$ to force $\mathbf c\in D_j$:
the [one-seed matrix lemma](../lean/RKCert/ReviewedNative/CausalStage.lean)
uses strict triangularity. Thus $\dim D_q\ge q-1$.

For the reverse count, let $S_0\coloneqq\operatorname{span}\{\mathbf r_0\}$
and set
$$
 S_{n+1}\coloneqq S_n+A^{\mathsf T}S_n+(I-C)S_n
                   +\operatorname{span}\{\mathbf r_1\}.
 \tag{8}
$$
The integration-by-parts budget in (3) shows that $S_n$
annihilates $V_j$ when $j+n+2\le p$. A plateau now traps
$\mathbf r_1$ even from level zero. Applying the same one-seed
lemma in reverse stage order forces $(I-C)\mathbf b$ into
$S_n$, impossible on $\mathbf1$. Consequently
$\dim S_n\ge n+\dim S_0$ for $n\le p-2$.

Take $n\coloneqq p-q-2$, so the forward and reverse counts add:
$s\ge2q+n+\dim S_0$. At even order this is $3q-2$, plus
any initial reverse rank. At odd order we need $3q$, so if
$S_0=0$ we need one more direction. The last nonzero weight
again has $c_t=1$, this time immediately from
$\mathbf r_0=0$ and strict triangularity. The reverse
subspace vanishes at and after $t$; the same shifted
constant-moment calculation (7) shows that
$\mathbf e_t\notin V_q$, paying for the final direction.

This uses the same rank argument as the
[full-order Lean theorem](../lean/RKCert/ReviewedNative/ERKUniform.lean),
without assuming the nonlinear order conditions.

## Invertible diagonals give the sharp order-nine SDIRK bound

A lower triangular tableau with every diagonal entry nonzero
over a field needs at least 13 stages from the order-nine word
conditions alone. In particular, the
[existing real 13-stage strict SDIRK tableau](../lean/RKCert/ReviewedNative/SDIRKNineSharp.lean)
attains the minimum even when only these linear tests are imposed.

The lower bound uses the same pairing, but now a single
matrix supplies the independent directions. Set
$$
 K\coloneqq CA-AC-A^2 .
 \tag{9}
$$
It is lower triangular with diagonal entries $-a_{ii}^2$, so
it is invertible. In the scalar model, $xJf-J(xf)-J^2f=0$
by formal integration by parts. Thus $KV_j$ consists of
defects in $D_{j+2}$ and is annihilated by
$\mathbf b^{\mathsf T}\!C^i$ when $i+j+3\le9$.

For $d\le j+2$ and $d+j+3\le9$, the same $d+1$ probes
for $0\le i\le d$ separate the clock columns
$\mathbf1,C\mathbf1,\ldots,C^d\mathbf1$ from $KV_j$:
the matrix is the invertible Hilbert matrix with entries
$1/(i+\ell+1)$. Thus $\dim V_{j+2}\ge\dim V_j+d+1$.
Starting with $\dim V_0=1$, use $d=2,4,2,0$ at
$j=0,2,4,6$, respectively. The total is $1+3+5+3+1=13$.
Over a nonzero commutative unital ring this argument requires
a unit in each diagonal position, so nonzero diagonals survive
the passage to a residue field. The
[Lean word-only lower-bound theorem](../lean/RKCert/ReviewedNative/NonsingularACWordStageFloor.lean)
shares the commutator identity with the full-order proof. It also
gives ten stages at word order eight. The [typed replay](NONSINGULAR-AC-WORD-STAGE-FLOOR-REPLAY.json)
checks these two bounds under unit diagonal entries over nonzero
commutative unital rings; no real upper construction is needed for
the lower-bound theorem.

Linear tests do not always recover the full-order minimum. At
order six, an [exact strict SDIRK tableau](sdirk6-linear-order-witness/README.md)
achieves linear order six in six stages but fails the nonlinear
order-five condition. The linear-test minimum is six; the full
rooted-order minimum is seven.

Adding one degree of nonlinearity gives a different simplification:
[quadratic tests already force eleven ERK stages at order eight](ERK8-QUADRATIC-TEST-BOUND.md).
At ten stages, the shared moment ranks leave no room for quadratic
defects outside the word span, which makes the cubic tests redundant.

## Weighted word conditions and the last contributing stage

The same stage count applies when the output weights are chosen
to reproduce a reflected weighted integral. Fix \(m\ge0\) and
\(r\ge28\). For a word \(W\) of length \(j\), let \(d_W\) be the
product of the positions of its \(A\)'s counted from right to left.
The polynomial model is \(x^j/d_W\). Let
\[
 \ell_m(f)\coloneqq\frac1{m!}\int_0^1(1-x)^m f(x)\,dx .
 \tag{10}
\]
Over a nonzero commutative unital ring, impose the cleared conditions
\[
 (m+j+1)!\,\mathbf w^{\mathsf T}\!W(A,C)\mathbf1=j!/d_W
 \qquad(0\le j<r).
 \tag{11}
\]
The right side is an integer, not division in the ring. The tall
word at \(j=r-1\) makes \((m+r)!\) a unit. In any residue field (11)
therefore gives exactly the moments for \(\ell_m\), since
\(\ell_m(x^j)=j!/(m+j+1)!\).

**Forward count.** The stage-vector spaces and their polynomial
models are unchanged. With a zero row, separation of degree-\(d\)
clock columns at defect grade \(j\) uses the same budget,
\(j+d\le r\) and \(2d\le r\). After the zero row detects the
constant coefficient, the remaining moment matrix has entries
\((i+a+1)!/(m+i+a+2)!\) for \(0\le i,a<d\). Its determinant is
\[
 \prod_{a=0}^{d-1}\frac{a!(a+1)!(m+a)!}{m!\,(m+d+a+1)!}.
 \tag{12}
\]
Indeed, multiplying row \(i\) by \((m+i+d+1)!/(i+1)!\)
gives evaluations at \(x=i+2\) of the polynomials
\(\prod_{t=0}^{a-1}(x+t)\prod_{t=a}^{d-2}(x+m+1+t)\).
Evaluating instead at \(x=-i\) gives a triangular matrix with diagonal
\((-1)^i i!(m+d-1-i)!/m!\). The two Vandermonde determinants differ
only by sign. Undoing the row scales gives (12). All its factorials
are paid by \(m+2d\le m+r\). Thus the same weak windows apply.

**Reverse count.** Put
\[
 \begin{aligned}
 Y&\coloneqq I-C,\qquad N\coloneqq A^{\mathsf T},\\
 \mathbf h_k&\coloneqq (m+k+1)NY^k\mathbf w-Y^{k+1}\mathbf w,
 \qquad k=1,2.
 \end{aligned}
 \tag{13}
\]
Integration by parts shows these rows annihilate \(V_j\) when
\(j+k+2\le r\). Use them in place of the seeds in (5a).
At the cutoff \(r-14\) the eleventh reverse space annihilates
the forward columns. If two consecutive reverse spaces coincide,
the common space is invariant under \(N,Y\) and contains
\[
 (m+3)Y\mathbf h_1-(m+2)\mathbf h_2
  =(m+2)(m+3)(YN-NY)Y\mathbf w-Y^3\mathbf w .
 \tag{14}
\]
The commutator is strictly causal in reverse stage order.
Use the [one-seed lemma](../lean/RKCert/ReviewedNative/CausalStage.lean)
with this commutator scaled by \((m+2)(m+3)/2\), with diagonal
\(Y^2\), and with input obtained by dividing \(\mathbf w\) by the
nonzero entries of \(Y\) and using zero elsewhere. The lemma puts
\(Y\mathbf w\) in the common space. Its pairing with \(\mathbf1\)
is \(\ell_m(1-x)=1/(m!(m+2))\ne0\), a contradiction. The
reverse count is therefore at least eleven.

As before, the cutoff loses twelve forward steps and adds fifteen
clock columns. The isolated zero-stage argument preserves (11)
and pays for the added stage with the quadratic defect. This gives
\(s\ge W_0(r)+14\), including \(12+15+11=38\) at \(r=28\).

**Ordinary tableaux.** Ordinary word order \(p=m+r\) supplies (11)
with either \(\mathbf w^{\mathsf T}=\mathbf b^{\mathsf T}\!A^m\)
or \(\mathbf w^{\mathsf T}=\mathbf b^{\mathsf T}\!Y^m/m!\).
The first uses \(\int_0^1 J^m f=\ell_m(f)\); the second uses the
binomial expansion of the reflected clock powers. If \(t\) is the
last nonzero position of either row, its first \(t\) stages already
satisfy (11) by lower triangularity. Thus \(t\ge W_0(p-m)+14\).
This constrains where the weighted output can end, not the
unrestricted stage floor, and is a written transfer rather than
an additional Lean certificate.

### Order 14: count the actual kernel before the last weighted stage

Take a real lower triangular tableau satisfying the word conditions through
order 14. Let \(\mathbf w\coloneqq(I-C)\mathbf b\), and let \(u,t\) be the last
nonzero positions of \(\mathbf b,\mathbf w\), respectively. The quadrature
conditions give \(\mathbf w^{\mathsf T}\!\mathbf1=1/2\), so \(t\) exists.
If \(t<u\), the following constraint holds for the **original** tableau:
\begin{equation}
 K\coloneqq CA-AC-A^2,\qquad
 \kappa\coloneqq\dim\ker K_{<t},\qquad
 t+3\kappa\ge24 ,
\end{equation}
where \(K_{<t}\) is the leading \(t-1\) block. In particular, if \(t\le19\),
there must be two independent kernel directions before \(t\), not just
two zero diagonal slots.

First [normalize the two adjoint rows](dirk14-width-twenty-terminal-one-cubic-normalization/README.md)
without changing any clocks or row before \(t\). In the notation of (2), use
\begin{equation}
 \begin{aligned}
 A'&\coloneqq A-\mathbf e_u\mathbf r_0(A)^{\mathsf T}/b_u,\\
 \mathbf v&\coloneqq-\mathbf e_t/w_t+\mathbf e_u/[b_u(1-c_t)],\\
 \widehat A&\coloneqq A'+\tfrac12\mathbf v\mathbf r_1(A')^{\mathsf T}.
 \end{aligned}
\end{equation}
The first correction preserves word columns through grade 13 by (3).
For the second, \(\mathbf r_1(A')\) is supported through \(t\);
(3) preserves columns through grade 12, and any change to a grade-13
column is a multiple of \(\mathbf v\), which the ordinary output kills.
Thus word order 14 survives both corrections. Since
\(\mathbf b^{\mathsf T}\!\mathbf v=0\) and
\(\mathbf w^{\mathsf T}\!\mathbf v=-1\), the normalized rows
\(\mathbf r_0,\mathbf r_1\) vanish. The last weighted stage now has
\(\widehat a_{tt}=(1-c_t)/2\ne0\), by the \(t\)-th entry of
\(2\widehat A^{\mathsf T}\mathbf w=(I-C)\mathbf w\).
For the prefix of \(\widehat A\) through \(t\), write \(L\) for its
commutator defect. The last diagonal of \(L\) is nonzero; solving the last
equation in \(L\mathbf x=0\) identifies \(\ker L\) with \(\ker K_{<t}\).

On that prefix, \(\mathbf w\) supplies the moments against \(1-x\)
through word grade 12. Write \(\nu_j\coloneqq\dim(\ker L\cap V_j)\)
using prefix column spaces. The commutator sends \(V_j\) into \(D_{j+2}\).
Separate the degree-\(d\) clock columns modulo \(D_{j+2}\) using the
weighted moments through degree \(d\): if the evaluation of \(f\) is
a defect, they give \(\int_0^1(1-x)f(x)^2\,dx=0\).
The two order budgets are \(j+d+3\le13\) and \(2d+1\le13\).
It follows that \(\dim V_{j+2}\ge d+1+\dim V_j-\nu_j\).
Use \((j,d)=(0,2),(2,4),(4,6),(6,4)\).
If \(L\mathbf1\ne0\), there is no loss at \(j=0\).
Otherwise its first entry forces the first row to vanish. This gives
\(f(0)=0\) in the separation argument, so for \(f=xg\) the weighted
tests on \(g\) need just degrees through \(d-1\).
The budgets become \(j+d+2\le13,\ 2d\le13\), allowing \(d=5\) at \(j=6\)
and restoring the one lost direction. Either way
\(\dim V_8\ge21-\nu_2-\nu_4-\nu_6\).

Finally use the ordinary output of the full normalized tableau to form
\(R_4\) in (4). Its seed \(\mathbf r_0\) vanishes and the higher seeds
are supported through \(t\), as are their reverse iterates. The same
two-seed argument gives \(\dim R_4\ge3\). The exact budget \(8+4+2=14\)
makes \(R_4\) annihilate the grade-eight columns. Lower triangularity
identifies their restrictions with the prefix columns, giving
\(\dim V_8+3\le t\). Combining the counts proves the stronger inequality
\(t+\nu_2+\nu_4+\nu_6\ge24\); each \(\nu_j\le\kappa\).

This is a written prefix restriction, not an exclusion of all real
twenty-stage DIRK tableaux. For instance, if \(t\le19\) and there are
exactly two zero diagonals before \(t\), eliminating the other rows
must leave zero coupling between those two sites in \(K_{<t}\).
That elimination preserves strict lower triangularity on the two
sites: a correction from the earlier site to the later one must pass
through an intermediate row. Thus for consecutive sites \(i,i+1\),
the single coupling is \((c_{i+1}-c_i)a_{i+1,i}\), which must vanish.

### Full rooted order: the saturated two-dimensional kernel

Now assume an actual 20-stage tableau of full rooted order 14, with
\(t<u=20\) and \(\kappa=2\). The conclusion is sharper:
\[
 t=19,\qquad (e_7,e_8,e_9,e_{10},e_{11})=(15,17,18,19,20).
\]
Here \(E_j\) is the span of rooted stage profiles through grade \(j\),
\(F_j\) is its pure defect space, and \(e_j,f_j\) are their dimensions.
A superscript \(P\) means restriction to the first \(t\) stages.
We use the [terminal normalization and terminal coordinate mark](dirk14-width-twenty-terminal-one-cubic-normalization/README.md)
and the [ordinary rank bounds](dirk14-width-twenty-original-terminal-rank-ingress/README.md).
The prefix count just proved applies to rooted profiles: \(LE_j^P\)
lies in \(F_{j+2}^P\), and the reverse \(R_4\) kills \(E_8^P\) at
\(8+4+2=14\). In particular \(\dim E_8^P\le t-3\).
Any \(E_6\) vector supported after \(t\) is pure: test its degree-six
scalar profile against \((1-x)\mathcal P_6\) at \(6+6+1+1=14\).
So \(\mathbf e_{20}\notin E_6\), because \(b_{20}\ne0\).

If \(t=18\), all three kernel losses in the even count equal two.
Equality in each step gives \(\dim E_6^P=11\) with a zero prefix
quadratic defect, or 12 otherwise. The respective full ranks
\(e_6\ge12\) and \(e_6\ge13\) require a nonzero suffix vector in \(E_6\).
When \(e_7=15\), the terminal mark \(\mathbf e_{20}\in E_7\) then gives
\(\mathbf e_{19}\in E_7\) as well. Both weights are nonzero: if \(b_{19}=0\),
the normalized first adjoint condition gives \(a_{20,19}=0\) and row
19 can be deleted, contrary to the width-19 lower bound. Thus the
order-\(14\) pairing at grades \(6+7\) kills both suffix coordinates
of a pure grade-six vector, a contradiction. When \(e_7=14\) and the
prefix quadratic defect is nonzero, \(e_6=13\) is the
[already excluded rank pair](dirk14-width-twenty-original-ranks-thirteen-fifteen-nineteen-exclusion/README.md#3-what-remains-of-the-width-twenty-rank-problem).
If that defect vanishes, use the anchored odd steps
\((j,d)=(1,3),(3,5),(5,6)\). They give
\(\dim E_7^P\ge19-1-2-2=14\), also impossible with the suffix vector.
Here the initial kernel loss is one: \(L\mathbf1=0\), and at the
first nonzero clock \(c_i\), the row-sum and quadratic conditions
give \((L\mathbf c)_i=-c_i^3/4\).
Smaller \(t\) already fails \(t+3\kappa\ge24\).

For \(t=19\), projection is injective on \(E_6\), so the prefix and
full quadratic defects vanish together. The last even step and
\(\dim E_8^P\le16\) force equality: \(e_6=12\) when the quadratic
defect vanishes, and \(e_6=13\) otherwise. In the former case the odd
steps give \(\dim E_5^P\ge9\), so \(\dim F_7^P\ge\dim LE_5^P\ge7\),
incompatible with \(e_7=14\). The latter case again uses the excluded
rank pair. Hence \(e_7=15\). The terminal mark yields \(e_8=17\), and
three strict later gains give the displayed ranks.

The saturation also determines an actual scalar profile. If the
quadratic defect is nonzero, ordinary clock separation gives
\(f_8\le17-6=11\), while \(LE_6^P\) has dimension 11. The six
degree-five clock directions in \(E_8^P\) therefore meet \(F_8^P\).
That intersection is exactly one-dimensional: the weighted tests
through degree four put its profile in the unique line of polynomials
orthogonal to \(\mathcal P_4\) for \((1-x)\,dx\).
Write \(L_j\) for the shifted Legendre polynomial normalized at 1.
The profile on that line with value 1 at the terminal clock is
\[
 Q_5(x)=\frac1{36}\sum_{j=0}^5(2j+1)L_j(x).
\]
The numerator reproduces evaluation at 1 on degree-five polynomials;
applying it to \((1-x)q(x)\), \(\deg q\le4\), proves the stated
orthogonality. Its ordinary integral is \(1/36\).
If the quadratic defect vanishes, the anchored dimension bound is
\(f_8\le17-7=10\), exactly the rank of \(LE_6^P\). The seven clock
directions instead give one profile of degree at most six, vanishing
at 0 and orthogonal to \(\mathcal P_4\) for the same weight. It is
\(xL_6'(x)/42\): integrate by parts against \(x(1-x)q(x)\).
Its ordinary integral is \(1/42\).

In either case the lifted pure defect differs from the full clock
evaluation only at stage 20. It is obtained by subtracting
\(\mathbf e_{20}/(36b_{20})\), respectively
\(\mathbf e_{20}/(42b_{20})\), because the ordinary output kills pure
defects and integrates the corresponding polynomial exactly.
Thus, for example, a clean grade-eight prefix row in the nonzero
quadratic-defect case must lie at a root of \(Q_5\), not at clock zero.
These restrictions do not settle the width-20 problem.

### Where the first zero diagonal can occur

Keep the saturated full-order hypotheses, including \(t=19\),
\(\kappa=2\), and a **nonzero** quadratic defect. If \(i\) is the first
zero diagonal, then \(i\ge6\). If its prefix has distinct clocks, then
\(i\ge9\). Through row seven the argument uses the first kernel
vector and the scalar profile \(Q_5\); row eight uses the full weighted
pairing.

First, a chronological observation: if the first \(k\) clocks are
distinct and all prior diagonals are nonzero, a row \(k\) on which
\(F_{k+1}\) vanishes must be a zero row. Induction gives, for each
\(j<k\), a defect \(\mathbf f\in F_{j+1}\) with \(f_j\ne0\), since row
\(j\) has a nonzero diagonal. After clearing the taps before \(j\),
evaluate \(AC^r\mathbf f\) at row \(k\) for \(0\le r\le k-1-j\).
These are all grade at most \(k+1\); their own-stage term vanishes
since \(f_k=0\). Vandermonde on the remaining earlier clocks gives
\(a_{kj}f_j=0\). All earlier taps then vanish. The quadratic defect
reduces to \(a_{kk}^2/2\), which forces the diagonal to vanish too.

Because \(i\) is the first zero diagonal, the prefix commutator \(L\)
has a left-kernel vector \(\boldsymbol\ell\) supported through \(i\)
with \(\ell_i=1\). It kills \(F_8^P=LE_6^P\).
For distinct clocks and \(i\le7\), suppose the first \(j-1\)
entries of \(\boldsymbol\ell\) are zero. The tests \(C^r\mathbf f\)
for \(\mathbf f\in F_{j+1}^P\) and \(0\le r\le i-j\) are paid through
grade \(i+1\le8\). They give \(\ell_j f_j=0\) by Vandermonde.
If \(j<i\) and \(\ell_j\ne0\), the observation would make row \(j\)
zero, contradicting its nonzero diagonal. At the end
\(\boldsymbol\ell=\mathbf e_i\), making row \(i\) a zero row as well.
That contradicts \(Q_5(0)=-1/6\), since the corresponding pure
profile \(Q_5(C)\mathbf1\) on the prefix must vanish there.

If \(i\le5\) and clocks repeat, there are at most four distinct
clocks through \(i\). With \(\boldsymbol\mu\coloneqq B^{\mathsf T}\boldsymbol\ell\)
for the normalized prefix matrix \(B\), the primitive defects give
\[
 \sum_{j\le i}\mu_j g'(c_j)=\sum_{j\le i}\ell_jg(c_j)
 \qquad(\deg g\le8,\ g(0)=0).
\]
Hermite interpolation makes every \(\mu\)-pool and every nonzero-clock
\(\ell\)-pool vanish: prescribe one derivative and one value at each
clock, plus the value at zero if needed. The \(Q_5\) read removes any
remaining clock-zero pool. Thus \(\boldsymbol\ell\) also kills the
scalar clock columns, hence all rooted profiles through grade eight
on the leading \(i\) rows.
The [rooted detection horizon](canonical-rk-realization/SHARP-EQUIVALENCE-HORIZON.md#upper-bound-refine-the-partition-of-stages)
gives \(G_{i-1}\le6\). Consequently \(\boldsymbol\ell\) kills every
indicator of a class of identical full rooted profiles on those rows.
Since \(\ell_i=1\), row \(i\) has the same profiles as an earlier row.
Redirecting later taps and adding its weight to that earlier row
preserves rooted order and contradicts the
[width-19 exclusion](dirk14-width-nineteen-original-complete-audit/README.md).

The repeated-clock argument really can stop at six rows. Take the
first two rows diagonal with entries 1 and 2 and the next four rows
\[
 (2,0,1,0,0,0),\quad (3,-2,1,1,0,0),\quad
 (4,-4,2,0,1,0),\quad (5,-6,4,-3,3,0).
\]
The clocks on the last four rows all equal 3.
The row functional \((0,0,-1,3,-3,1)\) kills \(A\) and the commutator
on the left. Exact rooted evaluation shows it kills every grade-eight
profile, but its read of \((AC^2\mathbf1)^{\odot3}\) in grade nine is 48.
In particular the last row need not duplicate an earlier profile.
This is a local counterexample to the profile-merging inference,
not an order-14 tableau.

### The eighth distinct clock

The key step is to show that a left-kernel vector supported on eight
distinct clocks cannot have the weighted scalar moments forced by the
order conditions. Suppose the first zero diagonal is row eight, and
take the same \(\boldsymbol\ell\) with \(\ell_8=1\). Saturation gives
\(\dim E_8^P=16\) (the full dimension is 17 and the terminal coordinate
vector belongs to \(E_8\)), so \(R_4\) is three-dimensional. The five rows
\(\mathbf w^{\mathsf T}\!p(C)\), \(\deg p\le4\), annihilate \(F_8^P\)
at order \(8+4+1+1=14\). They are independent modulo \(R_4\): pairing
with \(p(C)\mathbf1\) gives \(\int_0^1(1-x)p(x)^2\,dx\), strictly positive
for nonzero \(p\). Since \(\dim F_8^P=11\) in a 19-dimensional space,
these rows together with \(R_4\) span its annihilator. Thus for some
\(p\) of degree at most four,
\[
 \boldsymbol\ell^{\mathsf T}\!f(C)\mathbf1
   =\int_0^1(1-x)p(x)f(x)\,dx\qquad(\deg f\le8).
\]
If \(p=0\), interpolation on the eight clocks would give
\(\boldsymbol\ell=0\), contrary to \(\ell_8=1\).

Let \(m\) be the number of nonzero entries of \(\boldsymbol\ell\) and
\(a\) the first such position. If \(m\le2\), test on \(p\) times the
square of the polynomial vanishing on its \(m\) support clocks. That
test has degree at most eight and forces \(p=0\). Hence \(m\ge3\).
The \(m\) clock moments on \(F_{9-m}\) show by Vandermonde that each
support row is clean through grade \(9-m\). The chronological lemma
and the nonzero diagonal at \(a<8\) give \(9-m\le a\); support counting
gives the reverse inequality. Thus the support is exactly the suffix
\(a,\ldots,8\), clean through grade \(a\). Work on the first eight
rows from here on; lower triangularity preserves the grade operations.

**If \(a\ge4\), two clean consecutive rows are incompatible.** Their
taps into positions before \(a\) annihilate \(F_{a-1}\), which contains
\(a-2\) independent columns there from \(L\mathcal P_{a-3}(C)\mathbf1\).
Thus the taps are proportional; row \(a\) has nonzero taps, since
otherwise its quadratic defect would be \(a_{aa}^2/2\). Also \(c_a\ne0\):
exact scalar integration of degrees through \(a-1\) at clock zero
would make row \(a\) zero, by interpolation on its \(a\) distinct clocks.
Writing \(Jf(x)=\int_0^x f(u)\,du\), the two scalar integration identities
and proportional taps give
\[
 Jf(c_{a+1})=\lambda Jf(c_a)+\mu f(c_a)+\delta f(c_{a+1})
   \qquad(\deg f\le a-1).
\]
If \(c_{a+1}\ne0\), choose \(f=(x-c_a)(x-c_{a+1})q\), \(\deg q\le1\).
The two primitive evaluations are independent: a primitive killed by
both would have a zero at zero and double zeros at the two distinct
nonzero clocks, impossible in degree at most four unless it vanishes.
If \(c_{a+1}=0\), then \(f=x(x-c_a)\) gives \(\lambda=0\), and \(f=1,x\)
give \(\mu=\delta=0\). This would make row \(a+1\le7\) zero.

**If \(a\le3\), the defect trace is a monomial.** Put \(g=a+1\) and choose
\(\mathbf h\in F_g\) with \(h_a\ne0\) by the chronological lemma.
The moments through degree \(8-g=m-2\) make
\(\boldsymbol\ell\odot\mathbf h\) a nonzero multiple of the barycentric
weight vector on the support clocks. A vector in \(F_{g+1}\), divided
entrywise by \(\mathbf h\) on that support, consequently has affine
trace: its barycentric moments vanish through degree \(m-3\).
Applying the same argument to \(\mathbf h^{\odot2}\in F_{2g}\) gives
\(h_j=Q(c_j)\) on the support for a polynomial \(Q\) of degree at
most \(g\). In both statements, the asserted polynomial traces are
exactly the subspaces satisfying the indicated moments, by
Vandermonde and dimension.

On this eight-row crop, \(F_a\) is the space supported before \(a\):
it vanishes on the suffix and \(L\mathcal P_{a-2}(C)\mathbf1\)
spans the earlier coordinates (none when \(a=1\)). Therefore
\(\mathbf h-Q(C)\mathbf1\in F_a\) and \(Q(C)\mathbf1\in F_g\).
Both \(AQ(C)\mathbf1\) and the scalar primitive discrepancy
\(AQ(C)\mathbf1-JQ(C)\mathbf1\) belong to \(F_{g+1}\).
It follows that \(JQ\) agrees with \(Q\) times an affine polynomial
on the support. Since \(g+1<m\), this is a polynomial identity.
Writing \(JQ=(\alpha x+\beta)Q\) and differentiating shows that \(Q\)
is a power of the linear factor up to scale; \(JQ(0)=0\) forces its
root to be zero. The constant case is immediate.

Finally \(p(C)\mathbf h\in F_{g+4}\subseteq F_8\), so its read is zero.
On the support it agrees with \((pQ)(C)\mathbf1\). The weighted pairing
makes this read \(\int_0^1(1-x)Q(x)p(x)^2\,dx\). The monomial \(Q\)
has fixed nonzero sign on \((0,1)\), which forces \(p=0\). This finishes
the distinct-clock case. The proof uses only the positive definiteness
of rational moment matrices and works over ordered fields given the
same saturated premises. It does not alter the repeated-clock bound
or settle whether 20 real stages suffice.

### A clock-count bound for zero diagonals and their predecessors

Still assume the saturated **real, non-\(C(2)\)** case
\(t=19,\ \kappa=2\). For any set of prefix stages \(S\), write \(T\) for
its distinct clock values. Suppose \(S\) contains every predecessor
of each of its stages: if \(i\in S\) and \(a_{ij}\ne0\), then \(j\in S\).
Let \(\mathcal K_S\) be the vectors in \(\ker L^{\mathsf T}\) supported
in \(S\). Let \(D\subseteq T\) be the clocks at which
\(A^{\mathsf T}\boldsymbol\ell\) has a nonzero sum of coordinates for
some \(\boldsymbol\ell\in\mathcal K_S\), using the prefix matrix. Then
\[
 \dim\mathcal K_S\le
 \max\bigl(0,\ |T\cup\{0\}|+|D|-9\bigr).
\]
In particular, a zero-diagonal stage needs at least five distinct
clocks among itself and all stages on which it depends.

**Why summing by clock is injective on the left kernel.**
The original rank tuple is \((13,15,17,18,19,20)\). The
[reverse flags](dirk14-width-twenty-marked-full-eleven-m5-m6-reverse-ingress/README.md#3-exact-remaining-lower-flags)
give vanishing first and second reflected defects and
\(M_5=\operatorname{Ann}E_8\) of dimension three. The
[zero-core case](dirk14-width-twenty-marked-full-eleven-m6-corefree-complete/README.md)
and the two-core cases with
[zero](dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-zero-complete/README.md)
or [nonzero](dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-live-nonc2-moving-third-missing-fourth-complete/README.md)
clock sums are excluded. Thus \(M_6=U+q\mathcal P_3\), where \(U\) is the
one-dimensional clock-invariant subspace and \(q\) has a
[nonzero clock sum](dirk14-width-twenty-marked-full-eleven-m5-m6-one-reverse-core-zero-pools-complete/README.md).
Here \(q\mathcal P_3\) denotes coordinatewise multiplication by
polynomials in the reflected clocks, equivalently the original clocks.

Let \(\boldsymbol\ell\in\ker L^{\mathsf T}\) sum to zero at every clock.
It annihilates \(LE_6^P=F_8^P\), so the weighted decomposition in the
previous proof writes it as \(\mathbf r+p(C)\mathbf w\), where
\(\mathbf r\in R_4\) and \(\deg p\le4\). Pairing with \(p(C)\mathbf1\)
gives zero by the clock sums and \(\int_0^1(1-x)p(x)^2\,dx\) by the
order conditions. Thus \(p=0\). After extending by zero past the
prefix, \(R_4=M_5\) because both have dimension three and \(R_4\)
annihilates \(E_8\).

Every vector in \(U\) sums to zero at each clock: interpolation in
the clock operator puts its restriction to one clock back in \(U\),
where it annihilates \(\mathbf1\). Also \(q\mathcal P_3\subset
M_6=\operatorname{Ann}E_7\), so the clock sums of \(q\) have zero
moments through degree ten. By Vandermonde they are nonzero at
at least twelve distinct clocks. A polynomial of degree at most three
cannot cancel all those sums, so \(\boldsymbol\ell\in M_5\cap U\).
The reverse flags give \(M_5\cap U=0\) or
\(M_5\cap U=\mathbb R\mathbf d\), where \(\mathbf d\) is the cubic
reflected defect in ordinary chronology. At \(t\),
\(a_{tt}=(1-c_t)/2\) and \(d_t=b_t(1-c_t)^3/6\ne0\).
But \(L_{tt}=-a_{tt}^2\ne0\) forces \(\ell_t=0\).
Thus \(\boldsymbol\ell=0\) in both cases.

**Count the independent value and derivative conditions.**
The prefix \(A^{\mathsf T}\) and \(L^{\mathsf T}\) preserve support in
\(S\): transposing nonzero taps sends an index only to its predecessors,
and the same holds for the commutator. For
\(\boldsymbol\ell\in\mathcal K_S\) put
\(\boldsymbol\mu=A^{\mathsf T}\boldsymbol\ell\).
The primitive discrepancy for \(g'\) belongs to \(F_8^P\) when
\(\deg g\le8\) and \(g(0)=0\), and gives
\[
 \sum_{i\in S}\ell_i g(c_i)-\sum_{i\in S}\mu_i g'(c_i)=0.
\]
Let \(N=|T\cup\{0\}|+|D|\). Apart from the prescribed value at zero,
these are \(N-1\) data: values at the nonzero clocks and derivatives
at \(D\). The evaluation map from polynomials of degree at most eight
with zero constant term to these data has rank \(\min(8,N-1)\).
Its kernel consists exactly of polynomials divisible by the product
of \(x-z\) for \(z\in T\cup\{0\}\), with one extra factor at each
\(z\in D\). Thus the possible coefficient vectors form a space
of dimension \(\max(0,N-9)\). The map from \(\mathcal K_S\) to these
coefficient vectors is injective: if the recorded coefficients vanish,
all the nonzero-clock sums of \(\boldsymbol\ell\) vanish, and the pure
profile \(Q_5(C)\mathbf1\), with \(Q_5(0)=-1/6\), clears the zero-clock
sum. The preceding argument then forces \(\boldsymbol\ell=0\).

For a zero diagonal take \(S\) to be that stage and all its
predecessors. The restriction of the triangular \(L^{\mathsf T}\)
to \(S\) is singular, giving \(\dim\mathcal K_S\ge1\). Four clocks
would give \(N\le9\). If there are exactly two zero diagonals in the
prefix, take the union of their predecessor sets, including both
stages. The complementary triangular block is nonsingular, so all
of the two-dimensional left kernel lies in \(\mathcal K_S\) and
\(N\ge11\). If the union has only five clocks, they are all nonzero
and all five must contribute a derivative coefficient. A zero
diagonal with no successor in \(S\) and a unique clock there has
\(\mu_i=0\) for every left-kernel vector. Such a stage forces
the union to have at least six clocks. In particular this applies
to the later zero if its clock does not repeat. These constraints
do not settle the unrestricted real 20–21 stage interval.

### When two zero diagonals use exactly eleven Hermite conditions

Keep the previous hypotheses and suppose the two zero diagonals are
at \(i<j\), with no others in the prefix. Use the union of their
predecessor sets for \(S\). When \(|T\cup\{0\}|+|D|=11\), if \(c_i\in D\)
and row \(i\) is unique at its clock **in its own predecessor set**,
then \(c_i=c_j\). In particular \(c_i\in D\) is automatic if the
union has five clocks. This puts a constraint on which actual rows
can realize equality in the abstract count.

Write \(N=A^{\mathsf T}\) on the prefix, and let \(\lambda_a,\mu_a\)
be the sums of \(\boldsymbol\ell,N\boldsymbol\ell\) at clock \(a\).
Set
\[
 V(x)=\prod_{a\in T\cup\{0\}}(x-a)\prod_{a\in D}(x-a).
\]
For affine \(K\), sum the finite residues of \(gK/V\). This linear
functional on the Hermite data vanishes on every \(g\) of degree
at most eight, since \(gK/V\) has no \(x^{-1}\) coefficient at infinity.
The functions \(K=1,x\) give independent data rows. At each nonzero
simple node, the value coefficient is \(K(a)/V'(a)\); at each double
node the derivative coefficient is \(\gamma_a K(a)\), where
\(\gamma_a=1/(V/(x-a)^2)(a)\ne0\). Thus a zero data row forces the
affine \(K\) to vanish at every nonzero node. There are at least five
such nodes since \(\deg V=11\) and each multiplicity is at most two.

By the tight count and injectivity of the pooled Hermite read, these
data rows lift to a basis \(\boldsymbol\ell_1,\boldsymbol\ell_x\)
of the actual kernel. Multiplication of the test polynomial by \(x\)
gives \(\mu_{x,a}=a\mu_{1,a}\) at every node, and
\(\lambda_{x,a}=a\lambda_{1,a}-\mu_{1,a}\) at every nonzero node.
Consequently
\(\boldsymbol\delta=\boldsymbol\ell_x-(C-N)\boldsymbol\ell_1\)
can have a nonzero sum only at zero. Also \(N\boldsymbol\delta\)
has zero sums by \(L^{\mathsf T}=N(C-N)-CN\).

Let \(p_1,p_x\) be the weighted scalar signatures from the previous
proof, of degree at most four. The primitive discrepancy for a
polynomial \(f\) of degree at most seven belongs to \(F_8^P\).
Using it and integrating the polynomial primitive by parts gives
\[
 \boldsymbol\delta^{\mathsf T}f(C)\mathbf1=\int_0^1G(x)f(x)\,dx,
 \qquad G(x)=(1-x)(p_x(x)-xp_1(x))+\int_x^1(1-y)p_1(y)\,dy.
\]
Since \(\deg G\le6\), the test \(f=xG\) is paid. Its read vanishes
at zero, so \(\int_0^1 xG^2\,dx=0\). Thus \(G=0\) and \(f=1\)
clears the remaining sum.

Now \(\boldsymbol\delta\) annihilates \(F_7^P\) because \(C-A\)
advances it into \(F_8^P\); zero clock sums kill the scalar columns.
Extending by zero gives \(\boldsymbol\delta\in M_6\) and
\(N\boldsymbol\delta\in M_7^0\). The actual reverse flags give
\(M_6=U+q\mathcal P_3\), \(M_7^0=U+q\mathcal P_4\). The at least
twelve nonzero clock sums of \(q\) force each zero-pooled vector
in either space into \(U\). If \(\boldsymbol\delta\ne0\), then
\(N\boldsymbol\delta=\eta\boldsymbol\delta\) because \(U\) is a line.
The line is clock-local, so \(L^{\mathsf T}\boldsymbol\delta
=-\eta^2\boldsymbol\delta\), and \(\eta\ne0\) by injectivity of
clock sums on the kernel. But the \(j\)-th coordinate of
\(N\boldsymbol\delta\) is zero by support and \(a_{jj}=0\). In
either case \(\delta_j=0\), so \((\ell_x)_j=c_j(\ell_1)_j\).

The earlier supported kernel has dimension one. This forces
\((\ell_1)_j\ne0\), since otherwise both basis vectors would lie in
it. Hence \(\boldsymbol\ell_x-c_j\boldsymbol\ell_1\) spans that
line, which is already supplied by the predecessor set of \(i\).
Its derivative coefficient at \(a\in D\) is \(\gamma_a(a-c_j)\).
At \(c_i\) this coefficient is zero by uniqueness in the earlier
predecessor set and \(a_{ii}=0\). Thus \(c_i=c_j\).

The scalar count alone cannot exclude five clocks. On the five
Gaussian nodes \(a\) for \((1-x)\,dx\), with weights \(G_a\) exact
through degree nine, the two pooled pairs
\[
 (\lambda_a,\mu_a)=(G_a,(1-a)G_a/2),\qquad
 (\lambda_a,\mu_a)=((3a-1)G_a/2,a(1-a)G_a/2)
\]
satisfy the paid scalar and primitive identities. The two scalar
signatures are \(1,(3x-1)/2\). Gaussian exactness and integration
by parts give the derivative pairings with densities
\((1-x)^2/2,x(1-x)^2/2\), respectively. This example realizes
the abstract two-dimensional pooled space, not a physical tableau.
The equality of clocks above uses actual stage coordinates.

## Which ODEs detect the conditions?

For nonnegative integers $a_0,\ldots,a_k$, use the chain
$y_i'=t^{a_i}y_{i+1}$ for $0\le i\le k$, with
$y_{k+1}'=0$, starting at $t=0$ with only $y_{k+1}=1$.
Successive integration gives a single monomial in the first exact
component. The RK stage equations can also be evaluated component
by component, even for an implicit tableau. In the first component,
the coefficient of $h^{k+1+\sum_i a_i}$ is
$\mathbf b^{\mathsf T}\!C^{a_0}A C^{a_1}\cdots A C^{a_k}\mathbf1$.
The exact coefficient is its paired iterated integral. Every word
appears this way, so one-step order at $t=0$ on these systems
gives all the required conditions over the reals.

The [fixed-dimension refinement](RK-LINEAR-TEST-DIMENSION.md)
uses matrix polynomial identities to reduce the test dimension.
Two affine variables suffice through order eight and 79 suffice
through order 256 (80 for homogeneous tests after adjoining a
constant state). This is a written implication between test
classes, not a proof these dimensions are necessary for the
stage bounds.

## A reusable pivot argument for a cropped reverse core

In the tight-pair argument above, restrict attention to the stages
through the later zero-diagonal pivot \(j\). For \(N=A^{\mathsf T}\)
and a \(C\)-invariant subspace \(U\) meeting
\(\ker(NC-CN-N^2)\) trivially, define the crop
\begin{equation}
 W\coloneqq\{\mathbf v\in U:v_i=0\text{ for }i>j\}.
\end{equation}
Suppose \(\boldsymbol\delta,N\boldsymbol\delta\in W\) and
\(a_{jj}=0\). It is enough that \(W\), rather than all of \(U\),
have dimension at most one, or more generally that \(NW\subseteq W\).

Indeed, in the one-dimensional case any nonzero
\(\boldsymbol\delta\) spans \(W\), so \(NW\subseteq W\) follows.
Let \(W_{<j}\) be the kernel of the \(j\)-th coordinate on \(W\).
If \(W/W_{<j}\) is nonzero, \(N\) acts there by zero, because
\(N\) is upper triangular and \(a_{jj}=0\). The diagonal matrix
\(C\) preserves both spaces. Thus \(NC-CN-N^2\) acts by zero on
this one-dimensional quotient, contrary to being injective,
hence surjective, on the finite-dimensional \(W\).
Therefore \(\delta_j=0\). In particular a rank-two core
qualifies if it contains a vector nonzero after \(j\).

The invariance or dimension hypothesis cannot simply be dropped.
For instance take the lower triangular rows
\((2),(0,1),(1,-2,2),(0,-2,0,3),(0,-1,1,1,0)\) and
\(\boldsymbol\delta=(0,-1,0,0,1)^{\mathsf T}\). Its two-dimensional
core spanned by \(\boldsymbol\delta,N\boldsymbol\delta\) is
\(C\)-invariant with zero clock sums, and pooling is injective
on the commutator kernel (whose generator is
\((9,-16,-12,-8,24)^{\mathsf T}\), with clock sums \(9,-12\)).
But \(N^2\boldsymbol\delta\) leaves the core and \(\delta_5=1\)
at a zero-diagonal pivot. This is a linear-algebra example, not
an order-fourteen tableau.

### A dimension test for a later nonzero coordinate

Let \(U\) be the largest \(Y\)-invariant subspace of \(M\), with
\(r=\dim(M/U)\). If \(\mathbf v,Y\mathbf v,\ldots,Y^r\mathbf v\)
belong to \(M\), then \(\mathbf v\in U\). Otherwise, the first
dependence of these vectors modulo \(U\) would give a nonzero
invariant subspace within \(M/U\). Its inverse image in \(M\)
would contradict maximality of \(U\).

For a real width-20 order-fourteen tableau, take
\begin{equation}
 Y\coloneqq I-C,\qquad M_j\coloneqq \operatorname{Ann}E_{13-j},
 \qquad
 \mathbf d\coloneqq A^{\mathsf T}\!Y^2\mathbf b-Y^3\mathbf b/3 .
\end{equation}
The [reflected row theorem](../lean/RKCert/ReviewedNative/ReflectedMoments.lean)
puts \(\mathbf d\) in \(M_3\) at order \(10+2+2=14\). Since \(Y\)
is symmetric and \(YE_j\subseteq E_{j+1}\), the first four vectors
of its orbit lie in \(M_6\). If \(e_7=15\) and the invariant core
of \(M_6\) has dimension two, then \(r=3\) and
\(\mathbf d\in U\).

Let \(t\) be the last coordinate with \(b_t(1-c_t)\ne0\), writing
\(y_t=1-c_t\). If \(c_s\ne1\), then \(t=s\); the
[full twelfth-grade result](dirk14-width-twenty-deficient-twelfth-complete/README.md)
gives \(A^{\mathsf T}\!\mathbf b=Y\mathbf b\) and hence
\(a_{ss}=y_s\). Thus \(d_s=2b_sy_s^3/3\ne0\).
If \(c_s=1\), use the [terminal-one normalization](dirk14-width-twenty-terminal-one-cubic-normalization/README.md#1-the-terminal-one-tableau-admits-two-corrections-preserving-original-low-data).
It preserves \(Y\), \(E_7\), and therefore \(U\), and gives
\(A^{\mathsf T}\!Y\mathbf b=Y^2\mathbf b/2\). At coordinate \(t\)
this says \(a_{tt}=y_t/2\), giving \(d_t=b_ty_t^3/6\ne0\).
Either way the crop strictly before \(t\) has dimension at most one.
This includes the saturated \(C(2)\) rank tuple. It provides the
needed later coordinate, but does not place the Hermite
discrepancies in \(U\) or prove pooling injective in that case.

### Six clocks before the later zero in the saturated \(C(2)\) case

Keep the hypotheses of the [saturated two-dimensional kernel](#full-rooted-order-the-saturated-two-dimensional-kernel), with \(C(2)\) and exactly two zero diagonals in the leading 19 stages. The first row is literally zero by \(C(2)\); denote the second zero pivot by \(j\). The predecessor cone including \(j\) and the origin must contain at least **six distinct clocks**. At equality, the clock of \(j\) must already occur in that cone before \(j\).

The anchored odd cuts \((1,3),(3,5),(5,6)\) give
\(14=\dim E_7^P\ge19-\nu_1-\nu_3-\nu_5\), where
\(\nu_i=\dim(\ker L\cap E_i^P)\). The first nonzero clock
\(v\) gives \((L\mathbf c)_i=-v^3/4\) at its debut, so
\(\nu_1=1\). Since \(\dim\ker L=2\), both remaining losses
are two. In particular \(\ker L\subseteq E_3^P\).

The actual commutator images give
\[
 F_9^P=LE_7^P,\qquad F_{10}^P=LE_8^P .
\]
For the upper dimensions on the left, work first on the full
tableau. A clock polynomial of degree at most five (at grade
nine) or four (at grade ten) that evaluates into the pure
defect space must vanish at zero. Write it as \(xq(x)\).
Pairing its evaluation with the ordinary weights times \(q\) is
paid through grade thirteen and gives \(\int_0^1xq(x)^2\,dx=0\).
Thus the dimensions are at most \(18-6=12\) and \(19-5=14\).
The two images on the right attain these bounds, since the
projected dimensions are \(14,16\) and the kernel has dimension
two in both.

The triangular \(L\) has exactly two zero diagonal entries and
nullity two. Its zero eigenvalue is semisimple, so
\(\ker L^{\mathsf T}\) and \(\ker L\) pair nondegenerately.
If a left-kernel vector has zero sum on each clock, it annihilates
the clock columns; it also annihilates \(F_3^P\subseteq LE_8^P\).
It therefore annihilates \(E_3^P\), hence \(\ker L\), and must
be zero. This proves injectivity of clock sums without a hypothesis
on the reverse core.

Let \(T\) be the clocks in the predecessor cone of \(j\), including
\(j\) and the origin. The full left kernel is supported there,
because the complementary triangular block has no zero diagonal.
Let \(D\subseteq T\) be the clocks at which some
\(A^{\mathsf T}\boldsymbol\ell\), for
\(\boldsymbol\ell\in\ker L^{\mathsf T}\), has nonzero clock sum.
The primitive defects in \(F_{10}^P\) imply that the value and
derivative coefficients supplied by \(\boldsymbol\ell\)
annihilate all polynomials \(g\) with \(g(0)=0\) and
\(\deg g\le10\). These coefficients determine the left-kernel
vector modulo \(\mathbf e_1\): subtract the remaining zero-clock
sum times \(\mathbf e_1\) and use the clock injectivity just proved.
With \(m=|T|+|D|\), the polynomial evaluation on the \(m-1\)
recorded coefficients has rank \(\min(10,m-1)\) by divisibility
by the prescribed simple and double roots. A nonzero coefficient
vector annihilating it therefore requires \(m\ge12\).
Consequently \(|T|\ge6\). At equality every clock in \(T\) is
derivative-live. The coordinate
\((A^{\mathsf T}\boldsymbol\ell)_j\) vanishes by support and
the zero diagonal, so the clock of \(j\) must have an earlier
occurrence. This remains a restriction on a saturated chart,
not an unrestricted width-20 exclusion.



### Triangular support bounds paid pairings in the terminal-one C(2) chart

Let \(B\) be a lower triangular matrix over a field with nullity \(k\). Take \(V\subseteq\ker B\) and \(W\subseteq\ker B^{\mathsf T}\). Suppose a family of lower triangular matrices has zero diagonal at every zero diagonal of \(B\), and for every nonzero \(\mathbf v\in V,\boldsymbol\ell\in W\) at least one member \(M\) has \(\boldsymbol\ell^{\mathsf T}M\mathbf v\ne0\). Then
\[
                         \dim V+\dim W\le k.
\]
If \(W=0\), this follows from \(V\le\ker B\), including the empty index set. Otherwise choose \(0\ne w\in W\) whose last nonzero index \(j\) is as early as possible, and let \(P=\{i:i<j\}\) and \(B_P=B[P,P]\). Lower triangularity and \(w_i=0\) for \(i>j\) give
\((B^{\mathsf T}w)_j=B_{jj}w_j=0\), so \(B_{jj}=0\).

Restriction to \(P\) maps \(V\) into \(\ker B_P\): rows \(i\in P\) of \(B\) have no input from the complement of \(P\). It is injective. Indeed, if \(v\) vanishes on \(P\), then \((Mv)_i=0\) for \(i<j\) by triangularity, and \((Mv)_j=M_{jj}v_j=0\) by the diagonal condition. As \(w_i=0\) for \(i>j\), every \(w^{\mathsf T}Mv\) is zero, forcing \(v=0\). Thus \(\dim V\le\dim\ker B_P\).

Extending by zero maps \(\ker B_P^{\mathsf T}\) injectively into \(\ker B^{\mathsf T}\): on \(P\) the restricted equation is unchanged, and outside \(P\) each entry is zero since \(B_{ik}=0\) for \(i\in P,\ k\notin P\). Its image is disjoint from \(W\), since any nonzero vector supported in \(P\) ends before \(j\). Consequently
\[
\dim V+\dim W\ \le\ \dim\ker B_P^{\mathsf T}+\dim W
\ \le\ \dim\ker B^{\mathsf T}\ =\ \dim\ker B,
\]
using equality of the nullities of a square matrix and its transpose, also for \(B_P\).

**Apply the lemma to real terminal-one \(C(2)\) DIRK14.** Use an ordinary real lower triangular width-20 tableau of full rooted order fourteen with \(C(2)\), \(u=20\), and \(t<u\), where \(u,t\) are the last supports of \(\mathbf b,(I-C)\mathbf b\), respectively. Use the [terminal-one corrections](dirk14-width-twenty-terminal-one-cubic-normalization/README.md#1-the-terminal-one-tableau-admits-two-corrections-preserving-original-low-data): they preserve full order, the needed rooted grades, and the leading commutator block strictly before \(t\). For the resulting prefix through \(t\), let \(L=CA-AC-A^2\) and use \(E_h^P,F_h^P\) for its genuine rooted and pure spaces. Write
\begin{equation}
 r_h\coloneqq \dim E_h^P,\qquad
 \nu_h\coloneqq \dim(\ker L\cap E_h^P),\qquad
 \kappa\coloneqq\dim\ker L.
\end{equation}
Here \(\kappa\) is also the original leading nullity before \(t\) by the nonzero normalized last diagonal. Since \(C(2)\) gives a literal zero first row and \(L\mathbf1=0\), the trailing block \(B\) after removing the origin has nullity \(\kappa-1\). For any polynomial \(q\), the trailing operator \(Aq(C)\) is lower triangular and has zero diagonal wherever \(B\) does.

The paid right subspace has dimension \(\nu_3-1\): take \(\mathbf v\in\ker L\cap E_3^P\) with \(v_1=0\). Write \(\mathbf v=g(C)\mathbf1+\mathbf f\), with \(\mathbf f\in F_3^P\), \(g=xg_0\), and \(\deg g_0\le2\). As in the [grade-three debut](https://github.com/dzhang314/RKResearch/blob/a3d761a99/ai-generated/research/DIRK-LINEAR-WORD-BOUND.md#the-saturated-c2-chart-forces-three-zero-diagonals), \(F_3^P\) meets \(\ker L\) trivially: the cubic defect \(AC^2\mathbf1-C^3\mathbf1/3\) spans it, and the first nonzero clock \(a\) gives entry \(a^3/6\) and commutator entry \(-a^5/24\). Thus \(g_0\ne0\) whenever \(\mathbf v\ne0\); its choice is unique by polynomial separation at grade three.

For the paid left subspace take \(a=9\) or \(10\), write \(\mathbf w=(I-C)\mathbf b\), and set
\begin{equation}
 Z_a\coloneqq\operatorname{Ann}E_a^P\ \oplus\
       \{p(C)\mathbf w:\deg p\le12-a\}\ \oplus\ \mathbb R\mathbf e_1 .
\end{equation}
The sum is direct by the positive \(x(1-x)\) Gram test against \(xp(x)\) and then the constant. It lies in \(\operatorname{Ann}F_a^P\), since the weighted rows are paid at \(a+1+(12-a)=13\). In particular \(Z_a\subseteq\operatorname{Ann}LE_{a-2}^P\). Its dimension is \(t-r_a+14-a\). Intersect it with \(\ker L^{\mathsf T}\) inside that ambient annihilator, of dimension \(t-r_{a-2}+\nu_{a-2}\), to obtain dimension at least \(\kappa+14-a+r_{a-2}-r_a-\nu_{a-2}\).

In this intersection the kernel of the map to \(p\) has dimension at most \(t-r_a\). Indeed all left rows have zero coordinate at \(t\); on \(\operatorname{Ann}E_a^P\) this is an effective condition because the [reflected cubic](../lean/RKCert/ReviewedNative/ReflectedMoments.lean#L176-L183) belongs to that annihilator and has entry \(b_t(1-c_t)^3/6\ne0\). The additional line \(\mathbb R\mathbf e_1\) restores at most one dimension. Choose a complement of this kernel and gauge away the origin component. It gives a paid left subspace of the trailing block of dimension at least
\[
                     \kappa+14-a+r_{a-2}-\nu_{a-2}-t .
\]

For a nonzero chosen left vector \(\boldsymbol\ell\), put \(\boldsymbol\mu=A^{\mathsf T}\boldsymbol\ell\). It annihilates \(F_{a-1}^P\). Its scalar moments through degree \(a-1\) have density
\[
 \int_x^1(1-y)p(y)\,dy=(1-x)^2r(x),\qquad
 r\ne0,\quad\deg r\le12-a .
\]
This follows by applying the polynomial primitive discrepancy in \(F_a^P\) and integrating the scalar density \((1-x)p(x)\) of \(\boldsymbol\ell\) by parts. Consequently, for \(\deg q\le a-4\) the mixed moment is
\[
 \boldsymbol\ell^{\mathsf T}Aq(C)\mathbf v
       =\int_0^1 x(1-x)^2r(x)g_0(x)q(x)\,dx.
\]
Take \(q=rg_0\); its degree \(14-a\) is within \(a-4\) for both \(a=9,10\). The positive integral proves the required nonzero pairing for each nonzero paid pair.

**What the ranks force.** Applying the support lemma gives
\[
 \nu_{a-2}-\nu_3\ge r_{a-2}+14-a-t .
\]
For \(a=9\), the [anchored odd cuts](#six-clocks-before-the-later-zero-in-the-saturated-c2-case) give \(r_7\ge18-\nu_3-\nu_5\) using only the literal origin and the true weighted order budget. Hence
\[
                      t+\nu_5+\nu_7\ge23,\qquad t+2\kappa\ge23 .
\]
In particular \(\kappa=3\) requires \(t\ge17\), and \(t=17\) requires \(\nu_5=\nu_7=3\) and \(r_7+\nu_3=15\). These intermediate constraints do not require a terminal coordinate mark or full \(E_{11}\); the equality case is ruled out below.

For \(a=10\), one gets \(\nu_8-\nu_3\ge r_8+4-t\). Since the reverse rank budget gives \(r_8\le t-3\), this forces a new kernel direction between grades three and eight exactly when \(r_8=t-3\). In the saturated case \(\kappa=2\), the [saturation argument](#full-rooted-order-the-saturated-two-dimensional-kernel)
gives \(t=19,e_7=15,e_8=17\). The terminal coordinate mark then gives
\(r_7=14,r_8=16\). The odd bound forces \(\nu_3=\nu_5=2\), while this
new inequality gives \(\nu_8\ge3\). Thus the entire saturated
terminal-one \(C(2)\) case is impossible. The earlier
[direct proof](https://github.com/dzhang314/RKResearch/blob/fb8724f92ff3405008b6ec2ca4eb1388957c86af/ai-generated/research/DIRK-LINEAR-WORD-BOUND.md#the-saturated-c2-chart-is-impossible)
is retained at its original revision.

At \(\kappa=3,\nu_3=2,\nu_8=3\), these estimates can guarantee just one
direction per side, not a second pair. The endpoint dimension credit
is earned for \(a\le10\); applying it at \(a=11\) would need a separate
argument on \(\operatorname{Ann}E_{11}^P\).

These are real full-order restrictions on the terminal-one \(C(2)\) chart. The rank proof neither excludes all \(\kappa\ge3\) nor changes the unrestricted width interval.

### An extremal pure direction rules out equality in the terminal-one \(C(2)\) budget

Keep the real terminal-one \(C(2)\) hypotheses and the normalized prefix of the [paid support argument](#triangular-support-bounds-paid-pairings-in-the-terminal-one-c2-chart). For \(\kappa\ge3\) the stronger bound is
\[
                              t+2\kappa\ge24 .
\]
In particular \(\kappa=3\) requires \(t\ge18\). The argument uses full rooted order fourteen, not just the word conditions.

**One cubic relation on a prefix.** Put \(\mathbf h=AC^2\mathbf1-C^3\mathbf1/3\). It spans \(F_3\) under \(C(2)\); at the first nonzero clock \(a\), the diagonal is \(a/2\) and \(h\) first takes the value \(a^3/6\). Suppose on some leading prefix \(C\mathbf h=a\mathbf h\) and \(A\mathbf h=(a/2)\mathbf h\). Then
\begin{equation}
 \mathbf u\coloneqq\mathbf c-6\mathbf h/a^2
\end{equation}
satisfies \(A\mathbf u=C\mathbf u/2\) and \(A(C\mathbf u)=C^2\mathbf u/3\) there. These follow by substitution from \(A\mathbf c=C^2\mathbf1/2\) and the definition of \(\mathbf h\). At the first nonzero coordinate of \(\mathbf u\) the clock is nonzero, since \(\mathbf h\) is supported at clock \(a\). The two identities would give different values for the same diagonal, so \(\mathbf u=0\). Thus the clock and cubic columns there are proportional, with clocks only \(0,a\).

In particular, on the full weighted prefix \(F_4^P\) cannot equal \(F_3^P\). If they were equal, the genuine \(A,C\) advances would make both \(A\mathbf h,C\mathbf h\) multiples of \(\mathbf h\), with the above multipliers by its first nonzero entry. But \(\mathbf w^{\mathsf T}\mathbf h=0\) and \(\mathbf w^{\mathsf T}\mathbf c=1/6\), where \(\mathbf w=(I-C)\mathbf b\). Thus \(\dim F_4^P\ge2\), and the five anchored clock columns give \(r_4\ge7\). The clock separation uses the positive weighted Gram test on \(xq(x)\) paired with \(q\) of degree at most three, within the prefix moment budget.

**A two-dimensional fourth defect space forces the anchored kernel into one suffix direction.** Suppose \(\nu_4=\kappa\), \(\dim F_4^P=2\), and there is a left-kernel row with a nonzero paid grade-ten density as in the preceding argument. Let \(z\) be the last zero diagonal of the prefix commutator. Solving the subsequent nonzero diagonals produces a right-kernel vector \(\mathbf v_*\) supported from \(z\) with nonzero coordinate there. It lies in \(E_4^P\) by \(\nu_4=\kappa\). The actual transpose advance \(\boldsymbol\mu=A^{\mathsf T}\boldsymbol\ell\) of the chosen paid left row is supported strictly before \(z\): its last possible input coordinate is itself a zero diagonal of \(A\), at or before \(z\).

Write \(\mathbf v_*=g(C)\mathbf1+\mathbf f\), with \(\mathbf f\in F_4^P\), \(g=xg_0\), and \(\deg g_0\le3\). The paid left density is \((1-x)^2r(x)\), with \(r\ne0\), \(\deg r\le2\), and moments through degree nine; \(\boldsymbol\mu\) annihilates \(F_9^P\). Test with \(q=rg_0\), of degree at most five. The actual supports give zero, while \(q(C)\mathbf f\in F_9^P\) and the scalar pairing gives \(\int_0^1 x(1-x)^2(rg_0)^2\,dx\). Thus \(g_0=0\) and \(\mathbf v_*\in F_4^P\).

Now \(F_4^P=\operatorname{span}(\mathbf h,\mathbf v_*)\), since \(L\mathbf h\ne0\) at its first nonzero entry. On the rows strictly before \(z\), this space restricts to the cubic line. If there is a nonzero clock \(a\) among those rows, comparing its cubic debut gives \(C\mathbf h=a\mathbf h\) and \(A\mathbf h=(a/2)\mathbf h\) there. The cubic relation just proved gives only clocks \(0,a\), with \(\mathbf h\) proportional to \(\mathbf c\). Otherwise those rows have only zero clocks and \(\mathbf h=0\).

Every anchored right-kernel vector belongs to \(E_4^P\), so on those rows it is a multiple of \(\mathbf c\): its scalar polynomial has zero constant term, its pure part restricts to the cubic line, and only the two indicated clocks occur. In the nonzero-clock case the first nonzero entry of \(L\mathbf c\) there is \(-a^3/4\), so the multiple must vanish. In the zero-clock case the vector vanishes there directly. Consequently the whole anchored right kernel is supported from \(z\). That suffix kernel has dimension one, whereas the anchored right kernel has dimension \(\kappa-1\ge2\), a contradiction.

**Pay these hypotheses at equality.** If \(t+2\kappa=23\), the earlier inequality \(t+\nu_5+\nu_7\ge23\) forces \(\nu_5=\nu_6=\nu_7=\kappa\). The anchored even steps and the reverse rank cap give
\[
 t-3\ \ge\ r_8\ \ge\ r_4+13-\nu_4-\nu_6\ \ge\ 20-2\kappa=t-3 .
\]
Thus \(r_4=7,\ \dim F_4^P=2,\ \nu_4=\kappa,\ r_8=t-3\). The grade-ten paid left dimension bound is then \(\kappa+4+r_8-\nu_8-t=1\). This is exactly the excluded case, proving the stronger budget. No terminal coordinate mark in \(E_7\) or full \(E_{11}\) is needed.

At the next equality \(t+2\kappa=24\), the same even estimate forces \(\nu_6=\kappa\) and leaves only
\[
 (r_4,\nu_4,r_8)\in
 \{(7,\kappa,t-4),\ (7,\kappa-1,t-3),\ (8,\kappa,t-3)\}.
\]
Indeed the tuple \((7,\kappa,t-3)\) would again have a paid extreme direction. In particular at \(\kappa=3,t=18\) this argument does not eliminate a rank gap at grade eight, a later right-kernel entry, or a three-dimensional fourth pure space. The unrestricted width-20 problem remains open.

### A rooted square rules out a grade-five last-zero direction

In the normalized real terminal-one \(C(2)\) width-20 chart of [full rooted order fourteen](dirk14-width-twenty-terminal-one-cubic-normalization/README.md#1-the-terminal-one-tableau-admits-two-corrections-preserving-original-low-data), retain the weighted prefix \(P\) through \(t<u=20\). Use \(L=CA-AC-A^2\), \(r_j=\dim E_j^P\), \(\nu_j=\dim(\ker L\cap E_j^P)\), and \(\kappa=\dim\ker L\) as in the [paid support argument](#triangular-support-bounds-paid-pairings-in-the-terminal-one-c2-chart). If \(r_5=9\) and \(r_8=t-3\), then the canonical right-kernel vector beginning at the last zero diagonal of \(L\) does not belong to \(E_5^P\). In particular, \(\nu_5<\kappa\). No endpoint-coordinate mark, reflected quartic identity, or assumption on \(r_7\) is needed.

**The support test.** Suppose a right vector \(\mathbf v\) of rooted grade at most \(d\ge2\) is supported from row \(z\), with \(v_z\ne0\), \(a_{zz}=0\), and scalar profile \(g\), where \(g(0)=0\) and \(\deg g\le d\). Suppose a row \(\boldsymbol\ell^{\mathsf T}\) supported through \(z\) annihilates the pure space \(F_{2d}^P\) and acts on scalar profiles of degree at most \(2d\) by the density \((1-x)p(x)\) plus a possible evaluation at zero, for a nonzero polynomial \(p\) of degree at most two. Then \(g=0\).

Indeed put
\begin{equation}
 T(x)\coloneqq\int_x^1(1-y)p(y)\,dy=(1-x)^2R(x),\qquad \deg R\le2 .
\end{equation}
Here \(R\ne0\) because \(p\ne0\). Triangularity gives \(Aq(C)\mathbf v=0\) through \(z\) for every polynomial \(q\). For \(\deg q\le d-1\), testing this vector against \(\boldsymbol\ell\) reads the scalar primitive of \(gq\) at grade at most \(2d\). Interchanging the integrals gives \(\int_0^1 T gq=0\); the primitive vanishes at zero.

Use just one additional coupling, the pure rooted relation
\[
             \mathbf v\odot\mathbf v-2A\bigl(g'(C)\mathbf v\bigr)\ \in F_{2d}^P .
\]
The two terms have grade at most \(2d\) and identical scalar profiles, since \(g^2=2\int_0^x g'(y)g(y)\,dy\). The first term is the rooted sum of the two formal copies of the input; the second only advances a clock multiple of it. The \(A\)-term vanishes through \(z\), so applying \(\boldsymbol\ell\) gives \(\ell_z v_z^2=0\). Thus \(\ell_z=0\) and every \(\boldsymbol\ell^{\mathsf T}q(C)\mathbf v\) vanishes by support. For \(\deg q\le d\) its scalar value is \(\int_0^1 (1-x)p\,gq\), with zero contribution at the origin. Integration by parts gives \(\int_0^1 T(g'q+gq')=0\). The \(gq'\) term vanishes by the already paid primitive tests. Consequently
\begin{align}
 \int_0^1(1-x)^2 Rgq\,dx&=0 &&(\deg q\le d-1),\\
 \int_0^1(1-x)^2 Rg'q\,dx&=0 &&(\deg q\le d).
\end{align}
These two identities cannot hold for \(g\ne0\). In that case \(Rg'\) is nonzero with degree at most \(d+1\), so the second identity forces degree exactly \(d+1\) (otherwise test against \(Rg'\)). It is therefore proportional to the monic degree-\((d+1)\) orthogonal polynomial for \((1-x)^2\,dx\). The usual sign-change test proves all its \(d+1\) roots are simple and in \((0,1)\): with fewer sign changes, multiply by their linear factors to get a nonzero fixed-sign integrand. Hence \(R\) is quadratic, and \(g'\) has \(d-1\) distinct roots, disjoint from those of \(R\).

Gaussian quadrature at the roots of \(Rg'\) is exact through degree \(2d+1\): divide the integrand polynomial by \(Rg'\) and integrate its interpolating remainder. The weights are positive by integrating the squares of its degree-\(d\) cardinal polynomials. In the first identity choose \(q\) to be each cardinal on the \(d-1\) roots of \(g'\), of degree \(d-2\). The integrand polynomial \(Rgq\) has degree at most \(2d\). The two \(R\)-nodes drop out, so \(g\) vanishes on all \(d-1\) roots of \(g'\). Each is a double root of \(g\); together with the distinct root at zero this requires degree at least \(2d-1>d\). This proves the support test.

**Pay the hypotheses and rule out purity.** At \(r_8=t-3\), the [grade-ten paid left dimension](#triangular-support-bounds-paid-pairings-in-the-terminal-one-c2-chart) is at least \(\kappa+4+r_8-\nu_8-t\ge1\). Choose such a row with its nonzero quadratic-or-lower \(p\); the ordinary payment is \(10+1+2=13\) in rooted grade. Let \(z\) be the last zero diagonal of \(L\); the last nonzero entry of any left-kernel row is at a zero diagonal of \(L\), so our row is supported through \(z\). Also \(L_{zz}=-a_{zz}^2\), and solving the invertible later diagonals gives the canonical right vector \(\mathbf v_*\) with \(v_{*z}\ne0\). The preceding test at \(d=5\) makes \(\mathbf v_*\) pure if it belongs to \(E_5^P\): its scalar profile vanishes at zero since \(\mathbf v_*\) and all pure columns vanish at the literal first stage. The indices are legitimate because \(LE_3^P\subset F_5^P\), \(\dim E_3^P=5\) and \(\dim F_5^P=3\) give \(\nu_3\ge2\), hence there are at least two zero diagonals and \(z>1\). These dimensions follow from the anchored clock split: the origin and the weighted tests through degree four separate the degree-five clock columns, so \(r_5=9\) leaves three pure directions; at grade three the only pure line is generated by
\begin{equation}
 \mathbf h\coloneqq A C^2\mathbf1-C^3\mathbf1/3
\end{equation}
by \(C(2)\). Its first nonzero entry, at the first nonzero clock \(a\), is \(a^3/6\); the corresponding entry of \(L\mathbf h\) is \(-a^5/24\). In particular \(F_3^P\cap\ker L=0\).

We use a simple causal observation on any leading crop: if a space \(W\) is invariant under \(A,C\) and contains the restricted \(\mathbf h\), then it contains the restricted \(\mathbf c=C\mathbf1\). Otherwise choose \(\mathbf u=\mathbf c-\boldsymbol\eta\) with \(\boldsymbol\eta\in W\) supported on nonzero clocks, making its first nonzero row \(j\) as late as possible. This restriction on \(\boldsymbol\eta\) is harmless because the projector onto the nonzero clock eigenspaces is a polynomial in \(C\) and preserves \(W\). Now \(c_j\ne0\); no element of \(W\) can have all earlier entries zero and a nonzero \(j\)-entry, since projecting that element to nonzero clocks and subtracting a multiple would postpone \(j\). By \(C(2)\), the definition of \(\mathbf h\), and invariance, both \(A\mathbf u-C\mathbf u/2\) and \(AC\mathbf u-C^2\mathbf u/3\) are in \(W\). They vanish before \(j\) by triangularity, so they vanish at \(j\). This forces \(a_{jj}=c_j/2=c_j/3\), impossible.

Neither \(F_3^P=F_4^P\) nor \(F_4^P=F_5^P\) can hold: a pure plateau would make the space \(A,C\)-invariant, and the causal observation on \(P\) would give \(\mathbf c\) pure, contrary to \(\mathbf w^{\mathsf T}\mathbf c=1/6\) for the weighted output \(\mathbf w=(I-C)\mathbf b\). Thus \(\dim F_4^P=2\). On the crop strictly before \(z\), take \(W=F_4^P|_{<z}\). If the presumed pure \(\mathbf v_*\) is not in \(F_4^P\), it spans the quotient \(F_5^P/F_4^P\) and vanishes on the crop, so \(W\) is \(A,C\)-invariant. If it is in \(F_4^P\), that space is spanned by \(\mathbf h,\mathbf v_*\) and restricts to the invariant cubic line, using the genuine grade-four advances of \(\mathbf h\). In either case the observation puts \(\mathbf c|_{<z}\) in \(W\).

Choose a nonzero anchored \(\mathbf v_3\in\ker L\cap E_3^P\) using \(\nu_3\ge2\), with scalar profile \(xg_0(x)\), \(\deg g_0\le2\) and \(g_0\ne0\). Its crop lies in \(W\) by clock invariance and the grade-three pure split. It is supported there on at most one clock. Indeed \(W\) decomposes by actual clock, with at most two components. If there are two and a nonzero clock occurs on the crop, the component at the first such clock \(a\) is the constant indicator line, by projecting \(\mathbf c\). But \(\mathbf v_3\) vanishes on the initial all-zero-clock rows by causality, so at that first nonzero clock \(L\mathbf v_3=0\) and \(L_{jj}=-a^2/4\) make its indicator coefficient zero. If all crop clocks are zero the assertion also holds.

Choose a nonzero polynomial \(H\) of degree at most one vanishing at this clock if necessary. The row \(A^{\mathsf T}\boldsymbol\ell\) is supported strictly before \(z\), kills \(F_9^P\), and has density \((1-x)^2R(x)\) through degree nine. Testing \(\mathbf v_3\) with the clock multiplier \(H^2 Rg_0\) of degree at most six gives zero by support but reads
\[
                    \int_0^1 x(1-x)^2\bigl(H Rg_0\bigr)^2\,dx>0.
\]
Thus the pure \(\mathbf v_*\) is impossible, proving the claim. In particular, when \(\kappa=3,t=18,r_5=9,r_8=15\), the late grade-five entry is excluded. This test does not exclude grade-six entry: its square would have grade twelve, not ten. This is a written full-rooted-order restriction of the specified real chart, not a width-20 exclusion or a new Lean result.
