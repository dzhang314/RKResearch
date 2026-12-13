# A sharp cutoff for detecting a nonzero rooted series

An $s$-stage tableau over any field has zero elementary weights on all
rooted trees if they vanish through order $1+G_{s-1}$, where

$$
G_0\coloneqq 0,\qquad
G_d\coloneqq \max_{1\le k\le d} k(G_{d-k}+1)\quad(d\ge1).
\tag{1}
$$

The cutoff is exact over every field with at least four elements, even for
ERK and for lower triangular tableaux with any prescribed common diagonal.
The output weights are arbitrary; no consistency or order condition is
assumed. The cutoff concerns the raw elementary weights
$\mathbf b^{\mathsf T}\boldsymbol\Phi_t(A)$, without multiplying by tree
factorials.

## Upper bound: refine the partition of stages

The grade of a tree is its order minus one. Over the coefficient field
$K$, set

$$
E_g\coloneqq \operatorname{span}_K\{\boldsymbol\Phi_t(A): |t|\le g+1\}.
\tag{2}
$$

Extension applies $A$ and increases grade by one; rooted sum multiplies
the vectors entrywise and adds their grades. Thus $A E_g\subseteq E_{g+1}$,
and entrywise products of $E_g$ and $E_h$ lie in $E_{g+h}$.

Start with the algebra $W=K\mathbf1$. At each step $W$ consists of all
vectors constant on the blocks of a stage partition. If $AW\subseteq W$,
then $W$ contains every Butcher weight vector by extension and rooted sum.
Otherwise choose $\mathbf v\in AW\setminus W$ and refine each block by the
values of $\mathbf v$ on it. Suppose this adds $k$ blocks and
$W\subseteq E_g$. To obtain the algebra of the refined partition, it
suffices to construct its block indicators.

- **One block splits.** Subtract from $\mathbf v$ a vector in $W$
  taking one attained value on each old block. The difference is zero
  outside the split block and on one of its new pieces. Polynomials of
  degree at most $k$ in the difference, with zero constant term,
  give the indicators of the other $k$ pieces by interpolation. Subtract
  these indicators from the old indicator to obtain the last one.
- **Several blocks split.** In an old block that splits into $k_B+1$
  pieces, use degree-$k_B$ interpolation in $\mathbf v$, and multiply
  by that block's old indicator. Since $k_B\le k-1$, the resulting grade
  is at most $g+k_B(g+1)\le k(g+1)$.

In either case the refined algebra lies in $E_{k(g+1)}$ and has dimension
$\dim W+k$. The refinement ends when $W$ is $A$-invariant, and the
total dimension gain is at most $s-1$. Recurrence (1) maximizes the final
grade bound over sequences of gains, and $G_d\ge G_{d-1}+1$ by taking
$k=1$. The full span of the weight vectors is therefore already
$E_{G_{s-1}}$. An output functional that vanishes on this span vanishes
on every rooted tree.

## Sharpness: add rows that take divided differences

Start with an explicit zero row and let $L$ read its coordinate. The
first nonzero tree evaluation of $L$ is at the leaf and has value one.
Suppose the first nonzero evaluation occurs at order $N$ and has value
one on some tree of that order. Choose $k+1$ distinct field elements
$x_0=0,x_1,\ldots,x_k$ and append $k$ rows whose entries on the old
stages are the coefficients of $x_iL$, for $1\le i\le k$. There are no
dependencies among the new rows. For the next output use the functional

$$
\widetilde L(\mathbf z)\coloneqq
 \sum_{i=0}^{k}\frac{z_i}{\prod_{0\le m\le k,\;m\ne i}(x_i-x_m)},
\tag{3}
$$

where $z_0$ is the original zero-row coordinate and $z_i$ for $i>0$
are the new coordinates.

For a tree with $\ell$ children, the component of its Butcher weight
vector on the $i$-th new row is $x_i^\ell$ times the product of the $L$-evaluations of its children.
The same formula holds at the zero row, with the leaf giving one.
Formula (3) takes the degree-$k$ coefficient of the interpolation
polynomial. It kills the powers $x^\ell$ for $\ell<k$ and returns one
on $x^k$. Thus a nonzero evaluation requires at least $k$ children,
each of order at least $N$. Taking $k$ copies of the order-$N$ tree
gives value one at exactly order $1+kN$. The first nonzero grade is
now $k((N-1)+1)$, the update in (1).

Choose successive gains $k$ attaining the maximum in (1), with sum $s-1$.
The construction uses $s$ stages and first gives a nonzero output at
order $1+G_{s-1}$. The recurrence calculation below shows that $k\le3$
suffices, so four field elements are enough.

To prescribe a common diagonal $\gamma$, replace $A$ by $A+\gamma I$.
In the [edge-contraction expansion](../../lean/RKCert/ReviewedNative/DiagonalTreeShiftMatrix.lean#L54)
the term with no contraction is the original weight and each other term
uses a strictly smaller tree. Consequently the first nonzero order and
its value survive the shift. This also proves sharpness for strict SDIRK
when $\gamma\ne0$.

## The recurrence and the two-tableau cutoff

Each gain $k$ acts on the previous grade by

$$
f_k(x)\coloneqq k(x+1).
\tag{4}
$$

Gains may be taken in nondecreasing order, since
$f_b(f_a(x))-f_a(f_b(x))=b-a$. A gain $k\ge4$ can be replaced by
$2,k-2$, increasing the result by $(k-4)x+2k-6$. Replacing two gains
of one by a gain of two increases the result by $x\ge0$. If there
are at least four gains of two, replace the last three with two
gains of three: the increase is $x-2$, with $x\ge2$ because an earlier
gain of two remains. Thus some optimal sorted sequence has at most
one gain of one and at most three gains of two. It ends with a gain of three
when $d\ge8$. This gives

$$
\begin{aligned}
(G_0,\ldots,G_7)&=(0,1,2,4,6,10,15,22),\\
G_d&=3(G_{d-3}+1)\quad(d\ge8),\\
1+G_{5+3m+r}&=\frac{q_r\,3^m-1}{2}
\quad(m\ge0,\ 0\le r\le2),\qquad (q_0,q_1,q_2)=(23,33,47).
\end{aligned}
\tag{5}
$$

**Corollary.** Two tableaux over the same field, with at most $s$ and
$s'$ stages, have identical full rooted series if their elementary
weights agree through order $1+G_{s+s'-1}$. Apply the upper bound to
their block diagonal matrix with the second output row negated.
Sharpness against a zero series does not assert sharpness for two
separately prescribed stage bounds.

## Sharper comparison using the two stage budgets

Collapse each tableau's equal stage profiles; write $A,B$ for the induced matrices and $m,n$ for their widths. Set
$$
a\coloneqq G_{m-1},\qquad b\coloneqq G_{n-1},\qquad
h\coloneqq \max(2b,b+1),\qquad
C_m\coloneqq \sum_{j=0}^{m-1}(1+G_j).
\tag{6}
$$
Agreement through order $h+m(a+1)$ suffices for arbitrary tableaux; for lower triangular tableaux, $1+h+C_m$ also suffices. Either orientation may be used, and the direct-sum bound above remains available.

**Reduce comparison to pure-left defects.** The joint weight vectors through grade $b$ project onto the whole right stage algebra $K^n$. Choose a linear section $S$ of this projection in that grade, with $S(\mathbf1)=(\mathbf1,\mathbf1)$. The vectors
$$
S(\mathbf y)\odot S(\mathbf z)-S(\mathbf y\odot\mathbf z),\qquad
(A\oplus B)S(\mathbf y)-S(B\mathbf y)
\tag{7}
$$
have zero right component and grade at most $h$. Call these the section defects. Start with their left supports and follow every edge $i\to j$ with $A_{ji}\ne0$. The span $I$ of the resulting left coordinate axes is an $A$-invariant coordinate ideal. The joint reachable algebra is exactly $S(K^n)+(I,0)$: this sum contains the unit and is closed under products and extension by (7). Conversely, a supported axis of a pure-left defect can be isolated by multiplying by a joint weight-vector combination whose left projection is that coordinate indicator. Such a combination has grade at most $a$. Repeating after each matrix action obtains all axes of $I$.

The initial isolation costs at most $a$, and a simple path has at most $m-1$ edges at cost $a+1$ each. Thus the whole joint algebra is spanned through grade $h+a+(m-1)(a+1)$, giving the arbitrary-tableau bound.

**Use chronology instead of isolating each axis forward.** In the lower triangular case, order the collapsed classes by their earliest representatives, so the matrices stay lower triangular. Call a left stage visible if it can feed a nonzero left output weight, including its own. If the output kills the section but is nonzero on $I$, some section defect has a nonzero component at a visible stage.

Build the coordinate functionals of visible stages on pure-left inputs, descending in stage number. At $j$, start from the output row if its $j$-th weight is nonzero; otherwise take the coordinate functional at a visible $k>j$ with $A_{kj}\ne0$, followed on its input by $A$. Subtract coefficients at positions greater than $j$ using the functionals already constructed; every such position with nonzero coefficient is visible. Now the row is supported through $j$ and has a nonzero $j$-th coefficient. Multiply its input by a joint mask whose left restriction to the first $j$ stages is the $j$-th indicator, and divide by that coefficient.

The mask costs at most $G_{j-1}$: distinct left profiles among the first $j$ stages stay distinct on that prefix by triangularity, and a tree combination on the prefix lifts to the joint tableau. Matrix action costs one grade; taking linear combinations costs at most the maximum of their grades. Thus all these functionals act on a section defect at a total grade at most $h+C_m$. A nonzero component at a visible stage therefore gives a nonzero joint output by order $1+h+C_m$.

For equal stage budgets $s$, this is at most $\tfrac{13}{2}(1+G_{s-1})$: grouping the sum in threes uses $1+G_j\ge3(1+G_{j-3})$ for $j\ge3$. Over a field with at least four elements, the sharp explicit construction already gives two $s$-stage tableaux that agree below order $1+G_{s-1}$ and differ there. Use the same $A$ with outputs $\mathbf q$ and $\mathbf q+\mathbf u$, where $\mathbf u$ is the distinguishing output. For $s\ge2$, $\mathbf u^{\mathsf T}\mathbf1=0$, so both tableaux can be consistent by choosing $\mathbf q^{\mathsf T}\mathbf1=1$. Thus the worst-case comparison order for ERK grows as $\Theta(3^{s/3})$ over those fields.
