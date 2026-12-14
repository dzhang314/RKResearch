# Raising the classical four-stage RK method to order five

The classical RK4 tableau is a genuine four-stage prefix of a six-stage explicit method of exact order five. The two new stages must be connected: no parallel terminal bank, however large, can raise **any** four-stage order-four prefix to order five. For the classical prefix the six-stage completions have a short exact classification, and the one extra nonlinear condition in the classification excludes all of them over \(\mathbb F_7\).

## Why the two new stages must interact

We first show that order five requires a dependency between new stages. The key is that the Butcher weight vectors through order three already span the four original stages. A parallel extension cannot change the value of the order-five tall tree without violating an order condition on that span.

Let \(H\) be the strictly lower triangular stage matrix of the four-stage prefix and \(\mathbf c\) its vector of abscissae. We give the same argument for any nonnegative integer \(m\). Suppose the row \(L\) is exact through order four for the functional
\begin{equation}
 \ell_m(P)\coloneqq \frac{1}{m!}\int_0^1(1-X)^m P(X)\,dX.
\end{equation}
Here exactness means the order condition for a tree \(t\) uses the target \(\ell_m(X^{|t|-1})|t|/t!\). Work first over a field with \((m+5)!\ne0\). The tall-four equation makes the three adjacent \(H\)-entries nonzero. Thus \(\mathbf1,\mathbf c,H\mathbf c\) are independent. If \(\mathbf c^{\odot2}\) were in their span, the first and second coordinates would give
\[
 \mathbf c^{\odot2}=c_2\mathbf c+\gamma H\mathbf c,\qquad c_2\ne0.
\]
Applying \(L\) and \(LH\) to this relation gives \(2=(m+3)c_2+\gamma\) and \(2=(m+4)c_2+\gamma\), respectively, by the corresponding order conditions. This contradicts \(c_2\ne0\). The child profiles through order three therefore span the whole prefix.

A row exact for \(\ell_{m+1}\) through four would agree with \(LH\) on these spanning columns, by the order conditions for extensions of those trees. But \(LH\) kills \(H^3\mathbf1\) and the required tall-four value is \(1/(m+5)!\). For \(m=0\), any pure parallel extension through order five supplies exactly the impossible \(\ell_1\) row, namely \(\mathbf b^{\mathsf T}\! A\) restricted to the prefix; this row has no suffix support. The same impossibility over a nonzero commutative unital ring with \(5!\) a unit follows by reduction modulo any maximal ideal. Neither distinct clocks nor unchanged output weights were assumed.

## Classification with two new stages

Keep exactly the classical four incoming rows, with clocks \(0,\tfrac12,\tfrac12,1\); old output weights may change. Over a nonzero commutative unital ring with \(5!\) a unit, the exact order-five six-stage completions are uniquely parametrized by ordered clock pairs \(x=c_5,\ y=c_6\) satisfying
\[
 (x-\tfrac12)(y-\tfrac12)=-\tfrac1{20},
 \qquad\text{all pairwise differences between entries of }(0,\tfrac12,1,x,y)
       \text{ are units}.                                           \tag{1}
\]
The order of \(x\) and \(y\) in the pair specifies physical chronology, not their numerical order.

### Necessity

We first use the order conditions to separate the new abscissae from the old ones and force a nonzero tap from stage 5 to stage 6. We then determine the output weights and show that the two new rows are uniquely determined.

\begin{equation}
 P(X)\coloneqq X(X-\tfrac12)(X-1),\qquad a\coloneqq A_{65}.
\end{equation}
The vector \(P(\mathbf c)\) vanishes on the prefix. The order conditions give
\[
 \mathbf b^{\mathsf T}\! P(\mathbf c)=0,\qquad
 \mathbf b^{\mathsf T}\! C P(\mathbf c)=-\tfrac1{120},\qquad
 \mathbf b^{\mathsf T}\! A P(\mathbf c)=\tfrac1{120}.
\]
The first two equations follow from quadrature. The third comes from applying the order conditions for extensions to the same linear combination of bush trees. Thus
\[
 (y-x)b_5P(x)=\tfrac1{120},\quad
 b_6P(y)=-b_5P(x),\quad
 b_6aP(x)=\tfrac1{120}.                                             \tag{2}
\]
A product that is a unit in a commutative ring has only unit factors. This proves every separation in (1), as well as \(a,b_5,b_6\) units.

\begin{equation}
 \mathbf d\coloneqq A\mathbf c,\qquad \mathbf g\coloneqq\mathbf d-\mathbf c^{\odot2}/2.
\end{equation} On the classical prefix \(\mathbf g=(0,-1/8,1/8,0)\). The order conditions set \(\mathbf b^{\mathsf T}\! C^j\mathbf g=0\) for \(j=0,1,2\). These three moments separate the three possible clocks of its weighted support by the unit Vandermonde matrix. Hence \(b_2=b_3\) and \(g_5=g_6=0\). The order-five root with two size-two children gives \(\mathbf b^{\mathsf T}\! \mathbf d^{\odot2}=1/20\); subtract the known clock and cross terms to get \(\mathbf b^{\mathsf T}\! \mathbf g^{\odot2}=0\). This now says \((b_2+b_3)/64=0\), so \(b_2=b_3=0\). The four remaining clocks must integrate \(X(X-1)(X-x)(X-y)\) exactly. Its integral is \(-1/120-(x-\tfrac12)(y-\tfrac12)/6\), proving (1).

To determine the new rows, consider two more combinations that vanish on the prefix: \(\mathbf e-\mathbf d/2\) and \(\mathbf f-(C-I/2)\mathbf d\), with
\begin{equation}
 \mathbf e\coloneqq A\mathbf c^{\odot2},\qquad \mathbf f\coloneqq A\mathbf d.
\end{equation}
The mixed-tree order conditions give zero for both under \(\mathbf b^{\mathsf T}\) and give \(1/240\) and \(-1/240\), respectively, under \(\mathbf b^{\mathsf T}\! C\). For vectors supported on the last two coordinates, these two rows determine the vector uniquely by (2). Necessarily
\[
 \mathbf e=\mathbf d/2-P(\mathbf c)/2,\qquad
 \mathbf f=(C-I/2)\mathbf d+P(\mathbf c)/2.                           \tag{3}
\]

### Construction and verification

Take the interpolatory weights at \(0,1,x,y\) and set \(b_2=b_3=0\). They integrate polynomials through degree four by (1). Set \(a=1/(120b_6P(x))\), equivalently \(a=(x-y)P(y)/P(x)\), using the first two identities of (2), which already follow from quadrature. On the prefix \(\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf d\) are a basis (its determinant up to sign is \(1/16\)). Choose the fifth strict row to have the following four evaluations on the basis vectors
\[
 x,\qquad d_x=x^2/2,\qquad e_x=d_x/2-P(x)/2,\qquad
 f_x=(x-\tfrac12)d_x+P(x)/2 .
\]
For the sixth row set the tap on the fifth stage to \(a\) and solve on the prefix for the same four evaluations at \(y\), minus \(a(1,x,x^2,d_x)\). These choices uniquely give the actual clock and (3).

Now \(\mathbf g=(0,-1/8,1/8,0,0,0)\), supported only at two zero output weights. All quadrature conditions hold; also \(\mathbf b^{\mathsf T}\! C^j\mathbf d=\ell_0(X^{j+2}/2)\) for \(0\le j\le2\), and \(\mathbf b^{\mathsf T}\! \mathbf d^{\odot2}=1/20\). From (3) one obtains \(\mathbf b^{\mathsf T}\! C\mathbf e=1/15\) and \(\mathbf b^{\mathsf T}\! C\mathbf f=1/30\). These are every nonunary shape through order five.

For trees whose root has one child, use the row
\begin{equation}
 L\coloneqq\mathbf b^{\mathsf T}\! A.
\end{equation}
Its first three pure moments \(L\mathbf1,L\mathbf c,L\mathbf c^{\odot2}=1/2,1/6,1/12\) follow from the already verified elementary weights for \(\mathbf c,\mathbf d,\mathbf e\). Also (2) gives \(LP(\mathbf c)=1/120\), giving \(L\mathbf c^{\odot3}=1/20\). One has \(L\mathbf g=\mathbf b^{\mathsf T}(\mathbf f-\mathbf e/2)=0\) by (3), and \(L C\mathbf g=L\mathbf g/2=0\) by physical support. Consequently \(L\mathbf d=1/24\), \(LC\mathbf d=1/40\), and (3) gives \(L\mathbf e=1/60,\ L\mathbf f=1/120\). These are the entire first Beta evaluation through child order four. Thus all unary as well as nonunary conditions hold. The necessity argument fixed the weights, \(a\), and the four evaluations of each new row, so the stated clock pairs parametrize all completions.

The first new row's tap into stage 4 is \(A_{54}=2e_x-d_x=-P(x)\), by the classical prefix coordinates of \(\mathbf c,\mathbf c^{\odot2}\). The unique six-stage tall path has weight \(b_6a(-P(x))/4=-1/480\). Its defect from \(1/720\) is \(-1/288\), a unit in every admissible ring. All completions therefore have exact ordinary order five.

## One rational example and the field exception

At \((x,y)=(1/4,7/10)\), take
\[
\begin{aligned}
 A_{5,[1,4]}&=(9/64,0,5/32,-3/64),\\
 A_{6,[1,5]}&=(63/625,567/2500,-77/625,231/2500,252/625),\\
 \mathbf b^{\mathsf T}&=(1/14,0,0,5/54,32/81,250/567).
\end{aligned}
\]
The [exact replay](verify-classical-four-to-five.py) enumerates all 17 rooted trees through order five independently and verifies the tall-six failure. The classical fourth-order output can still be used by padding its weights with zeros. The six-stage count is the known absolute minimum over the reals; this is a fixed-prefix attainment, not an improvement to that minimum or a claim about priority. The literal specializes to any nonzero ring with \(7!\) invertible.

Over \(\mathbb F_7\), (1) says \((x-4)(y-4)=1\), where the only candidate \(x\) values are \(2,3,5,6\). Their required \(y\)'s are respectively \(0,3,5,1\), each forbidden. Thus there is no such six-stage lift over \(\mathbb F_7\), nor over \(\mathbb Z[1/30]\) by specialization. This does not rule out a six-stage order-five method over either domain with a different prefix. Over any coefficient field with \(5!\ne0\) and more than seven elements, for existence one need only avoid \(0,1/2,1,2/5,3/5\) and the at most two roots giving \(x=y\). Formula (1) then supplies \(y\) and all the required unit differences.

The [suffix obstruction](SUFFIX-OBSTRUCTIONS.md) shows that preserving any of
these six strict rows at order six requires at least three new stages.
