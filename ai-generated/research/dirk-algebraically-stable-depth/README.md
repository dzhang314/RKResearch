# Minimum dependency depth for algebraically stable DIRK

For orders \(1,2,3,4\), the minimum depth is \(1,1,2,3\), respectively, even with no bound on the number of stages. The witnesses are rational. The lower proof works over ordered fields, with positive semidefiniteness interpreted in terms of the quadratic form. This is a bound on dependency depth, not a requirement of algebraic stability for every form of nonlinear contractivity.

Depth counts vertices on a longest path of strict lower-triangular nonzero entries. A diagonal solve does not create a new strict edge. The proof of the nontrivial bound below also applies when zero diagonal entries are allowed.

## Why two layers cannot reach order four

First discard zero-weight stages: with the following notation, \(b_j=0\) gives \(M_{jj}=0\) and hence \(M_{ij}=0\) for every \(i\) by positive semidefiniteness. For \(b_i>0\), this means \(a_{ij}=0\). Removing zero-weight stages therefore preserves the method and cannot increase its depth. Set
\begin{equation}
 B\coloneqq\operatorname{diag}(\mathbf b),\quad
 M\coloneqq BA+A^{\mathsf T}B-\mathbf b\mathbf b^{\mathsf T},\quad
 \mathbf c\coloneqq A\mathbf 1,\quad d_i\coloneqq a_{ii}.
\end{equation}
All retained weights are positive, and \(M_{ii}\ge0\) implies \(d_i\ge b_i/2>0\). The order-two and order-four conditions give
\[
 \mathbf 1^{\mathsf T}M\mathbf 1=2(1/2)-1=0,\qquad
 \mathbf c^{\mathsf T}M\mathbf c=2(1/8)-(1/2)^2=0.
\]
Thus \(M\mathbf 1=M\mathbf c=0\).

It remains to see what these two null vectors force in a two-layer tableau. In the first layer \(c_i=d_i\), since no strict edge enters a first-layer stage. In the second layer no strict edge leaves, so the \(i\)th entry of \(M\mathbf 1=0\) gives \(1-c_i=d_i\). An isolated stage satisfies both identities. Define
\begin{equation}
 S\coloneqq\operatorname{diag}(+1\text{ on the first layer},-1\text{ on the second layer}),\qquad
 D\coloneqq\operatorname{diag}(d_i),\qquad
 \mathbf h\coloneqq\mathbf c-\tfrac12\mathbf 1 .
\end{equation}
The signs cancel every off-diagonal entry of \(BA+A^{\mathsf T}B\) in the following sum:
\[
 SM+MS=4SBD-(S\mathbf b)\mathbf b^{\mathsf T}-\mathbf b(\mathbf b^{\mathsf T}\!S).
\]
Pairing with \(\mathbf 1\) and \(\mathbf h\), using \(\mathbf b^{\mathsf T}\!\mathbf h=0\) and \(S\mathbf h=(d_i-1/2)_i\), gives
\[
 \sum_i b_i(4d_i-1)(d_i-1/2)=0.
\]
On the other hand the order-three scalar moments give
\(\sum_i b_i(d_i-1/2)^2=\sum_i b_i(c_i-1/2)^2=1/12\).
Writing \(4d_i-1=4(d_i-1/2)+1\) gives
\(\sum_i b_i(d_i-1/2)=-1/3\). Consequently
\(\sum_i b_i d_i^2=1/12-1/3+1/4=0\), contradicting strict positivity.

At depth one, \(A\) is diagonal, so the order-three chain and bush have equal elementary weights, whereas the required weights are \(1/6\) and \(1/3\).

## Attainment and the order ceiling

The rational witnesses are implicit Euler, implicit midpoint, and the following two tableaux, listed as rows of \(A\) and then as output weights:

| Order | Rows of \(A\) | Weights |
|---|---|---|
| 3 | \((1,0),(-1/3,2/3)\) | \((1/4,3/4)\) |
| 4 | \((1,0,0),(-3/4,5/4,0),(2,-3,1)\) | \((1/6,2/3,1/6)\) |

Their algebraic stability matrices are the outer products of \((1,-1)\) and \((1,-2,1)\), multiplied by \(7/16\) and \(11/36\), respectively. Run `node replay.js` to check the exact rooted-tree conditions, strict failures at the next orders, depth, and positive semidefinite rank-one identities. The replay also includes a two-stage example of order two with zero stiff limit. The proof is mathematical, not Lean-formalized.

The ceiling of order four for algebraically stable DIRK is known; see [Hairer](https://doi.org/10.1007/BF01933200). For a short proof with the zero-weight convention above, the three order-five conditions in the square give
\[
 \sum_i b_i((A\mathbf c)_i-c_i^2/2)^2=1/20-1/10+1/20=0.
\]
Each summand must vanish. In the first retained row, however, \((A\mathbf c)_1=d_1^2\) and \(c_1=d_1>0\).
