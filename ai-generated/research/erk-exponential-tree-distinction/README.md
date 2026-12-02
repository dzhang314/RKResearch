# Exponential tree order for distinguishing Runge–Kutta tableaux

Two explicit Runge–Kutta tableaux with $3m+1$ stages each can agree on every elementary weight through order $2^{m+1}-2$ and first differ at order $2^{m+1}-1$. They can have the same nonnegative stage matrix and strictly positive, normalized output weights. The same first distinguishing order is possible for strict SDIRK. Thus no polynomial in the number of stages is a universal tree-order cutoff for comparing entire B-series. This is about comparing two methods, not about their order of accuracy.

## Proof

Index stages starting at 0. Stage 0 has a zero row. The remaining stages are consecutive triples, numbered $1,\ldots,m$, with positions $j=0,1,2$ in each triple. In the first triple, row $j$ has just a coefficient $1+j$ in column 0. In triple $\ell\ge2$, row $j$ has coefficient $10\ell$ in column 0 and coefficients $5+j,5-2j,5+j$ in the preceding triple. These entries define a nonnegative strictly lower triangular matrix $A$.

Use *grade* for tree order minus one, and write $Q_\ell$ for the row with coefficients $1,-2,1$ on triple $\ell$ and zero elsewhere. Extension increases the grade by one and applies $A$ to the Butcher weight vector; rooted sum adds grades and multiplies the weight vectors entrywise. The two assertions we need are:

1. Below grade $2^\ell-1$, every Butcher weight vector is constant on triple $\ell$.
2. Below grade $2(2^\ell-1)$, every Butcher weight vector is affine in $j$ on triple $\ell$.

For the first triple, grade zero gives the all-ones vector and any extension is affine in $j$. In each later triple, any extension is affine in $j$, with slope given by $Q_{\ell-1}$ on its input vector. The second assertion for triple $\ell-1$ makes this slope zero when the input grade is below $2(2^{\ell-1}-1)$. The two assertions then follow by induction within each triple: a rooted sum below the constant threshold has two constant factors; below the affine threshold it has at most one nonconstant factor. The leaf is constant in every triple.

To see that the second difference can be nonzero *at* the threshold, take

$$
t_1\coloneqq[\bullet],\qquad t_{\ell+1}\coloneqq[t_\ell\mathbin{\#}t_\ell].\tag{1}
$$

Here $\#$ denotes rooted sum. The grade of $t_\ell$ is $2^\ell-1$. The second difference of the weight vector of $t_1\#t_1$ in the first triple is 2. If the second difference for $t_\ell\#t_\ell$ in triple $\ell$ is $D$, extension into the next triple gives slope $D$. Squaring an affine sequence of slope $D$ gives second difference $2D^2$. Thus the second difference for $t_\ell\#t_\ell$ on triple $\ell$ is $2^{2^\ell-1}$. Take

$$
\begin{aligned}
\mathbf b &\coloneqq (3m+1)^{-1}\mathbf1,\tag{2}\\
\mathbf b' &\coloneqq \mathbf b+\bigl(4(3m+1)\bigr)^{-1}Q_m^T.\tag{3}
\end{aligned}
$$

Both weight vectors are strictly positive and normalized. Their elementary weight difference is a nonzero multiple of $Q_m\boldsymbol{\Phi}_t(A)$, which is zero below the threshold and nonzero at $t_m\#t_m$.

For strict SDIRK, replace $A$ by $A+\gamma I$ with $\gamma\ne0$. Expanding with respect to the choice of $A$ or $\gamma I$ on each tree edge gives the original vector plus a linear combination of vectors from strictly smaller trees: choosing a diagonal factor contracts that edge. Hence the first distinguishing tree has the same order, and its elementary weight difference is unchanged.

Neither tableau can be represented by fewer stages for its own complete B-series. The abscissae distinguish different triples and stage 0. The vector for $t_\ell$ distinguishes the three coordinates within triple $\ell$. The span of all weight vectors contains $\mathbf 1$ and is closed under entrywise products, so it contains every coordinate indicator by interpolation. On formal linear combinations of trees, the bilinear form given by the elementary weight of the rooted sum therefore has rank $3m+1$: its coordinate expression is diagonal with nonzero output weights. Any equivalent realization with $r$ stages factors the same form through $r$ coordinates, hence has $r\ge 3m+1$.

## A short certificate despite the large tree

For known tableaux with $s_1,s_2$ stages, use the block-diagonal stage matrix and the difference of the two output functionals. Start with the all-ones vector. Whenever extension of a basis vector or the entrywise product of two basis vectors lies outside their span, adjoin it to the basis. This stops by dimension $s_1+s_2$. The final span is closed under both operations and contains every Butcher weight vector. A nonzero evaluation of the difference functional on a basis vector supplies a distinguishing tree; zero on the basis certifies equality. The tree is represented by at most $s_1+s_2$ shared-expression nodes counting the initial leaf, since every operation can refer to already constructed trees. This does not promise the smallest distinguishing tree, but avoids expanding an exponentially large one.

Exponential smallest counterexamples and the value of shared expressions are known for general multiplicity tree automata: [Marušić and Worrell, 2015, Example 3](https://www.jmlr.org/papers/volume16/marusic15a/marusic15a.pdf). The point here is the restriction to explicit or strict SDIRK tableaux with strictly positive output weights. No RK-specific priority is claimed.

## Reproduction

Run `python3 -B replay.py | diff -u expected.txt -`. Integer elimination computes the exact ranks of the filtered spans over the rationals in the listed examples. Processing in increasing grade suffices because applying a unary operation to a discarded vector or multiplying it by another vector expands in combinations of vectors already generated at no higher grade. The replay evaluates the displayed witness directly as well. The all-width proof is written, not yet formalized in Lean.
