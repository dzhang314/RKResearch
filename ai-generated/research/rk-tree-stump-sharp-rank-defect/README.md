# Sharp rank-defect growth, polynomial first-distinction algorithm, and hidden high-order perturbations

This note extends the canonical tree/stump realization and degree-defect theorem at [414cfe65](https://github.com/dzhang314/RKResearch/tree/414cfe65/ai-generated/research/rk-tree-stump-minimal-realization). The general proofs are written mathematical arguments; the supplied replay checks exact rational and finite-field cases. No Lean-native verification or literature-novelty claim is made for these extensions. All statements concern elementary-weight/B-series equality rather than arbitrary global implicit stage-equation branches.

## 1. Main theorem and scope

Let \(\alpha=3^{1/3}\). For a tableau over a field, its linear Hankel rank is the rank of \((b^TA^{i+j}\mathbf1)_{i,j\ge0}\). For ERK this is the degree of its stability polynomial. For integers \(r\ge2\), \(s\ge r\), and \(d=s-r\), let \(D_{\mathcal C}(s,r)\) be the least universal sufficient tree order for distinguishing the full elementary-weight series of two tableaux in class \(\mathcal C\), each with at most \(s\) stages and common stability function of linear Hankel rank \(r\). Over any field, the following upper bound works even without assuming a common stability function (it suffices that both linear ranks are at least \(r\)). Over every characteristic-zero field the lower bounds are attained by rational examples. For ERK, DIRK, and strict SDIRK with common stability function, uniformly in all \(r,d\),
\[
\boxed{\frac23\,3^{d/3}r\ \le\ D_{\mathcal C}(s,r)\ \le\ 16\,3^{d/3}(r+1).}
\tag{1}
\]
Thus \(D_{\mathcal C}(s,r)=\Theta(3^{d/3}r)\) with absolute constants. This improves the previous upper \(O((d+1)3^{d/3}r)\) and removes the previous large-\(r\)-relative-to-\(d\) restriction on the matching lower. The new lower examples have positive normalized \(b\), but their \(A\) may have negative entries. The earlier fully nonnegative construction remains valid with its stated parameter constraint; do not transfer the new unrestricted lower into that positivity class.

For explicit methods with common polynomial, the exact \(d=0\) and \(d=1\) cutoffs remain \(2r-1\) and \(4r-3\). The same exact two cutoffs hold for strict SDIRK with common stability function by the common-diagonal shift theorem. General DIRK with common stability function need not have those exact small-defect values. Equation (1) is worst-case growth, not an exact cutoff for every \(d\ge2\).

The key new idea for the upper bound is that an expensive tree generator introduced late in the reachable algebra can split only a few of the existing coordinate blocks. Therefore its multiplication operator can add only a few independent stump rows after the cheaper algebra has been exhausted.

## 2. Finite integer bound without a polynomial defect factor

Use the prior canonical reduced realization over a field: the span of all Butcher weight vectors is a unital coordinatewise algebra invariant under \(A\), and the maximal \(A\)-invariant ideal annihilated by \(b^T\) can be quotiented out. Every such algebra is a partition algebra (all vectors constant on blocks), by elementary interpolation on each pair of distinct blocks. The reduced algebra is \(K^n\) for some \(n\le s\), all stump rows span its dual, and it has the same elementary-weight series and linear rank as the original. Work in each reduced tableau separately.

Write the grade of a rooted tree as \(|t|-1\). Extension raises grade by one; rooted sum adds grades. A stump row is \(b^T\) precomposed with a succession of extensions and coordinatewise multipliers by tree vectors; its cost is the total added grade. Its value on a tree of grade \(g\) is an elementary weight of order \(g+\text{cost}+1\).

For the finite bound define \(H_t,G_t\) as the coordinatewise maxima of the two-state recurrence
\[
(h,g)=(r-1,r-1),\qquad
P:(h,g)\mapsto(h+g,g),\qquad
E:(h,g)\mapsto(h+1,h+1)
\tag{2}
\]
over all words of length \(t\) in \(P,E\). These are computable integer sequences; monotone dominated pairs can be pruned. In particular \(G_d\ge s-1\ge1\) by taking only \(E\)'s. Then a sufficient cutoff is
\[
\boxed{
D^{\rm up}(s,r)=r+H_d+G_d+
 \min\left\{dG_d,\ d(s-1)+\sum_{t=1}^d(d-t+1)G_t\right\}.
}
\tag{3}
\]
The first branch is the earlier bound, the second is new. Empty sums have value zero.

### 2.1. Reachable algebra: complete products before adding an extension

Let \(k\) be the dimension of the forward linear Krylov span, so \(k\ge r\). Start with the independent actual chain weight vectors \(\mathbf1,A\mathbf1,\ldots,A^{k-1}\mathbf1\), and mark these as algebra generators. The span is \(A\)-invariant. At each further dimension increase, first search for a product of a current basis tree vector with a marked generator outside the current span. If found, add that actual rooted-sum tree vector, without marking it. Only if every such product is in the span, search for an \(A\)-image of a current basis tree outside it. If found, adjoin that actual extended tree vector and mark it. Otherwise stop.

Every current basis vector lies in the algebra generated by the current marked vectors. When all the product candidates lie in the span, that span is invariant under multiplication by the marked generators and contains the unit, so it equals their entire algebra. If it is then also invariant under \(A\), it is the full reachable algebra. This proves termination at \(K^n\) after at most \(n-k\) dimension increases.

Tracking maximum basis and marked-generator grades by (2) bounds the actual grades: a product increases the former cap by at most the latter, and an extension raises it by one and is newly marked. Simulate the initial \(k-r\) extra chain dimensions by that many \(E\)'s from the starting state. Before actual addition \(j\), where \(j=1,\ldots,n-k\), the simulated step number is \(k-r+j-1\). If addition \(j\) is an extension, its new generator grade is at most \(G_{k-r+j}\). Simulate unused steps by more updates, which never decrease caps. The final basis grade cap is \(H_d\), and all the marked grades are at most \(G_d\).

Crucially, immediately before each newly marked extension \(v_j\) at dimension-increase index \(j\), the current span \(V_j\) is the partition algebra generated by all earlier marked vectors. Its dimension is \(k+j-1\). Choose a vector \(u_j\in V_j\) agreeing with \(v_j\) at one representative physical coordinate per partition block. Such a vector exists because the algebra contains all its block indicators. The diagonal multiplication matrix by \(v_j-u_j\) has rank at most
\[
n-(k+j-1)=n-k-j+1.
\tag{4}
\]
No positivity, generic linear form, or infinite-field assumption is involved.

### 2.2. Reverse stump rows: charge expensive generators only when needed

Let \(l\) be the dimension of the backward linear Krylov row span \(b^TA^i\). Then \(l\ge r\) by the linear Hankel rank. Start with its first \(l\) independent actual chain stump rows, with costs \(0,\ldots,l-1\). At each further independent row addition, use the following priority among operators precomposed on the right:
1. \(A\) and multiplication by the initial marked chain vectors;
2. multiplication by the later marked extension generators, in their creation order.

Choose the earliest operator in this list for which some current basis row has image outside the row span \(W\), and adjoin that actual stump row. Stop when none exists. The only needed operations are \(A\) and the marked multipliers: they generate the entire stump space since all tree multipliers lie in their generated algebra. As the tableau is reduced, the final row span is the full dual. There are at most \(n-l\) independent additions.

Whenever the later generator \(v_j\) is chosen, the current \(W\) is invariant under all earlier marked multipliers (the priority rule checks every basis row). Thus \(W\) is invariant under multiplication by every element of the earlier algebra \(V_j\), in particular the vector \(u_j\) from (4). If the new row is \(wM_{v_j}\notin W\), then the row \(wM_{v_j-u_j}\notin W\), because \(wM_{u_j}\in W\). The newly enlarged row span contains this difference. Therefore independent uses of this same generator inject independent rows in the fixed row range of \(M_{v_j-u_j}\); earlier such rows remain in all future spans. By (4), the generator can be chosen at most \(n-k-j+1\) times. This remains true even if cheaper operations resume after each expensive addition.

The maximum stump cost rises by at most the cost of the selected operator at each addition. Cheap operator cost is at most \(k-1\) (including extension cost 1, as \(k\ge r\ge2\)), and later generator \(j\) has cost at most \(G_{k-r+j}\). Overcounting all additions by the cheap budget and all expensive uses by their rank charge gives
\[
N\le l-1+(n-l)(k-1)
   +\sum_{j\ {\rm marked\ extension}}(n-k-j+1)G_{k-r+j}.
\tag{5}
\]
Since \(n\le s\), \(l\ge r\), \(k\le s\), the first two terms are at most \(r-1+d(s-1)\). Set \(t=k-r+j\) in the sum and extend to every \(1\le t\le d\), using nonnegative costs and \(n-k-j+1\le d-t+1\). Thus
\[
N\le r-1+d(s-1)+\sum_{t=1}^d(d-t+1)G_t.
\tag{6}
\]
The old uniform-cost estimate also remains \(N\le r-1+dG_d\).

### 2.3. Finite pairings determine the reduced algebra

For the two tableaux, take the formal span of all rooted trees of grade \(\le H_d\) and map it to their reduced stage algebras. Both maps are surjective because of the reachable basis cap. Their kernels are identical when all elementary weights through order \(H_d+1+N\) match: all stump pairings up to cost \(N\) agree on the formal span, and the respective rows span the full duals. Consequently there is an induced linear isomorphism sending each of these tree labels to its counterpart. It sends the unit to the unit and preserves the output functional.

To intertwine \(A\), express each extended basis tree in the basis of the first reduced algebra, and test that relation against all stumps of cost \(\le N\) in the second reduced algebra. The tree grades are at most \(H_d+1\). Similarly for multiplication by any tree of grade \(\le G_d\), test the rooted-sum expansion; its grade is at most \(H_d+G_d\). Every such pairing requires tree order at most \(H_d+G_d+N+1\). Since \(G_d\ge1\), this suffices for both operations. The marked generators of each algebra are included. By preserving their multiplication and the unit, the isomorphism preserves every coordinatewise product, and by intertwining \(A\) it preserves every tree vector recursively. The output functionals then agree on every tree. Substituting the minimum of (6) and its old bound proves (3). This proof applies unchanged to implicit matrices, since it used only the linear rank lower bound, not nilpotence.

### 2.4. Absolute exponential constant

The recurrence (2) gives
\[
G_t+2\le\alpha^t(r+1),\qquad H_t+2\le\alpha^{t+1}(r+1).
\tag{7}
\]
For completeness, group \(m-1\) consecutive \(P\)'s followed by an \(E\), starting with \(h=g\). For \(m\ge2\) the new \(g\) is \(mg+1\), and \(mg+3\le m(g+2)\le\alpha^m(g+2)\), since every positive integer \(m\) satisfies \(m\le3^{m/3}\). For \(m=1\), \(g+3\le(4/3)(g+2)<\alpha(g+2)\), since \(g\ge1\). Trailing \(m-1\) products give \(h+2\le\alpha^m(g+2)\). This proves (7).

The new sum in (3) is bounded by
\[
(r+1)\alpha^d\sum_{j=0}^{d-1}(j+1)\alpha^{-j}
 \le\frac{(r+1)\alpha^d}{(1-\alpha^{-1})^2}.
\tag{8}
\]
The cheap term satisfies \(r+d(s-1)\le2(r+1)\alpha^d\): for \(d\le2\) divide by \(r+1\) and use the bound \(d+1\); for \(d\ge3\) the ratio is at most \((d^2+d+2)/3\) by \(r\ge2\), and is bounded by \(2\alpha^d\) by checking \(d=3,4,5\) and noting the consecutive polynomial ratios are \(\le7/5<\alpha\) for \(d\ge5\). Since \(\alpha<3/2\), \(\alpha^{-1}<7/10\), equations (7)–(8) and (3) yield \(D^{\rm up}<16(r+1)\alpha^d\). This proves the upper in (1).

## 3. Matching lower in every degree-defect regime via a shared origin

This new family uses signed off-diagonal coefficients and positive normalized output weights. It is much simpler than the earlier nonnegative amplifier in that the scalar stability degree stays fixed while arbitrarily many nonlinear layers are appended.

Let \(L=r-1\ge1\). Begin with \(L\) prefix stages indexed \(0,\ldots,L-1\), row zero at the origin, and coefficient 1 at the immediately preceding stage in each other prefix row. Every rooted-tree vector on prefix stage \(i\) is 1 if its height (maximum edges from root to leaf) is at most \(i\), and 0 otherwise, by induction. The origin is the evaluation at zero for every layer defined next.

Choose \(a\ge0\) amplifier blocks of widths \(m_1,\ldots,m_a\), \(m_\ell\ge2\). A block of width \(m_\ell\) has only the physical nodes \(x=1,\ldots,m_\ell\). Its virtual node \(x=0\) is the existing origin stage, not a further physical stage. Add also a final block of \(k\ge2\) positive nodes, specified below. Every layer has rows of the form \(xQ\), where \(Q\) is a linear functional on previously existing stages:
- In the first layer, \(Q_0=e_{L-1}^T-e_{L-2}^T\) if \(L\ge2\), and \(Q_0=e_0^T\) if \(L=1\).
- In each subsequent layer, use the \(m_\ell\)-th alternating finite difference on the preceding amplifier block including its virtual origin:
\[
Q_\ell(v)=\sum_{j=0}^{m_\ell}(-1)^{m_\ell-j}\binom{m_\ell}{j}v(x_j),
\qquad x_j=j.
\tag{9}
\]
These are strictly lower-triangular rows because every used stage precedes the new block. At \(x=0\) the row is identically zero, so the virtual origin reproduces every rooted-tree weight, not just the low-order ones.

Put \(g_1=L\), and
\[
g_{\ell+1}=m_\ell g_\ell+1.
\tag{10}
\]
Every tree weight on layer \(\ell\) is a polynomial in \(x\) of degree at most \(\lfloor (|t|-1)/g_\ell\rfloor\). Indeed, the first nonzero possible extension slope on layer 1 has grade \(L\) by the prefix height formula. At each layer the root factors are \(xQ_{\ell-1}(\boldsymbol\Phi_{\rm child})\); a nonzero factor needs a child of order at least \(g_\ell\). Summing child orders gives the displayed degree bound. Therefore the preceding difference (9) annihilates every input tree of grade \(<m_\ell g_\ell\), proving the next extension threshold (10).

The bound is attained by actual trees. Start with the chain \(\tau_1\) of grade \(L\), whose slope in layer 1 is 1. Write \(\tau_{\ell+1}\) for the extension of the rooted sum of \(m_\ell\) copies of \(\tau_\ell\). It has grade \(g_{\ell+1}\), and evaluates on layer \(\ell+1\) as \(x\) times \(m_\ell!\) times the previous slope to the power \(m_\ell\), a nonzero value over \(\mathbb Q\). Thus every layer has an actual tree of its first visible grade, with distinct values on its positive nodes.

**Fixed linear degree.** Every chain weight on any layer is affine in \(x\), since each nonleaf chain has only one root child and a row \(xQ\) is linear in \(x\). Consequently any subsequent layer's contrast (9), of order at least 2, kills all chain weights from the preceding layer (including its virtual origin). All positive-grade chain columns vanish on every layer after the first. On the first layer, the only nonzero positive-grade chain column is grade \(L\), and it is \(x\), by the prefix formula. On the prefix, no grade \(\ge L\) survives. With positive \(b\), the scalar coefficient of \(z^{L+1}\) is positive and higher ones vanish. The stability polynomial has degree \(r=L+1\) independent of the number of nonlinear amplifier blocks. This is why the lower bound now holds even at fixed \(r=2\) and arbitrarily growing defect.

### 3.1. Two final distributions with a common origin mass

Choose \(2k\) distinct rational nodes \(x_i=(i+1)/(2k+1)\), \(i=0,\ldots,2k-1\), and signed coefficients
\[
\omega_i=(-1)^{2k-1-i}\binom{2k-1}{i}/x_i.
\tag{11}
\]
Split their positive and negative parts; each contains \(k\) nodes. Their moments agree through degrees \(1,\ldots,2k-1\), since these differences are alternating binomial sums of polynomials of degree \(<2k-1\). Degree \(2k\) differs by \((2k-1)!/(2k+1)^{2k-1}\ne0\). Scale both parts by a common small positive rational so each tail mass is less than a fixed \(W>0\) (choose \(W=1/2\) if any other nonorigin earlier stage exists, \(W=1\) otherwise). Put the remaining mass \(W-\text{tail mass}\) on the physical origin stage in each method. Distribute \(1-W\) over all other earlier physical stages with equal fixed positive weights. Both tableaux have positive normalized output weights and common remaining data. The inclusion of the adjustable origin mass matches moment zero exactly as well.

Write \(g=g_{a+1}\). By the degree bound in layer \(a+1\), every elementary weight of order \(\le 2kg\) agrees in the two methods. The rooted sum of \(2k\) copies of \(\tau_{a+1}\) has order \(2kg+1\); its final-node polynomial is the nonzero slope to power \(2k\) times \(x^{2k}\), and the output difference is nonzero by (11). This is exactly the first difference. All chain weights on the final layer are affine, so the common scalar stability polynomial assertion holds also when there are no amplifier blocks.

Both tableaux are already minimal. Prefix stages are distinguished by their chains. The increasing first visible grades \(g_\ell\) distinguish one layer from all later layers (and from the origin); \(\tau_\ell\) distinguishes different nodes within that layer. If \(L>1\), nonorigin prefix stages have \(c=1\), while all appended stages have \(c=0\), separating prefix from all layers. If \(L=1\) there is only the origin in the prefix. Therefore all physical coordinates are distinguished by tree vectors and the reachable algebra is the entire stage space. As every output weight is nonzero, the maximal observable-null coordinate ideal is zero. The Hankel minimal rank is the physical stage count.

### 3.2. Uniform lower

The count is
\[
s=L+\sum_{\ell=1}^a m_\ell+k,\qquad
r=L+1,\qquad d=\sum_{\ell=1}^a m_\ell+k-1.
\tag{12}
\]
For any \(d\ge1\), take \(a=\lfloor(d-1)/3\rfloor\), every \(m_\ell=3\), \(k=d-3a+1\in\{2,3,4\}\), and \(L=r-1\). Then \(g=3^aL+(3^a-1)/2\). The first difference obeys
\[
2kg+1\ge4\cdot3^a(r-1)\ge\tfrac23\,3^{d/3}r,
\tag{13}
\]
using \(3^{d/3}\le3^{a+1}\) and \(r-1\ge r/2\). For \(d=0\), the known full-chain rational sharp family gives \(2r-1\), more than enough. This proves (1) for ERK. It also proves the general DIRK lower, because ERK is permitted in DIRK. For strict SDIRK, add the same nonzero diagonal \(\gamma I\) to both matrices: every tree weight after shifting is a sum over contracted edges, with original tree coefficient 1 and smaller trees for nonempty contractions. This preserves all first distinction orders and the reduced algebra. The shifted scalar functions are \(P(z/(1-\gamma z))\) with linear rank \(r\). Thus the same lower holds for strict SDIRK with common stability function.

## 4. Exact first difference without enumerating rooted trees

Although the worst-case degree can be exponential, an exact algorithm returns the first distinguishing grade in polynomially many field operations. It does not require the stability-rank hypothesis.

Given the two tableaux, use the direct-sum stage algebra \(K^N\), \(N=s_1+s_2\), block-diagonal stage matrix, and output row \((b^T,-b'^T)\). The leaf vector is \(\mathbf1\). Maintain an exact independent basis of actual tree vectors labeled by their grade and a queue of candidate trees, sorted by increasing grade (ties arbitrary). Start with the leaf. When a candidate is dependent on the currently accepted basis, discard it. Otherwise accept it, test the signed output on it, and enqueue:
- its extension (grade increased by one);
- its rooted sum with every accepted positive-grade basis tree, once per unordered pair (including itself).

Multiplication by the leaf is redundant. Stop immediately at the first accepted vector with nonzero signed output. If no such vector exists when the queue is exhausted, the series are equal.

Proof of earliest order: grades of new candidates are never smaller than the accepted candidate's grade. After processing every candidate of grade \(\le g\), the accepted vectors of grade \(\le g\) span every tree vector of grade \(\le g\). Induct on grade. The leaf is present. An extension of a smaller-grade tree expands linearly into extensions of the respective accepted basis vectors; each such candidate was processed by its grade. A root with at least two children is a rooted sum of two positive-grade smaller trees, so bilinearity expands its vector into products of the corresponding accepted vectors, whose grades sum to at most \(g\). All such candidates were also processed by their grade, and any rejected vector was in the then-current accepted span of no larger grade. This proves the filtered-span assertion. In particular, until the first nonzero signed output, all smaller grades have zero output; and if the algorithm stops with all outputs zero, the full unfiltered span is annihilated. The witness returned is an actual tree, not merely a formal linear combination.

At most \(N\) vectors can be accepted. There are at most \(N\) extension candidates and \(N(N+1)/2\) product candidates, with incremental elimination costing \(O(N^2)\) field operations per candidate (including a dense \(A\)-image). Thus the algorithm takes \(O(N^4)\) field operations, apart from integer grade sorting and field-element bit complexity. It stores the witness as a straight-line expression of extensions and rooted sums of previously accepted trees, at most \(N\) nodes; the fully expanded rooted tree may have exponentially many vertices. Exact arithmetic itself may still be costly because of coefficient bit growth. This is not a universal numerical tolerance test on floating-point tableaux.

## 5. Accuracy consequence: any high-order ERK has hidden arbitrarily large perturbations

The lower examples above need not satisfy high ordinary order conditions. The same shared-origin idea gives a direct perturbation of any prescribed ERK method, preserving its actual low-order conditions and its complete scalar stability polynomial.

Let the base tableau be any ERK over characteristic zero. Its first row is zero, so reuse its first stage as the shared origin. Append \(a\ge0\) amplifier blocks of three physical nodes \(x=1,2,3\), and then a final block of two nodes \(x=1,2\), each with row exactly as in §3 using \(L=1\) and no dependence on the other base stages. The original rows and weights remain unchanged except the origin output weight. Give all intermediate amplifier stages zero output weight. At the final block and origin add the signed second-difference output correction
\[
\lambda(\delta_0-2\delta_1+\delta_2),\qquad \lambda\ne0.
\tag{14}
\]
Here \(\delta_j\) means the output coordinate of the designated final-block node, with \(j=0\) the original origin. This correction has zero total mass.

Every final-node chain weight is affine in \(x\), so (14) kills every chain and the entire stability polynomial is unchanged. By (10), with \(L=1\) and \(a\) triple amplifiers, the final visible grade is \(g=(3^{a+1}-1)/2\). Formula (14) kills every final-node tree polynomial of degree less than 2. The first nonzero contrast is the rooted sum of two copies of \(\tau_{a+1}\), of order \(2g+1=3^{a+1}\). Therefore the modified method adds exactly \(3a+2\) physical stages and first differs from the prescribed base at exactly order \(3^{a+1}\). The first difference is linear and nonzero in \(\lambda\).

For any requested comparison cutoff \(q\), \(O(\log q)\) extra stages suffice to preserve every elementary weight through \(q\) while leaving one later discrepancy unbounded. In particular, if the base has exact order \(p\) and \(3^{a+1}>p+1\), the modified method has the same exact order, all its principal local-error coefficients, all lower-order data and its full stability region. Any metric determined only by these data assigns the same value, regardless of \(\lambda\).

These extra stages do not need to be redundant. If the base is minimal, in each appended block we may use nodes \(j\rho_\ell\) for a common nonzero rational scale \(\rho_\ell\), still with the coefficients in (9) (and (14) in the tail). Finite differences on equally spaced scaled nodes have the same degree annihilation and a nonzero top moment. Choose each scale avoiding the finitely many collisions of its \(\tau_\ell\) values with all already existing stage values, since the new \(\tau_\ell\) values are nonzero multiples of \(j\rho_\ell\) and its slope is fixed by earlier blocks. All stage coordinates then remain distinguishable, so their reachable algebra is the full coordinate algebra. Every new amplifier stage has a nonzero outgoing path to the final correction (all alternating binomial coefficients are nonzero). All preexisting live stages remain live: only the origin output weight changed, and no other original stage can lead to the strictly first physical stage; the origin itself now leads to the correction. By canonical reduction, the extended tableau is minimal as well. No statement that it has small coefficients or nonnegative output weights is intended.

### 5.1. Exact benign IVP witness, not just formal coefficients

For the unscaled construction (14), use the triangular polynomial initial-value problem in \(a+2\) dimensions
\[
y_0'=1,\quad y_j'=y_{j-1}^3\ (1\le j\le a),\quad
y_{a+1}'=y_a^2,\qquad \mathbf y(0)=\mathbf0.
\tag{15}
\]
Every newly added stage in layer 1 has only the first coordinate of its stage argument nonzero, namely \(hx\). Because the cubic finite difference kills constants and lower powers and has value \(3!=6\) on \(x^3\), induction shows the stage in layer \(\ell+1\) has only coordinate \(\ell\) nonzero, with value \(x\sigma_\ell h^{g_{\ell+1}}\), where \(\sigma_0=1\), \(\sigma_\ell=6\sigma_{\ell-1}^3\), and (10) has \(m_\ell=3\). The RHS at this stage is the constant first component plus its designated next component; all others vanish. (The origin RHS is just the constant first component.) These assertions follow directly by finite difference over the preceding block, since at the preceding stages exactly the designated stage coordinate was nonzero. The final second difference of the squared component is exact and equals 2 times its coefficient. Thus the two methods' exact-arithmetic one-step outputs differ only in the last component, by
\[
2\lambda\,\sigma_a^2\,h^{3^{a+1}}.
\tag{16}
\]
This holds for every nonzero step \(h\), and the exact triangular polynomial flow is defined everywhere. For fixed \(a,h\), varying \(\lambda\) gives arbitrarily large error while all the above low-order scorecard data stay equal.

Interpretation: a finite stability-plus-low-order-residual scorecard is not a universal bound on finite-step accuracy across unrestricted tableaux and stage counts. Formula (16) is an adversarial mathematical test system, not an estimate of errors on a representative population of applications. For small \(h\) and fixed coefficients, principal local-error data remain the correct leading asymptotic information. The perturbation precisely illustrates the distinction between these meaningful asymptotic descriptors and possible high-grade effects.
