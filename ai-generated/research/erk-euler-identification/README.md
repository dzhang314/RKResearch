# Sharp finite rooted-tree identification against forward Euler

Two tableaux can agree on the entire scalar linear stability polynomial while having different nonlinear elementary-weight series. For ERK compared with forward Euler, the worst possible order of the first differing tree can be determined exactly.

For an \(s\)-stage explicit tableau different from Euler in at least one elementary weight, consider the least order of a rooted tree on which they differ. Write \(n=s-1\), and define
\[
F(0)\coloneqq0,\qquad
F(n)\coloneqq\max_{1\le m\le n}m\big(F(n-m)+1\big).
\tag{1}
\]

**Theorem.** The least differing order is at most \(1+F(s-1)\) over any field. For each \(s\ge2\), this bound is attained over **every field with at least four elements**, including fields of characteristic two or three. For \(s\ge4\), the extremizing tableaux can have precisely Euler's stability polynomial \(R(z)=1+z\).

For stage counts 2–11 the sharp orders are 2, 3, 5, 7, 11, 16, 23, 34, 49, 70. The recurrence admits a closed form. With \(n=s-1\), and \(n=1,2,4\) giving 2, 3, 7 respectively, the exact bound is
\[
1+F(n)=
\begin{cases}
(11\cdot3^{(n-3)/3}-1)/2,&n\equiv0\pmod3,\ n\ge3,\\
(47\cdot3^{(n-7)/3}-1)/2,&n\equiv1\pmod3,\ n\ge7,\\
(23\cdot3^{(n-5)/3}-1)/2,&n\equiv2\pmod3,\ n\ge5.
\end{cases}
\]
In particular, the worst first differing tree has order \(\Theta(3^{s/3})\).

## 1. Upper bound by the marked tree-vector basis

Use grade \(|t|-1\). Start with the leaf vector \(\mathbf1\), and mark it. Grow an independent basis of actual Butcher weight vectors using two operations:

- Adjoin the extension of a basis tree when its weight vector lies outside the current span; mark the new tree.
- Adjoin the rooted sum of a basis tree with a marked tree when its weight vector lies outside the span.

When neither operation is possible, the span equals the entire span of Butcher weight vectors. Indeed every basis tree is a rooted sum of marked trees by construction (a new extension is itself marked). Stability under multiplication by all marked vectors therefore implies closure under every basis vector, hence under every element of the span. Together with closure under extension and inclusion of the leaf, this gives all tree vectors.

There are at most \(n=s-1\) basis additions. If \(h,g\) bound the grades of all basis trees and all marked trees, respectively, an extension updates these bounds to \((h+1,h+1)\), and a rooted sum to \((h+g,g)\). The first useful operation must be extension, since the leaf is the unit. Divide a sequence of additions into blocks, each beginning with an extension followed by rooted sums. For block sizes \(m_1,\ldots,m_a\), its successive maximum grades start from zero and obey
\[
h_0\coloneqq0,\qquad h_j\coloneqq m_j(h_{j-1}+1).
\tag{2}
\]
Their sum of block sizes is at most \(n\); padding the sequence of operations cannot decrease its upper bound. Maximizing (2) over compositions of \(n\) is exactly (1).

For ERK the first stage coordinate gives the elementary weights of Euler itself, one on the leaf and zero on every other tree. The elementary-weight difference is consequently the single linear functional \((\mathbf b^{\mathsf T}-\mathbf e_1^{\mathsf T})\) on the stage-vector algebra. If it vanishes on our basis, the two series agree on every tree. Otherwise a basis tree of grade at most \(F(n)\) distinguishes them. This is the marked-generator basis argument from [general finite identification](../rk-tree-stump-minimal-realization/README.md), with no additional stump cost since the comparator already occurs as a coordinate.

## 2. Exact extremizers using one shared zero stage

For a composition \(m_1+\cdots+m_a=n\), introduce one zero stage and \(m_j\) new stages in block \(j\). Choose \(m_j+1\) distinct field elements, including zero. Label the new stages by the nonzero elements \(x\). On the block and shared zero stage take the linear functional \(L_j\) which, on samples of a polynomial of degree at most \(m_j\), returns its coefficient of degree \(m_j\). Explicitly, its coefficient at node \(x\) is \(\prod_{y\ne x}(x-y)^{-1}\), with zero's coefficient assigned to the shared stage. Thus \(L_j\) annihilates monomials of smaller degree and returns one for the monomial of degree \(m_j\).

Set each row of block 1 to \(x\) times the shared zero-stage coordinate functional. In every later block set the row at node \(x\) to \(xL_{j-1}\). Take the output as Euler's shared-stage coordinate functional plus \(L_a\). Every coefficient refers only to earlier stages, so the tableau is explicit. Each contrast annihilates the leaf, ensuring the output is consistent.

To identify the first tree detected by \(L_j\), note that a tree with \(k\ge1\) branches has block-\(j\) values equal to \(x^k\) times the product of the preceding contrasts on its branches (for block 1, replace the preceding contrast by the shared zero-stage coordinate). The value at the shared stage agrees with the sample at zero. A nonzero contrast requires at least \(m_j\) branches and every factor must be detected in the preceding block. The smallest tree with nonzero contrast has exactly \(m_j\) copies of a preceding smallest tree as its branches; block 1 starts from the leaf. Its grade satisfies (2), and its contrast is nonzero because the coefficient functional on \(x^{m_j}\) equals one.

Therefore every composition whose parts are less than the field size yields a tableau with first differing grade precisely \(h_a\). This uses interpolation, not factorial division, so it applies in small characteristic too.

## 3. Maximizing the recurrence

Two adjacent blocks of sizes \(u,v\) act on an incoming grade \(h\) by \(uv(h+1)+v\). Swapping them shows that a maximizing composition can be taken with nondecreasing parts. Replacing any part \(m\ge4\) by \(2,m-2\) strictly increases the resulting grade: the new value is \(2(m-2)(h+1)+(m-2)\), compared with \(m(h+1)\). Thus a maximizer uses only parts 1, 2 and 3. This proves the claimed attainment over every field with at least four elements.

For the closed form, pairs of initial ones can be replaced by a two without loss; reorder if necessary. Further, three twos acting after an incoming grade \(h\ge2\) can be replaced by two threes: the grade changes from \(8h+14\) to \(9h+12\). With four or more twos we may perform this replacement after the first two, which produces \(h\ge2\). Hence there is a maximizing composition with \(a\in\{0,1\}\) ones, \(b\in\{0,1,2,3\}\) twos, then \(c\ge0\) threes. The total grade is
\[
h=3^c\left(2^b(a+2)-\tfrac12\right)-\tfrac32,
\qquad a+2b+3c=n.
\]
For residue 0 the best initial block is one 1 and one 2; for residue 1 it is one 1 and three 2s; for residue 2 it is one 1 and two 2s (when these initial blocks fit). Comparing the finitely many options gives the displayed formula, including the small exceptions.

## 4. Identical stability polynomial and prescribed-diagonal variant

Every nonleaf chain has just one branch at its root. If any block size is at least two, its contrast annihilates all chains, and every later block does likewise. For \(n\ge3\), a maximizing composition has some part at least two, since the composition \((1,n-1)\) beats the all-ones composition. Thus the two methods agree on every chain and have the same entire stability polynomial \(1+z\). In particular their absolute stability regions, and all scalar measures of those regions, are identical despite the exponentially large first nonlinear distinction.

The same sharp identification bound transfers to comparison of a strict SDIRK tableau with a one-stage method of the **same** nonzero diagonal: shift both matrices by the negative common diagonal, use the ERK result, and shift back. [Finite-prefix diagonal-shift equivalence](../../lean/RKCert/ReviewedNative/FilteredShift.lean) is Lean-certified, including the grade filtration.

The extremizing construction uses signed coefficients over the reals. If both the stage matrix and output are nonnegative and an ERK tableau has Euler's stability polynomial, then \(\mathbf b^{\mathsf T}A\mathbf1=0\) forces every row corresponding to a positive output weight to vanish. The elementary-weight series is then entirely Euler's.

## Verification and scope

The proof above is written, not Lean-certified, apart from the separately certified shift lemma. Reproduction tests grade-prioritized stage-vector elimination for compositions, including characteristic two in the field of four elements. The broader phenomenon of exponentially large distinguishing trees for tree automata is known (see [Marušić and Worrell, 2015](https://jmlr.org/papers/volume16/marusic15a/marusic15a.pdf)); no claim of novelty is made without a literature review. The sharp scoped formula concerns comparison with Euler, not classical order-stage bounds.
