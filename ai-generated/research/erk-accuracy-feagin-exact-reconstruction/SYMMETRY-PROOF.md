# A short rooted-tree sufficient condition for even-order m-symmetry

This is a direct sufficient condition in rooted-tree notation, specialized to the symmetric quadrature constructions below. The aim is to prove all order conditions through \(p=2r\) using identities on much smaller trees. In particular the order-twelve proof will only require weight-vector identities on trees of orders at most nine.

## Sufficient hypotheses

Let \(p=2r\), \(r\ge2\), and let \((A,\mathbf b)\) be any RK tableau. All divisions below are defined over a commutative unital ring in which \(p!\) is a unit. Write \(\mathbf c\coloneqq A\mathbf 1\), \(C\coloneqq\operatorname{diag}(\mathbf c)\), and, for every rooted tree \(t\), define

\[
\mathbf E_t\coloneqq A\boldsymbol{\Phi}_t(A)-\frac{\mathbf c^{\odot |t|}}{t!}. \tag{1}
\]

Partition the stage indices into a set \(Q\), a set \(N\), and disjoint pairs \(\{i,j\}\). Assume:

1. The quadrature identities \(\mathbf b^T\!\mathbf c^{\odot k}=1/(k+1)\) hold for \(0\le k\le p-1\). The weights on \(N\) are zero. On each pair \(c_i=c_j\) and \(b_i=-b_j\).
2. On \(Q\), \((\mathbf E_t)_i=0\) whenever \(|t|\le r\). On each pair choose an integer \(0\le m_{ij}\le r\). Both components of \(\mathbf E_t\) vanish for \(|t|\le m_{ij}\), and the two components are equal for \(|t|\le \max(r,p-m_{ij}-2)\).
3. For \(0\le a\le r-2\), define the row
   \[
   \mathbf d_a^T\coloneqq
     \mathbf b^T\!C^a A-\frac{\mathbf b^T\!(I-C^{a+1})}{a+1}. \tag{2}
   \]
   It is zero on \(Q\), opposite on each pair, and annihilates \(\mathbf c^{\odot k}\) for \(0\le k\le p-a-2\). Where either of its entries on a pair is nonzero, require the two components of \(\mathbf E_t\) to be equal through order \(p-a-2\). At any nonmatching index \(i\in N\) with \((\mathbf d_a)_i\ne0\), require \((\mathbf E_t)_i=0\) through order \(p-a-2\).

**Theorem.** These identities imply \(t!\,\mathbf b^T\boldsymbol{\Phi}_t(A)=1\) for every rooted tree \(|t|\le p\).

## Proof

First we show that summands containing two or more stage defects make no contribution to the elementary weight. For a tree with root children \(t_1,\ldots,t_\ell\), expand its weight vector using

\[
\boldsymbol{\Phi}_{[t_1,\ldots,t_\ell]}(A)=
    \bigodot_{\nu=1}^{\ell}
       \left(\frac{\mathbf c^{\odot|t_\nu|}}{t_\nu!}
           +\mathbf E_{t_\nu}\right). \tag{3}
\]

The term with no defects yields the desired elementary weight by quadrature and the tree factorial recursion. If at least two factors are defects, at a quadrature index at least one of them has order at most \(r\), since their summed orders are at most \(2r-1\). Thus that term vanishes on \(Q\). On a matching pair, a defect of order at most \(m_{ij}\) vanishes on both indices. Otherwise every defective factor has order at least \(m_{ij}+1\), and each such factor has order at most \(p-m_{ij}-2\) because there is at least one other defective factor. The complete products on the pair are equal. Their weights are opposite. The indices in \(N\) have zero weights. This disposes of every term with at least two defects.

It remains only to prove
\[
\mathbf b^T\! C^a\mathbf E_t=0
\qquad (a\ge0,\ a+|t|\le p-1). \tag{4}
\]

If \(a\ge r-1\), then \(|t|\le r\); hypothesis 2 and the opposite pair weights prove (4) directly.

For \(0\le a\le r-2\), we will use (2). First, \(\mathbf d_a^T\boldsymbol{\Phi}_t(A)=0\). Indeed, the expansion (3) for \(t\) itself has a defect-free term proportional to \(\mathbf c^{\odot (|t|-1)}\), which is annihilated by hypothesis 3. All other terms vanish on indices in \(N\) where \(\mathbf d_a\) is nonzero and have matching values on its active pairs: every child of \(t\) has order at most \(|t|-1\le p-a-2\). They therefore give zero when multiplied by \(\mathbf d_a^T\). The entries on \(Q\) are zero.

Prove (4) by induction on \(k=|t|\), simultaneously for every admissible \(a\). For \(k=1\), \(\mathbf E_t=0\). For \(k>1\), assume (4) for every smaller tree. The preceding expansion argument then proves the order condition for \(t\) and for the tree obtained by taking the rooted sum of \(t\) with \(a+1\) copies of \([\bullet]\). Both have root children of order strictly less than \(k\), and their orders are \(k\) and \(k+a+1\le p\), respectively. Consequently
\[
\begin{aligned}
\mathbf b^T\boldsymbol{\Phi}_t(A)&=\frac1{t!},\\
\mathbf b^T\! C^{a+1}\boldsymbol{\Phi}_t(A)&=\frac{k}{(k+a+1)t!}.
\end{aligned} \tag{5}
\]
The second denominator follows by changing the root factor in the tree factorial from \(k\) to \(k+a+1\). Substituting (5) and \(\mathbf d_a^T\boldsymbol{\Phi}_t(A)=0\) into (2),
\[
\begin{aligned}
\mathbf b^T\!C^a A\boldsymbol{\Phi}_t(A)
&=\frac{1}{a+1}\left(\frac1{t!}-\frac{k}{(k+a+1)t!}\right)\\
&=\frac1{(k+a+1)t!}\\
&=\frac{\mathbf b^T\!\mathbf c^{\odot(k+a)}}{t!}.
\end{aligned} \tag{6}
\]
This proves (4). Now (3), quadrature, and cancellation of every term containing a defect prove all elementary weights through order \(p\). \(\square\)

## Exact instantiated certificates

All stage labels here are zero-based, as in Feagin's source data.

| Tableau | \(Q\) | Paired stages \((i,j)\) | \(m_{ij}\) | Short-tree cutoff |
|---|---|---|---|---|
| Feagin10 | 0,8,9,10,11,16 | (1,15),(2,14),(4,13),(6,12) | 1,2,3,4 | 7 |
| Feagin12-nearby | 0,12,13,14,15,16,24 | (1,23),(2,22),(4,21),(6,20),(7,19),(9,18),(10,17) | 1,2,3,4,4,5,5 | 9 |

All backward rows (2) vanish also on \(N\) in these two instances. The exact residue checks in symmetry-certificate.py verify hypotheses 1–3 directly over the algebraic coefficient rings, using integer common denominators and the rooted-tree recurrence. For the 17-stage tableau, this requires 132 individual component identities and 156 pair identities. For the 25-stage tableau, it requires 373 component identities and 967 pair identities. The latter proves every one of the 7,813 ordinary order conditions through twelve. The separate strict positive chain residual interval at grade thirteen shows that the order is exactly twelve. This is not an interval inference of a zero order residual.

The primary construction uses reformulated order conditions and m-symmetry, as in Feagin (2012), sections 4–8. Here the theorem is stated and proved directly in terms of elementary weights and their stage-extension defects.
