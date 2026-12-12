# A causal shear for the masked pair at a weighted clock

In the normalized real width-twenty DIRK14 seven-pair chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), assume eight ordinary nonzero weights, a weighted literal first class, and two weighted exterior singleton rows. Let \(i<j\) be the actual two raws of the only unweighted dirty pair, at clock \(\sigma\). Suppose a weighted exterior raw \(k\) also has clock \(\sigma\).

* If \(k<j\), a real, causal, same-clock similarity gives a normalized tableau with one weighted exterior singleton and no unweighted dirty pair. It preserves order, the stated ranks, all ordinary weights and all physical row clocks. The ordinary weighted class at \(\sigma\) still debuts at \(k\).
* Independently, \(k\) cannot be among the first four proper weighted class debuts. Thus the shared-clock chart not handled by the similarity has \(j<k\), with \(k\) fifth or later in proper weighted class debuts. If \(k\) is the second nonorigin physically weighted row, it is the seventh proper weighted class debut.

This is a structural reduction in the indicated repeated-clock configuration, not an exclusion of the late branch or of the whole two-exterior chart.

## 1. The invariant mask and the true first five grades

Two weighted exterior raws and eight ordinary weights leave six weighted dirty labels and one unweighted dirty pair. By the [normalized flag](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md), every \(F_6\) vector is zero at ordinarily weighted raws. Moreover \(F_4\) restricts to a scalar polynomial of degree at most four on all seven dirty labels, by the [actual supported flag](../dirk14-width-twenty-low-fifteen-nineteen-seven-zero-pool-all-pairs/README.md#1-all-genuine-fifth-inputs-are-constant-on-each-dirty-fibre). It vanishes at six such labels and therefore on the whole dirty support. The genuine identities \(F_5=F_4+CF_4\) and \(U=F_5+CF_5\) show that \(U=F_6^0\) is exactly the four unweighted exterior axes, by dimension four. The only other direction in \(K=F_7^0\) is the actual indicator of \(\{i,j\}\). It supplies the single active mask clock \(\sigma\); the rank-five prefix lemma in the flag forces a pivot at this clock by the first three proper debuts and excludes \(\sigma=0\).

In particular all \(E_5\) vectors agree on \(i,j,k\): their scalar evaluations agree at the common clock and their \(F_5\) parts are supported on the other four exterior axes. This is a physical equality at all three raws, not just a pooled equality.

## 2. The shear when the weighted exterior raw precedes \(j\)

Assume \(k<j\). Let \(\mathbf e_l\) denote the physical coordinate vector for index \(l\), and set
\[
        N\coloneqq \mathbf e_j(\mathbf e_k-\mathbf e_i)^{\mathsf T},
        \qquad S\coloneqq I+N,\qquad
        A'\coloneqq SAS^{-1},\qquad
        \mathbf b'\coloneqq S^{-\mathsf T}\mathbf b .
\]
Here \(N^2=0\), so \(S^{-1}=I-N\). Both \(i,k\) precede \(j\); hence \(S,S^{-1}\) are lower triangular and \(A'\) is lower triangular in the original physical order. The row sum of \(N\) is zero and its three involved clocks agree, so \(S\mathbf1=\mathbf1\), \(SC=CS\) and \(A'\mathbf1=\mathbf c\). Since \(b_j=0\), \(\mathbf b'=\mathbf b\) exactly. The genuine identity \(A^{\mathsf T}\mathbf b=(I-C)\mathbf b\) is preserved by similarity and commutation with \(C\).

Here are the nonlinear checks. For any two original columns the product difference
\[
 (S\mathbf x)\odot(S\mathbf y)-S(\mathbf x\odot\mathbf y)
\]
is supported at row \(j\). It is zero if either column agrees on \(i,j,k\): the common value then factors out of the changed row and its coefficients sum to one. Thus it is zero if one factor is a genuine \(E_5\) column. Extension intertwines exactly by \(A'S=SA\). With grade equal to rooted order minus one, rooted sum adds grades and extension raises the grade by one. Induction over rooted extension and rooted sum now gives exact rooted-vector covariance through grade eleven: a new product difference requires both factors of grade at least six. This also covers a product of several factors by iterating rooted sums. In grade twelve all discrepancies are supported at \(j\). In grade thirteen there can be another such product difference, multiplication of a grade-twelve discrepancy by a lower-grade column (still supported at \(j\)), or the single advance of a grade-twelve discrepancy by \(A'\). Two lower-grade discrepancies cannot be multiplied within this budget, nor can a grade-twelve discrepancy advance twice. The output kills every term because
\[
                   (\mathbf b')^{\mathsf T}\mathbf e_j=0,\qquad
                   (\mathbf b')^{\mathsf T}A'\mathbf e_j=(1-c_j)b_j=0 .
\]
Thus every rooted elementary weight through order fourteen is preserved, not just the scalar primitive identities.

Covariance through grade eleven gives \(E_6'=SE_6,\ E_7'=SE_7,\ E_{11}'=SE_{11}\). The annihilating generator is \(\mathbf q'=S^{-\mathsf T}\mathbf q\). If \(q_i=\xi=-q_j\), the new entries at \(i,k,j\) are \(0,\xi,-\xi\). All other entries are unchanged. The real sixth head transforms as \(\mathbf h'=S\mathbf h\); at \(k\) it is still zero and at \(j\) it is \(h_j-h_i\ne0\). The other six paid opposite-pair differences are unchanged. Thus the new actual dirty pair is \(k,j\), weighted only at \(k\), and \(i\) becomes an exterior unweighted raw. The ordinary weighted classes have the same earliest physical raws as before: in particular the new class \(k,j\) debuts at \(k\), formerly the singleton. The literal first raw and class stay weighted since the proper clock \(\sigma\) is nonzero. The physical width and number of ordinary weights do not change, and the number of weighted exterior raws decreases to one.

We do not claim full pointwise covariance at grade twelve. Instead \(M_6'=\mathbf q'\mathcal P_4(C)\) follows from the exact \(E_7\) covariance and \(SC=CS\). Hence \(E_7'\) contains the thirteen-dimensional space of columns constant on the seven new pairs. The columns \(\mathbf h',C\mathbf h',\ldots,C^6\mathbf h'\) in \(E_{12}'\) give seven independent difference profiles by the Vandermonde matrix on the seven distinct dirty labels and the nonzero head difference at each. This earns full \(E_{12}'\). Also \(E_6'=E_5'+CE_5'+\mathbb R\mathbf h'\) by the same covariance; \(E_5'\) is scalar on the new dirty raws, giving trace dimension eight there and the normalized six-dimensional supported part of \(M_7'\). The sixth zero-profile mask remains the same four original exterior axes: \(S\) fixes them, and the surviving new head has nonzero profile. The new fifth mask direction is the actual exterior axis at \(i\). Thus the reduction lands in the normalized one-exterior chart, and in fact in its invariant-mask subcase, without assuming a new lower bound there.

## 3. A separate chronological restriction on the weighted raw \(k\)

The argument here is on the original tableau, whether or not \(k<j\). Project away only the four genuine exterior axes \(U\), not the whole \(K\). The true \(F_7\) space in this projection is the span of the head and its clock multiple together with the physical indicator of \(\{i,j\}\), since \(K/U\) is this single indicator line and the two nonzero signed profiles are the head and its clock multiple. At the actual exterior weighted raw \(k\), all three columns are zero.

Suppose \(k\)'s weighted class is among the first four nonzero weighted class debuts. Pad the proper weighted labels in its physical prefix, including \(\sigma\), to four distinct nonzero weighted labels \(\{\sigma,a,b,e\}\). Padding includes only genuine proper weighted labels. All actual retained prefix clocks outside \(U\) are zero or in this set: a raw in a weighted dirty pair can precede its own ordinary-weighted peer, but then its weighted class has already debuted; the unweighted dirty pair shares the clock \(\sigma\). Put \(G=x(x-\sigma)(x-a)(x-b)\). The two scalar inputs \((x-e)G\) and \(x(x-e)G\) have degree at most six. After subtracting their coordinates on the four exterior axes \(U\subset F_6\), they vanish throughout the actual prefix including \(k\). Their actual grade-seven scalar primitive discrepancies therefore give the negatives of their primitives at \(k\). But every projected \(F_7\) value there is zero. This yields
\[
 \mathcal J(xG)(\sigma)=e\,\mathcal JG(\sigma),\qquad
 \mathcal J(x^2G)(\sigma)=e\,\mathcal J(xG)(\sigma).
\]
By the quartic identity in the [invariant-mask norm proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-invariant-mask-early-live/README.md), the comparison factor \(D(a,b,\sigma)\) vanishes. Its three arguments are actual proper weighted labels. The norm and quadratic-place contradiction in that proof exclude any such vanishing in a genuine chart; this implication needs only the ordinary grid once the determinant zero has been derived. Hence \(k\) is fifth or later in order of proper weighted class debuts.

Finally by [exact weighted chronology](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-chronology-join/README.md) all seven proper weighted classes have debuted at the time of the second nonorigin physically weighted row. If that row is the exterior \(k\), its class first appears at that row itself, so it is the seventh such class debut. No claim of impossibility is made for these late placements.

## Replay

This is a source-only similarity and chronology result. The replay verifies its direct mathematical inputs without rerunning either quadratic scan.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
