# Linear completion of a scoped ERK12 tableau from its clocks and heads

**Theorem.** In the real strict nineteen-stage aligned two-escape multiclock core with singleton \(\mathbf d=d_2\mathbf e_2\) and the radial affine-in-head marker of the regular distinct/distinct chart, the true pure spaces through grade eleven are the explicitly generated spaces below. For fixed candidate clocks, quadratic and higher head vectors, and ordinary weights, the order-twelve tableau completion can therefore be certified by thirty linear advance tests and fixed output moments. Every tableau in this chart satisfies the tests. Conversely a strict lower-triangular solution of the tests and moments has all ordinary order-twelve conditions, provided the specified head product and marker identities hold. Separate core, adjoint, and earlier-history equations may be imposed to certify that the solution realizes a particular candidate in this chart. No completion or unrestricted stage-bound improvement is claimed; real ERK12 remains **19–20**. This is a written characteristic-zero result with exact arithmetic replay, not native Lean.

## 1. Determine the genuine pure spaces

Use grade equal to rooted order minus one and \(P_j=\mathbb R[X]_{\le j}\), with \(P_j=0\) for \(j<0\). Use the actual clocks \(\mathbf c\) (not normalized by \(t\)), \(C=\operatorname{diag}(\mathbf c)\), and the genuine vectors \(\mathbf d,\mathbf v,\mathbf w\) of the [core theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md). Write
\[
 \begin{aligned}
 F(X)&\coloneqq X D_5(X),&
 \phi(X)&\coloneqq \int_0^X F(u)\,du,\\
 G_g&\coloneqq
    \mathbb R\mathbf d+\mathbf v P_{g-3}(C)+\mathbf w P_{g-5}(C)
                      +\phi(\mathbf c)P_{g-7}(C) &&(2\le g\le11),
 \end{aligned}                                                     \tag{1}
\]
and take \(G_0=G_1=0\). A product of a vector and a polynomial space denotes the vector space of all its coordinatewise clock marks.

For clarity, the true paired space of grade \(g\) is the span of the Butcher weight vectors with their continuous scalar profiles. The numerical span is \(E_g\); its pure space \(F_g\) consists of numerical values of pairs with zero scalar profile. A scalar alias is a profile of a pair with zero numerical value. The scalar bush monomials \(X^j\), \(0\le j\le g\), are realized by actual vectors \(\mathbf c^{\odot j}\), not merely by chosen formal representatives.

The core theorem gives \(G_g=F_g\) through grade six, including \(F_2=\mathbb R\mathbf d\) from the two grade-two tree weights. For \(g\ge7\) each displayed generator is genuinely pure: the first three terms are the original columns and their marks; \(\phi(\mathbf c)\) is pure because \(\phi\) is an actual scalar alias of grade seven. This proves \(G_g\subseteq F_g\).

To get the opposite inclusion, use the [exact numerical clock spread](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md#1-the-entire-clock-filtration-of-the-backward-flag). For grades seven through ten, \(E_g\) is the consecutive clock spread of \(E_6\); grade ten is already full, so the same numerical span description works at eleven. Thus any \(\mathbf f\in F_g\) can be written numerically as \(p(\mathbf c)+\mathbf z\) with \(p\in P_g\) and \(\mathbf z\) in the first three terms of \(G_g\). Since \(p(\mathbf c)+\mathbf z\) has a genuine representative with scalar profile \(p\), subtracting the pure representative for \(\mathbf f\) proves that \(p\) is a genuine scalar alias. The [terminal alias theorem](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#1-two-genuine-zero-numerical-profiles-at-every-new-grade) gives exactly the aliases
\[
                 (1-X)^k F(X),\qquad (1-X)^{k-1}\phi(X),
                        \quad 1\le k\le g-6 .
\]
The numerical values of the latter lie in \(G_g\). The former evaluate to \((I-C)^k(F(\mathbf c)-\mathbf e_{19})\), since \(c_{19}=1\), and \(F(\mathbf c)-\mathbf e_{19}\) lies in \(G_6=F_6\). These values too belong to \(G_g\). Hence \(p(\mathbf c)+\mathbf z\in G_g\), proving \(F_g=G_g\) at every required grade. This argument does not identify a numerical pure space with the formal scalar kernel without accounting for the aliases.

## 2. Check all products independent of \(A\)

For a candidate use \(\mathbf d\) localized at stage two and \(\mathbf v,\mathbf w\) zero at stages 1, 2, and 19. Use the original square identity
\[
         \mathbf v^{\odot2}=R(C)\mathbf v+Q(C)\mathbf w,
           \qquad \deg R\le3,\quad \deg Q\le1,
\]
and the true marker \(w_i=\pi(c_i)-m(c_i)v_i\) on stages \(3,\ldots,18\), with \(\deg\pi\le5,\ \deg m\le2\). This is the affine marker of the stated radial chart in actual coordinates, with the normalizing scales absorbed into the two polynomials. Use it on these coordinates only. It gives the global identities
\[
 \begin{aligned}
 \mathbf v\odot\mathbf w
     &=\bigl(\pi(C)-m(C)R(C)\bigr)\mathbf v-m(C)Q(C)\mathbf w,\\
 \mathbf w^{\odot2}
     &=\pi(C)\mathbf w-m(C)(\mathbf v\odot\mathbf w).
 \end{aligned}
\]
They hold at the three literal exceptions as well, because both heads vanish there. Their grade bounds are eight and ten, respectively. Products with \(\mathbf d\) vanish for the other heads, or are scalar multiples of \(\mathbf d\) for \(\mathbf d^{\odot2}\) and \(\mathbf d\odot\phi(\mathbf c)\). Multiplying \(\mathbf v\) by \(\phi(\mathbf c)\) has grade at most ten since \(\deg\phi=7\); the corresponding \(\mathbf w\) product and the square of \(\phi(\mathbf c)\) first have grades twelve and fourteen and are not required. Thus every generator product through grade eleven belongs to the claimed grade space. Marks add their degrees, and scalar polynomial multiplication gives \(C G_g\subseteq G_{g+1}\). In particular \(G_j\odot G_k\subseteq G_{j+k}\) when \(j+k\le11\).

## 3. Complete the strict tableau by linear tests

For the given numerical inputs require the ordinary scalar moments and pure annihilator
\[
                 \mathbf b^{\mathsf T}\mathbf c^{\odot j}=\frac1{j+1}
                   \quad(0\le j\le11),
                 \qquad \mathbf b^{\mathsf T}G_{11}=0 .                \tag{2}
\]
The unknown strict \(A\) has 171 entries. Its advance tests are exactly the following list, where \(\mathbf c^{\odot0}=\mathbf1\):
\[
\begin{array}{rll}
 A\mathbf c^{\odot j}-\mathbf c^{\odot(j+1)}/(j+1)&\in G_{j+1},&0\le j\le10,\\
 A\mathbf d&\in G_3,\\
 A C^j\mathbf v&\in G_{j+4},&0\le j\le7,\\
 A C^j\mathbf w&\in G_{j+6},&0\le j\le5,\\
 A C^j\phi(\mathbf c)&\in G_{j+8},&0\le j\le3.
\end{array}                                                          \tag{3}
\]
The first test at \(j=0\) is \(A\mathbf1=\mathbf c\). Each vector inclusion can be imposed by multiplying by a basis of the annihilator of its fixed \(G\)-space. Thus (3) consists of thirty affine vector tests, linear in the entries of \(A\); the actual scalar row count depends on the ranks. True tableaux satisfy them by extension of the paired spaces and \(F_g=G_g\).

For sufficiency, (3) implies that advancing any represented pair \((p(\mathbf c)+\mathbf z,p)\), with \(\mathbf z\in G_g\) and \(\deg p\le g\le10\), gives scalar model \(\int_0^X p\) and error in \(G_{g+1}\). This follows by linearity from the scalar advances and the four types of pure generator advances. Likewise the coordinatewise product of two represented pairs gives the product of their scalar profiles and error in \(G_{g+k}\), by §2. Starting at the single vertex, a tree with any number of branches is obtained by extending each child tree and taking their rooted sum. Induction on this construction therefore puts the difference between its actual Butcher weight vector and its scalar profile evaluated on \(\mathbf c\) in \(G_{|t|-1}\). The scalar polynomial is \(|t|X^{|t|-1}/t!\): integrating a child profile gives \(X^{|u|}/u!\), and multiplication over all children gives the desired expression by the tree factorial recursion. For \(|t|\le12\), (2) now gives the exact elementary weight \(1/t!\). No other enumerated tree conditions are needed.

If the task is to realize the given core vectors as the exact intended defects, add \(A\mathbf c-\mathbf c^{\odot2}/2=\mathbf d,\ A\mathbf d=\mathbf v,\ A\mathbf v=(tI-C)\mathbf v,\ A(C-tI)\mathbf v=\mathbf w\). Original alignment, a prescribed second adjoint, and any literal earlier rows can likewise be imposed as fixed affine equations on \(A\). The sufficiency for ordinary rooted order does not assert those extra identities or that an arbitrary solution realizes particular chart ranks: ranks and previously claimed physical placements should be verified if chart membership matters. Nor does it produce the candidate clocks, heads or weights. It removes nonlinear tableau-entry elimination once those are supplied.

The replay checks the product identities and grade caps, and independently checks the scalar primitive normalization on all 7,813 unordered rooted trees through order twelve, including arbitrary root arity.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
