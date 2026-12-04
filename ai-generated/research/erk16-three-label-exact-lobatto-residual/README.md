# The three-label residual has exact Lobatto output clocks

Consider the original real strictly explicit 25-stage, order-sixteen chart with \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), three numerical quadratic-seed labels, and \(\mathbf b\odot\mathbf q=0\). Let \(z\) count nonorigin individual zero weights and \(r=\dim(\mathbf b\odot W_{10})\) be the rank of the actual weighted ten-mark cyclic space. Let \(m_{\rm act}\) count the physical seed sites on the \(r\) active signed fibres. Then
\[
                           12\le z+r,\qquad z+m_{\rm act}+9\le25.
\tag{1}
\]
Moreover the effective output outside the silent axes and active seed fibres uses exactly the nine Legendre–Gauss–Lobatto clocks on \([0,1]\). Every one of their ordinary pooled weights is positive. The literal terminal has weight \(1/72\) and is the only individually live outside site at clock \(1\). These statements leave a smaller residual, not a width exclusion.

## 1. The forward quadratic defect is in the invariant part

The actual one-drop forward spaces give a maximal invariant \(V\subseteq F_5\) of dimension \(j\le2\), and a cyclic generator \(\mathbf w\). Write \(\mathbf q=\mathbf v+p(C)\mathbf w\) modulo \(V\). Its third actual clock mark is in \(F_5\). Comparing the polynomial classes on the at least \(9-j\) nonzero clock components of \(W_9/V\) shows that, if \(p\ne0\), then \(\deg p\le1-j\). This comparison is independent of the weighted rank \(r\).

If \(j=0\) and \(p\) is nonconstant, \(\mathbf q^{\odot2}\in F_4\) and \(\mathbf w\odot\mathbf q\in F_7\), with trace degrees at most three and six, respectively (for the first bound, mark \(F_4\) once into \(F_5\)). On the original nonzero heads they give \(p(x)^2w=R(x)\) and \(p(x)w=B(x)\). The relation \(R=pB\) holds identically by comparison on at least ten actual head labels, so \(\deg B\le2\). The original grade-two input \(\mathbf q\) agrees with \(B(x)\) on those heads, including any root of \(p\), and is zero on the clean rows. Its true first scalar marks and unary advances, and the original scalar primitives of \(B(X)X^s\) for \(s\le3\), give exactly the [clean cubic stops](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md#2-an-exact-scalar-identity-on-the-clean-rows). This is impossible. If \(j=0\) and \(p\) is constant, the nonzero quadratic defect makes the generator itself an actual \(F_2\) column. Its square lies in \(F_4\), so its nonzero head values are a polynomial of degree at most three, with the same contradiction.

If \(j=1\) and \(p\ne0\), the degree bound makes \(p\) constant, and we can choose the actual \(\mathbf q\in F_2\) as the cyclic generator. For each \(\mathbf v\in V\), the product \(\mathbf q\odot\mathbf v\in F_7\) is supported on the sole numerical clock of \(V\); its trace lies in \(V\) because the degree-at-most-five quotient vanishes on at least eight other actual head clocks. Quotient causally in blocks jointly homogeneous for \(C\) and \(\operatorname{diag}(\mathbf q)\). The actual \(\mathbf q^2\in F_4\) and its mark into \(F_5\) give a polynomial head trace of degree at most two, while each read within a joint block satisfies \(g_i=q_{\rm block}\lambda_i\). Thus on every head \(g_i=\lambda_i P(x_i)\) for this common polynomial. The same clean stops contradict it. If \(j=2\), the degree bound already forbids \(p\ne0\).

In all these clean-stop uses at least two distinct nonzero clean clocks are available: original scalar quadrature has at least eight live numerical clocks, at most three clocks support \(U\), and \(\mathbf b\odot F_5\subseteq U\) is already earned from reverse invariant rank three. Thus \(\mathbf q\in V\) for every \(r\). Its support is on at most one numerical clock: two would put the independent \(\mathbf q,C\mathbf q\) in \(F_3\cap V\) of rank two, excluded by either the [fully invariant grade-three theorem](../erk16-low-label-forward-three-invariant-hermite/README.md) or the [rank-two grade-three head theorem](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md).

## 2. The original eighth pure space is in the coordinate algebra

Let \(S\) be the direct span of the physical nonorigin silent axes and the \(r\) active seed-fibre indicators. The original \(W_{10}\) has uniform seed trace by \(\mathbf d\odot F_5\subseteq U\). Its weighted image is invariant, hence the direct span of \(r\) of the three signed seed-fibre rows with distinct clocks. On each such active fibre all sites are individually live, off the origin, with constant ratio \(b_i/d_i\). On any inactive fibre, if a site is live, uniformity makes the whole \(W_{10}\)-trace zero there; an entirely silent inactive fibre contributes only silent coordinates. Thus the indicated axes and indicators are disjoint, \(W_{10}\subseteq S\), and \(S\) is a clock-invariant coordinate algebra of dimension \(z+r\). These observations require no equality in the prior silent count.

Suppose \(F_8\not\subseteq S\). Then \(F_8\cap S=W_8\) by the ranks nine and eight, and \(\mathbf q\in V\) by Section 1. If \(\dim V=2\), the [simultaneous clock-and-head-value quotient proof](../erk16-three-label-eight-silent-complete/README.md#2-exclude-a-two-dimensional-forward-invariant-part) excludes this situation. That proof uses \(F_8\cap S=W_8\), not the dimension of \(S\); it handles the actual \(F_3=V\) case separately. If \(\dim V=1\), \(\mathbf q\) is a nonzero constant on its silent one-clock physical block by the square trace, and the [tilted-line repair](../erk16-seven-silent-grade-three-generator-repair/README.md#a-tilted-line-lemma) gives the genuine \(F_3\) generator. The [local quartic and head-clock exclusions](../erk16-three-label-eight-silent-complete/README.md#4-transfer-the-exact-six-collision-and-seventh-head-contradictions) then apply with the same actual primitive and advance grades. This is a contradiction in both cases. Thus
\[
                                      F_8\subseteq S.
\tag{2}
\]

If \(\dim S\le11\), the [two original clock-span steps](../erk16-three-label-eight-silent-complete/README.md#1-a-coordinate-algebra-for-eight-zeros) from \(F_8\subseteq S\) are impossible: an invariant first span of rank at least nine in \(F_9\) would force \(f_{10}\ge14\), and otherwise the second has rank at least eleven, is \(S\), and would force \(f_{11}\ge16\). The actual respective anchored upper bounds are thirteen and fifteen. This proves the left inequality in (1).

## 3. A terminal cardinal polynomial fixes every live outside clock

The original terminal coordinate vector belongs to \(E_8\), its output weight \(b_t\) is nonzero, and \(c_t=1,d_t=0\) by the original backward census. Decompose it using the midpoint polynomial model:
\[
                 \mathbf e_t=\mathbf v+P(\mathbf c),\qquad
                  \mathbf v\in F_8,\quad\deg P\le8,\quad P(0)=0 .
\tag{3}
\]
The anchoring follows by the literal origin coordinate. Multiplication by \(\mathbf b\odot\mathbf c^{\odot j}\), with \(0\le j\le7\), and the original order conditions give
\[
                      \int_0^1 X^jP(X)\,dX=b_t .
\tag{4}
\]
Here the pure grade budget is \(8+7+1=16\), and the scalar degree is at most fifteen. The anchored degree-eight solution is unique because the corresponding moment form is the positive weight-\(X\) Gram form on degree at most seven.

Put \(L_8(X)=(8!)^{-1}\frac{d^8}{dX^8}(X^8(X-1)^8)\). It is the shifted Legendre polynomial normalized by \(L_8(1)=1\), and integration by parts gives
\[
                   P(X)=b_t X L_8'(X).
\tag{5}
\]
Indeed \(\int X^{j+1}L_8'=1\) for \(j\le7\), using the orthogonality of \(L_8\); uniqueness follows from (4). Its derivative at \(1\) is \(72\), either from Rodrigues or the linear coefficient of the expansion at one. The terminal is outside the support of \(S\); it is live and not a seed. By (2) its \(\mathbf v\)-coordinate vanishes, so \(P(1)=1\) by (3) and \(b_t=1/72\).

For any other live original site outside \(S\), (3) gives \(P(c_i)=0\). The roots of (5) are zero and the seven distinct interior roots of \(L_8'\). Indeed orthogonality gives eight interior sign changes for \(L_8\) (else multiply by the polynomial of its interior sign changes and integrate), and Rolle's theorem gives seven distinct interior derivative roots. Consequently the only possible outside live numerical clocks are the nine Lobatto clocks \(0,1\) and these seven roots. The terminal is the unique such live site at \(1\).

The quadrature from all \(S\)-sites is zero on every polynomial in the clock: silent weights vanish individually, and each active seed fibre has zero ordinary pooled weight because \(\mathbf b\) is proportional to its signed zero-pool seed. Hence ordinary scalar quadrature of order sixteen is entirely supported by the live outside sites. In fact it uses **all nine** clocks with strictly positive numerical aggregate. At an interior Lobatto clock \(u\), the polynomial
\[
                  X(1-X)\prod_{\substack{v\ \mathrm{interior}\\v\ne u}}
                                                   (X-v)^2
\]
has degree fourteen, is zero at every other allowed clock, and is nonnegative with positive integral. Analogously \((1-X)\prod_{v\ \mathrm{interior}}(X-v)^2\) and \(X\prod_{v\ \mathrm{interior}}(X-v)^2\) have degree fifteen and isolate zero and one. Thus each pooled weight is positive by the paid scalar moments. There are at least nine distinct original live sites outside \(S\), proving the right inequality in (1).

In particular \(r=3\) gives \(z=9\) or \(10\) when the seed fibres are pairs, and \(z=9\) if one is a triple. At \(r=2\), it gives \(10\le z\le12\), with \(z\le11\) if an active fibre is the triple. At \(r=1\), it gives \(11\le z\le14\), with \(z\le13\) if that fibre is the triple; at \(r=0\), it gives \(12\le z\le16\). If the right inequality in (1) is an equality, the nine outside live sites are individually the nine Lobatto clocks, and the literal origin is live. Their weights are uniquely determined by ordinary interpolation; invariance of the grid and exact integral under \(X\mapsto1-X\) makes the two literal endpoint weights both \(1/72\).

This necessary Lobatto chart is a written result. This does not yet exclude any of the listed Lobatto-remnant counts.
