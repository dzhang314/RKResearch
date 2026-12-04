# Weighted rank two is impossible in the three-label Lobatto chart

Under the hypotheses of the [original three-label Lobatto residual](../erk16-three-label-exact-lobatto-residual/README.md), the weighted rank \(r=\dim(\mathbf b\odot W_{10})\) cannot be two. Together with the [thirteen-coordinate exclusion](../erk16-three-label-lobatto-thirteen-coordinates-excluded/README.md), this leaves only \(r=0,1\) in this branch.

Indeed \(z+r\ge14\) and \(z+m_{\rm act}+9\le25\) imply that at \(r=2\), \(z=12\) and \(m_{\rm act}=4\). There are two active paired seed fibres and exactly nine individual live outside Lobatto sites. At most one physical site of the third, inactive seed fibre is outside \(S\), since all its sites have the same clock. It has at least one nonorigin silent site. Its clock is denoted \(\xi\).

## 1. A true thirteen-dimensional space from the silent seed entries

Let
\[
                        \widetilde S\coloneqq S\cap\ker(\mathbf d^\mathsf T).
\tag{1}
\]
The restriction of \(\mathbf d\) to \(S\) occurs only on the silent sites of the inactive seed fibre, so \(\widetilde S\) is a rank-thirteen actual clock-invariant space. It contains \(W_{10}\) and \(F_8\), since \(\mathbf d\) annihilates \(E_{13}\). The actual signed seed span \(U\) restricts to zero on \(\widetilde S\).

Write \(\widetilde h\) for the restriction of the actual reverse head functional \(\mathbf h^\mathsf T\) to \(\widetilde S\), and let \(n_h\) count its nonzero clock components as a functional. There are at least four such components. Otherwise the whole pooled \(\mathbf h\)-support lies on at most twelve labels: the nine original outside Lobatto clocks and at most three further restriction clocks. To check the possibly deficient clock \(\xi\), if there is a live inactive seed site outside \(S\), then \(\xi\) is already a Lobatto clock. Otherwise the whole inactive fibre is silent and its constant indicator belongs to \(\widetilde S\), since its original signed seed pool is zero. Thus any nonzero numeric \(\mathbf h\)-pool there is recorded by the restriction. At every other clock no \(S\)-coordinate was lost in forming (1). As \(\mathbf h\in E_{11}^\perp\), scalar interpolation would make all numeric pools zero. But a nonseed nonzero \(\mathbf h\)-component (at least four guaranteed by the original reverse cyclic flag) is either inside \(S\), or at a unique outside coordinate and then must have an \(S\)-contribution at the same clock. This would require at least four restriction clocks, a contradiction. Consequently
\[
                F_8=\{\mathbf v\in\widetilde S:
                       \mathbf h^\mathsf T C^j\mathbf v=0,\ 0\le j\le3\}
\tag{2}
\]
by the actual \(E_8^\perp=U+\mathbf h\mathbb R[Y]_{\le3}\), the four independent restriction moments, and \(\dim F_8=9\). Define \(H\subseteq\widetilde S\) to be the invariant blockwise kernel of \(\widetilde h\), of dimension \(13-n_h\). In particular \(V\subseteq H\).

If the inactive seed fibre is a pair, \(\widetilde S\) is itself a coordinate algebra: (1) either removes one silent axis (its live mate is already outside) or identifies the two silent axes with a constant block (the signed weights are opposite). The [thirteen-coordinate exclusion](../erk16-three-label-lobatto-thirteen-coordinates-excluded/README.md) then applies to this algebra. Its proof only uses the thirteen actual atomic coordinates, (2), the original cyclic spaces and outside clean primitives, all of which remain valid. A merged silent pair is one atom for the counts (a rank-one quadratic block can therefore be one atom without being a single physical site; the clean proofs use its constant-block difference rows). If a silent axis is removed, its clock is the same as its live mate, so it is itself another outside read that kills \(F_8\); no assumption of a nonzero weight is needed for the two selected clean primitive identities. Thus only an inactive triple remains.

## 2. The inactive triple has just one defective clock direction

Let \(D\) be the two or three silent sites of the inactive triple. The third site, if outside \(S\), is live. Put
\(K=\ker(\mathbf d_D^\mathsf T)\) on these silent coordinates. For any actual \(\mathbf v\in F_6\), both \(\mathbf v\) and \(\mathbf v^{\odot2}\) are annihilated by \(\mathbf d\), since their grades are at most twelve. Restricted to the active pairs, their contributions cancel because \(\mathbf v\in S\) is uniform there; elsewhere in \(S\) the seed is zero except on \(D\). Thus its restriction to \(D\) obeys both the linear and quadratic constraints with coefficients \(\mathbf d_D\).

If \(D\) has two sites, the sum of their seed entries is nonzero (it is the negative of the live third entry). The simultaneous constraints make \(\mathbf v|_D=0\): substitute the linear relation into the quadratic and use the nonzero subtotal. If \(D\) has three sites, their signed sum is zero. The diagonal bilinear form \(\operatorname{diag}(\mathbf d_D)\) is nondegenerate and its restriction to \(K=\mathbf1^\perp\) has radical exactly the constant line. On the resulting one-dimensional nondegenerate quotient, the quadratic vanishing forces the constant line. Thus there is one forbidden quotient direction
\[
             \Delta:\widetilde S_\xi\longrightarrow K/K_0,\qquad
 K_0=\begin{cases}
 0,&|D|=2,\\
 \mathbb R\mathbf1,&|D|=3,
 \end{cases}
\tag{3}
\]
where the map restricts to the \(D\) coordinates. It is surjective, and every \(F_6\) column has zero \(\Delta\)-component. Including other ordinary silent atoms with numerical clock \(\xi\) does not change (3). At every other clock \(x\ne\xi\), \(\widetilde S_x=S_x\) is an ordinary coordinate algebra.

Choose a cyclic generator \(\mathbf w\) and define \(\mu_x\) as the \(\widetilde h\)-pairing with its clock component. Then \(\mu\ne0\), since otherwise \(W_{10}\subseteq H\) while \(\dim H=13-n_h\le9\). One useful consequence of (3) is
\[
 \text{if }\mu_\xi\ne0\text{ or }\widetilde h_\xi=0,\quad
                         (H/V)_\xi\ne0 .
\tag{4}
\]
Indeed take a vector at the clock \(\xi\) with nonzero \(\Delta\). If \(\mu_\xi\ne0\), subtract a multiple of the actual \(\mathbf w_\xi\) to annul its \(\widetilde h\)-pairing; this preserves the nonzero defect component since \(\mathbf w\in F_5\). If \(\widetilde h_\xi=0\), no subtraction is needed. In either case the resulting vector is in \(H_\xi\setminus V_\xi\), because \(V\subseteq F_5\) has zero \(\Delta\).

## 3. Rank-two forward invariant part

The genuine \(\mathbf q\in V\) from the [Lobatto proof](../erk16-three-label-exact-lobatto-residual/README.md) makes \(\dim V=1\) or two. If \(\dim V=2\) and \(F_3=V\), the prior [five-head obstruction](../erk16-low-label-forward-three-invariant-hermite/README.md) applies. Otherwise the marks into \(F_5\) earn a genuine generator \(\mathbf w\in F_3\). Its marks through \(C^5\mathbf w\) lie in \(F_8\); (2) gives \(\mu\)-moments through degree eight, hence at least ten nonzero \(\mu\)-labels. Because \(\dim V=2,\ n_h\le11\). If \(n_h=11\), \(H=V\), so (4) makes \(\mu_\xi=0\) and \(\widetilde h_\xi\ne0\). All other \(\widetilde h\)-labels have nonzero \(\mu\). If \(n_h=10\), all ten labels have nonzero \(\mu\); (4) therefore applies regardless of whether \(\widetilde h_\xi\) is zero, and the one-dimensional \(H/V\) is supported at \(\xi\).

For \(x\ne\xi\), this gives \(H_x=V_x\), with \(\widetilde S_x/V_x\) one-dimensional and carrying a nonzero \(\mathbf w\)-head if \(\widetilde h_x\ne0\); otherwise it is zero. For any \(\mathbf v\in V\), the actual product \(\mathbf v\odot\mathbf w\in F_8\) has support on at most two clocks; (2) puts it in \(H\) by clock interpolation. Thus multiplication by \(\mathbf w\) preserves \(V_x\) for \(x\ne\xi\). The same homogeneous causal quotient as in the [thirteen-coordinate rank-two obstruction](../erk16-three-label-lobatto-thirteen-coordinates-excluded/README.md#2-exclude-forward-invariant-rank-two) gives \(g_i=\lambda_i P(x_i)\) at the heads off \(\xi\), with \(\deg P\le3\), from \(\mathbf w^{\odot2}\in F_6\). At \(\xi\) do not assert any head relation.

Take the scalar polynomial \(Q(X)=(X-\xi)P(X)\) and the pure input \((C-\xi I)\mathbf w\). They match on all reads supported in \(S\): at ordinary clocks by the preceding quotient identity (seed differences read both as zero), and at the defective numerical clock by the mask. Both are nonzero on some ordinary head by the \(\mu\)-count. The pure input vanishes on original outside-\(S\) reads. Those rows kill \(F_8\) and include the nine original Lobatto clocks, so the first three and second two clean scalar masks of the [quartic determinant obstruction](../erk16-three-label-lobatto-thirteen-coordinates-excluded/README.md#1-a-real-quartic-clean-stop-obstruction) are fully paid (scalar degree at most seven and actual unary grade at most eight). This contradicts its negative-discriminant determinant.

## 4. Rank-one forward invariant part

Now \(V=\mathbb R\mathbf q\) is one constant silent-clock block. Its actual \(A\mathbf q\) has a nonzero quotient class \(p(C)\mathbf w\), \(\deg p\le1\), by the direct nonzero-class proof in the [tilted-line lemma](../erk16-seven-silent-grade-three-generator-repair/README.md#a-tilted-line-lemma). With constant \(p\) the previous local grade-three-generator chronology already gives a contradiction; it needs only the true rank-one block and outside scalar support. Otherwise put \(\mathbf u=A\mathbf q\in F_3\) and let \(p\) be genuinely linear. The moments of \(\mu\) vanish through degree six and those of \(p\mu\) through degree eight because of the true marks of \(\mathbf w\in F_5,\ \mathbf u\in F_3\) into (2). Thus \(\mu\) vanishes through degree nine, and has eleven or twelve nonzero labels, with \(n_h\le12\).

If \(n_h=12\), \(H=V\), so (4) makes \(\mu_\xi=0\) and \(\widetilde h_\xi\ne0\), leaving exactly eleven nonzero labels. If \(n_h=11\), all eleven labels are nonzero in \(\mu\), so (4) puts the entire one-dimensional \(H/V\) at \(\xi\). Again \(H_x=V_x\) at every \(x\ne\xi\). In both cases every surviving atomic head off \(\xi\) is at an actual \(\mu\)-clock; if \(\widetilde h_x=0\) there is no quotient read there. Quotient the literal \(\mathbf q\)-block first; \(\mathbf w\) is constant there because \(\mathbf q\odot\mathbf w\in V\). This quotient and the active seed differences preserve the constant and grade bookkeeping as before.

The actual \(\mathbf u^{\odot2}\in F_6\) gives a polynomial \(R\) of degree at most four with \(p(x)^2w=R(x)\) at nonzero individual heads outside the \(\mathbf q\)-support. Divide \(R=pB+\gamma\), \(\deg B\le3\). If the numerical root of \(p\) is not a head, the \(\mathbf h\)-pairing of the true \(\mathbf w\odot\mathbf u\in F_8\) gives
\[
                    0=\sum_x\mu_x R(x)/p(x)
                           =\gamma\sum_x\mu_x/p(x).
\]
The last sum is nonzero: eleven nonzero masses with moments through nine are a nonzero barycentric vector on their eleven labels, whose simple Cauchy transform has a nonzero constant numerator. Thus \(\gamma=0\). If the root of \(p\) is a head, \(R=0\) there and \(\gamma=0\) as well. If that head clock is not \(\xi\), its \(\mu\) is nonzero. The same pairing of \(\mathbf w\odot\mathbf u\), now subtracting the polynomial contribution at the \(p\)-root, forces \(B=0\) there. No division is made at that root. Therefore at every head off the exceptional clock \(\xi\), the actual \(\mathbf u\)-read equals the scalar \(B(x)\); a possible mismatch at \(\xi\) is harmless.

Use \(Q(X)=(X-\xi)B(X)\) and the actual pure input \((C-\xi I)A\mathbf q\). On the inside reads off \(\xi\), they match by the preceding paragraph and the individual-head reads after the constant-block deletion. At \(\xi\) they both vanish; active fibre differences also kill them. Outside \(S\) the pure input vanishes. As above their first three and second two genuine masks at outside Lobatto rows pay through grade eight, so the real quartic determinant excludes the case. This also covers a root of \(p\) at the exceptional clock without assuming it is absent.

Thus the \(r=2\) Lobatto chart is empty, including the inactive triple. No rank-zero or rank-one weighted-image conclusion is needed for this exclusion.
