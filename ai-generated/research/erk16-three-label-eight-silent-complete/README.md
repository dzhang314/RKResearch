# Eight silent stages are impossible in the three-label chart

Let a real strictly explicit 25-stage Runge–Kutta tableau satisfy ordinary rooted order sixteen, with \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), three numerical labels on its original quadratic reverse seed, and \(\mathbf b\odot\mathbf q=0\) for the actual forward quadratic defect. Then at least **nine original nonorigin physical stages** have zero output weight.

The [separate grade-three-generator repair](../erk16-seven-silent-grade-three-generator-repair/README.md) already excludes exactly seven nonorigin zeros. This packet excludes exactly eight, including the case where the weighted kernel misses one silent direction.

## 1. A coordinate algebra for eight zeros

Let \(z\) be the number of nonorigin individual zero weights, \(Z\) the span of their physical axes, \(V\) the forward invariant part, and \(W_m\) the actual pure cyclic spaces of the [saturation theorem](../erk16-low-seed-silent-axis-saturation/README.md). Write \(U\) for the reverse invariant rank-three span of the signed seed-fibre rows and \(r=\dim(\mathbf b\odot W_{10})\). The saturation theorem gives \(z\ge10-r\ge7\), \(\dim W_m=m\) for \(5\le m\le10\), and a clock-invariant weighted image contained in \(U\). Suppose \(z=8\), so \(r=2\) or \(3\). The weighted image, being invariant, is the span of exactly \(r\) of the three signed seed-fibre rows, selected by their distinct numerical clocks.

Every \(W_{10}\) column is uniform on each actual seed fibre by the paid original \(\mathbf d\odot F_5\subseteq U\) and clock marking. On a fibre in the weighted image, lifting its signed row shows that every physical site there is live, the origin is not on that fibre, and \(b_i/d_i\) is constant on it. At \((8,3)\) this proves all physical seed sites are live. At \((8,2)\), the equality \(z=10-r\) makes the weighted kernel all of \(Z\); no silent stage can then be a seed, since its individual axis in \(W_{10}\) would break seed uniformity on a fibre of at least two actual sites. In every case the \(r\) active seed indicators and the silent axes have disjoint supports.

Let \(S\) be the coordinate subalgebra spanned by those indicators and \(Z\). It is clock invariant, has dimension \(z+r\in\{10,11\}\), and contains \(W_{10}\): a member of \(W_{10}\) is uniform on the physical seed fibres, and can be nonzero off the silent stages only on a fibre in its weighted support. At the literal origin all pure columns are zero. The same reasoning distinguishes inactive numerical pools from individually silent sites.

We need the exact intersection
\[
                                F_8\cap S=W_8 .
\tag{1}
\]
If \(F_8\subseteq S\), form \(R_1=F_8+CF_8\subseteq F_9\cap S\). If \(R_1\) were invariant, its rank at least nine would give \(f_{10}\ge14>13\) by the paid grade-nine outgoing Hermite gain. It is not invariant, so \(\dim R_1\ge10\), and \(R_2=R_1+CR_1\subseteq F_{10}\cap S\) has rank at least eleven. This is impossible if \(\dim S=10\). If \(\dim S=11\), then \(R_2=S\) is invariant and the paid grade-ten outgoing gain gives \(f_{11}\ge16>15\). Here \(f_{11}\le15\) follows from the three-label \(E_{11}\)-rank twenty-one and the degree-five anchored scalar map; the grade-ten gain of five needs scalar test degree four and primitive input degree nine, both paid. Thus \(F_8\not\subseteq S\). Since \(F_8\) has rank nine and \(W_8\subseteq F_8\cap S\) has rank eight, (1) follows.

## 2. Exclude a two-dimensional forward invariant part

The [physical quadratic-defect census](../erk16-low-seed-silent-axis-saturation/README.md#3-the-genuinely-silent-quadratic-defect-at-seven-and-eight-zeros) gives \(\mathbf q\in V\). Hence \(1\le\dim V\le2\). Suppose \(\dim V=2\). If \(F_3=V\), the [five-head exclusion](../erk16-low-label-forward-three-invariant-hermite/README.md) already applies. Otherwise \(F_3\) has a nonzero quotient class, and two actual clock marks into the degree-two \(F_5/V\) trace show that it is the constant-generator line. Thus choose an actual cyclic \(\mathbf w\in F_3\).

For \(\mathbf v\in V\), the true product \(\mathbf v\odot\mathbf w\) belongs to \(F_8\), by the grade budget \(5+3=8\). Both factors are in the coordinate subalgebra \(S\). By (1) the product is in \(W_8\) and its trace has degree at most five. It vanishes off the at-most-two numerical clocks of \(V\); since \(W_{10}/V\) has at least eight nonzero clock components, the polynomial vanishes on at least six components. Thus \(\mathbf v\odot\mathbf w\in V\).

The space \(V\) is now invariant under both actual diagonal matrices \(C\) and \(\operatorname{diag}(\mathbf w)\). Construct a causal quotient \(\Phi\) by taking rightmost-pivot read covectors within their joint physical value blocks. Such a decomposition of \(V\) follows by polynomial interpolation in the two diagonal matrices. Let \(\lambda_i,g_i\) denote the quotient reads of \(\mathbf1,\mathbf w\). If a read has \(\mathbf w\)-value \(t_i\) on its block, then \(g_i=t_i\lambda_i\). The actual \(\mathbf w^{\odot2}\in F_6\) gives
\[
                             t_i^2\lambda_i=P(x_i)g_i,
                                         \qquad \deg P\le3 .
\]
On every head \(g_i\ne0\) this says \(g_i=\lambda_i P(x_i)\). Same-clock duplicate head rows can be reduced causally, making both \(g\) and \(\lambda\) zero on later duplicates. No relabeling or change of grade of the original \(\mathbf w\) is needed.

The causal section corrections lie in \(\Phi F_6\) because \(AV\subseteq F_6\). On the clean rows all \(\Phi F_7\) errors vanish, and the true unary advances of \(C^s\mathbf w\) for \(0\le s\le3\) are also in \(F_7\). Exactly as in the [cubic clean-stop theorem](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md#2-an-exact-scalar-identity-on-the-clean-rows), this gives the clean-only primitive identities for \(P(X)X^s\), \(0\le s\le3\). There are at least two distinct nonzero clean clocks with nonzero scalar read: original ordinary quadrature has at least eight numerical clocks with a live site and at most three clocks meet the support of \(U\); any live site outside those clocks is zero on \(V,\mathbf w\), and its individual read can be retained. The same factored primitive contradiction eliminates rank two.

## 3. The rank-one generator is genuinely in grade three

Now \(V=\mathbb R\mathbf q\) by the physical quadratic-defect census. Its actual nonzero entries lie on one numerical clock and are constant there on its support, because its square belongs to \(V\). The support consists of silent sites. The paid rank data, the coordinate algebra \(S\) and exact intersection (1), and the live offseed scalar clocks give all assumptions of the [tilted-line lemma](../erk16-seven-silent-grade-three-generator-repair/README.md#a-tilted-line-lemma). Therefore the cyclic generator \(\mathbf w\) can be chosen in the original \(F_3\). In particular the proof does not repeat the missing generator step from the historical seven-silent chronology. The same lemma shows that \(\mathbf w\) is constant on the true support of \(\mathbf q\).

## 4. Transfer the exact-six, collision, and seventh-head contradictions

At this point the established local chronology uses only the following facts, all earned above:

* \(V\) is a one-clock literal constant block of silent sites, and is contained in \(F_2\); the cyclic generator can be chosen in \(F_3\) and is constant on that block.
* The causal quotient can discard the earliest block coordinate and take the later differences from it, giving \(g=\lambda=0\) on those differences. At every individual head, the square of the actual generator in \(F_6\) gives \(g=P(x)\) for one polynomial \(P\) of degree at most four. Repeated heads at a clock have the same value and can be merged causally, retaining \(\lambda=1\) on the first and giving both \(g,\lambda=0\) on later difference reads.
* \(P\) is genuinely quartic, as a lower degree gives the two cubic clean stops. At least two distinct nonzero clean clocks are earned by actual live offseed sites. The scalar primitive and head advance grades are precisely those used in the previous local proofs.

The [exact-six and nonzero-pool argument](../erk16-seven-silent-exact-six-head-pools/README.md) then gives six heads before the first nonzero clean read. The [collision argument](../erk16-seven-silent-sixth-head-clean-collision/README.md) makes its clock equal to the sixth and requires that the seventh distinct head precede the next new clean clock. Finally the [top Newton plus clean residue contradiction](../erk16-three-label-seven-silent-complete/README.md) excludes that seventh head. None of these local arguments requires the number of silent stages once the displayed head and clean identities, and the genuine grade-three generator, have been earned.

This excludes exactly eight silent stages in the stated chart; combined with the repaired seven-silent theorem it forces at least nine. It does not yet exclude every real width-25 tableau.
