# Invisibility at grade four forces at least four silent clocks and persists through grade seven

Let a real strictly explicit 25-stage Runge–Kutta tableau satisfy the ordinary rooted order conditions through order sixteen. Let \(F_j,E_j\) denote the original pure and full spaces in grade \(j\), rooted size minus one. Assume \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), and three numerical labels on the original quadratic seed \(\mathbf d\). Put
\[
 \mathbf c\coloneqq A\mathbf1,\qquad C\coloneqq\operatorname{diag}(\mathbf c),\qquad
 \mathbf q\coloneqq2A\mathbf c-\mathbf c^{\odot2},\qquad
 U\coloneqq\operatorname{span}(\mathbf d,C\mathbf d,C^2\mathbf d).
\]
Suppose \(\mathbf b\odot\mathbf q\ne0\) and \(\mathbf b\odot F_4=U\). A *silent site* in this proof means an actual stage with \(b_i=0\).

**Theorem.** There are at least four distinct numerical labels on actual silent sites, hence at least four individually zero weights. If the original \(\mathbf q\)-support uses only the three seed labels, there are in fact at least seven distinct silent clocks. Moreover
\[
                       \mathbf b\odot F_5=\mathbf b\odot F_6
                                             =\mathbf b\odot F_7=U.           \tag{1}
\]
Thus the normalized head is invisible in all the weighted pure spaces through grade seven. These statements do not assert that the silent cases themselves are impossible.

## 1. Paid rank bounds for physically invariant pure subspaces

Use the [full-space counts](../erk16-width25-eighth-nine-three-quadratic-labels-full-trace/README.md) and [low-label cyclic theorem](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md). They give
\[
 \mathbf b\odot\mathbf q=\gamma\mathbf d,\ \gamma\ne0,\quad
 (f_5,f_6,f_7,f_8)=(5,6,7,9),\quad \dim E_9=19,\quad\dim E_{10}=20 .
\]
We will also use \(f_9\le11,\ f_{10}\le13\). For \(j=9,10\), scalar models on the actual stages have an anchored moment map given by evaluation at the original origin and the \(16-j\) scalar moments against \(1,\mathbf c,\ldots,\mathbf c^{\odot(15-j)}\) with output \(\mathbf b\). On polynomials of degree at most \(16-j\) this map is nonsingular: after a zero origin value factor out \(X\) and use positivity of the \(X\,dX\) Gram of the remaining polynomial. Order pays all those moments since \(2(16-j)-1\le15\). Pure columns in \(F_j\) kill the map. Thus the effective scalar contribution to one numerical \(E_j\) has rank at least \(17-j\), whether or not all higher scalar columns separate, and the stated upper bounds follow.

For a \(C\)-invariant subspace \(V\subseteq F_j\) with \(4\le j\le9\), the paid outgoing Hermite gain gives \(f_{j+1}\ge\dim V+\lfloor(j+1)/2\rfloor\). To justify the high grades without assuming full scalar separation, put \(r=\lfloor(j+1)/2\rfloor\). If fewer than \(r\) nonzero clock blocks fail to match the constant column on their respective fibre in \(V\), form the nodal hull \(P(X)=X\prod_{\text{failed nonzero }a}(X-a)\) of degree at most \(r\). Invariant numerical masking then gives \(P(\mathbf c)\in V\): at a good block use the matching column multiplied by the indicator polynomial for that block, and at a failed block or zero clock the value is zero. Pair \(P(\mathbf c)\) with the scalar \(P(X)/X\) tested against \(\mathbf b\). Pure order payment holds since \(r-1\le15-j\); ordinary scalar order pays the integral since \(2r-1\le15\). The strictly positive integral of \(X(P(X)/X)^2\) contradicts purity. Thus the [paid outgoing nodal theorem](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean) applies, using the **forward** physical order, base column \(\mathbf1\), genuine \(AV\subseteq F_{j+1}\), and [paid forward primitives](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) through input degree \(2r-1\). This proves the gain exactly at the grades used.

## 2. The actual forward quadratic defect forces the silent clock count

Let \(n\) denote the number of numerical labels of nonzero \(\mathbf q\)-entries. Since every physical seed site is live and has \(\mathbf q_i\ne0\), \(n\ge3\). If \(4\le n\le6\), the invariant span of the \(n\) separate clock parts of \(\mathbf q\) has dimension \(n\) and lies in \(F_{n+1}\) by clock interpolation. The paid outgoing gain would respectively require \(f_6\ge7,\ f_7\ge8,\ f_8\ge10\), impossible. Thus either \(n=3\) or \(n\ge7\). In the latter case every one of the at least four additional labels is on silent sites, since \(\mathbf b\odot\mathbf q=\gamma\mathbf d\).

Suppose \(n=3\). The original \(V_{\mathbf q}=\operatorname{span}(\mathbf q,C\mathbf q,C^2\mathbf q)\subseteq F_4\) is invariant and three-dimensional. If \(F_4=V_{\mathbf q}\), the [explicit forward calibration argument](../erk16-width25-eighth-nine-three-quadratic-labels-all-live-invisible-fourth/README.md#re-calibrate-in-increasing-physical-order) applies: its causal section needs only the actual three-label support, both unary advances in that same invariant span, and the actual three scalar primitive identities there. Those conditions are earned from \(F_4=V_{\mathbf q}\), irrespective of which \(b_i\) vanish; all-live was used in that earlier theorem only to earn \(F_4=V_{\mathbf q}\). The consequence of the argument is at most five scalar labels, impossible by the original moments. Therefore \(f_4=4\) (it is at most four by \(f_5=5\) and strict growth), and \(\mathbf b\odot F_4=U\) provides a nonzero column \(\mathbf g\) in its one-dimensional weighted kernel. Its physical support is entirely silent.

If \(\mathbf g\) is supported on \(m\le6\) distinct clocks, the invariant sum
\[
                     V_{\mathbf q}+\mathbf g\,\mathbb R[X]_{\le m-1}(\mathbf c)
\]
of rank \(3+m\) lies in \(F_{m+3}\). The sum is direct since multiplication by \(\mathbf b\) is injective on \(V_{\mathbf q}\) and kills the second term. For \(m=1,2,3,4,5,6\), respectively, the outgoing Hermite gain gives next pure ranks at least
\[
                              6,\quad8,\quad9,\quad11,\quad12,\quad14 .
\]
Each exceeds the earned upper bound \(5,6,7,9,11,13\) on the corresponding next grade. Hence \(\mathbf g\) occupies at least seven distinct silent clocks, proving this part of the theorem.

## 3. The weighted fifth space cannot see the head

Suppose \(\mathbf b\odot F_5\) is not contained in \(U\). From the actual cyclic flag \(L_4=U+\mathbf h\mathbb R[X]_{\le1}(\mathbf c)\), the paid pure product, and \(U=\mathbf b\odot F_4\), there is \(\mathbf v\in F_5\) with \(\mathbf b\odot\mathbf v=\mathbf h\odot P_1(\mathbf c)\) for a nonzero affine polynomial \(P_1\). The original marks \(C^j\mathbf v\), \(0\le j\le3\), lie in \(F_8\) and supply four independent directions modulo \(U\): the class of \(\mathbf h\) has at least seven distinct clock components modulo \(U\), so \(P_1\) times a polynomial of degree at most three cannot vanish on them unless that polynomial is zero. Together with \(U\) these imply \(\dim(\mathbf b\odot F_8)\ge7\), hence its original weighted kernel has rank at most two.

At a silent site \(g\) off the physical head, \(\mathbf d_g=0\) from \(\mathbf b\odot\mathbf q=\gamma\mathbf d\). Since \(E_8^\perp=L_6=U+\mathbf h\mathbb R[X]_{\le3}(\mathbf c)\), also \(\mathbf e_g\in E_8\). If \(g\ne o\), its scalar model is zero: all its ordinary moments are zero and the scalar model vanishes at the literal origin. The positive \(X\,dX\) Gram as in the terminal cardinal calculation gives zero uniquely. Thus every nonorigin silent offhead axis is in the weighted kernel of \(F_8\), so there are at most two such physical sites. Every silent site **on** the actual head has a clock at a root of \(P_1\), at most one numerical label. Including the literal origin, there would therefore be at most four distinct silent labels in all. Moreover at most three distinct silent labels could contribute nonzero actual \(\mathbf q\)-entries, because \(\mathbf q_o=0\) at the physical origin. These contradict the respective seven-silent-clock requirement when \(n=3\) and four additional ghost-only \(\mathbf q\)-labels when \(n\ge7\). Thus \(\mathbf b\odot F_5=U\).

Finally the actual single-rank forward steps \(F_6=F_5+CF_5,\ F_7=F_6+CF_6\) are earned in the cyclic proof. As \(C U\subseteq U\) and multiplication by \(C\) commutes with the output weight, they carry the conclusion to grades six and seven. This proves (1).

This is a written rank and zero-output restriction, not a new unconditional stage floor or an end-to-end Lean theorem.
