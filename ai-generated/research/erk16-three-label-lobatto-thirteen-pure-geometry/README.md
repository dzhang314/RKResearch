# Pure-space geometry on the thirteen-coordinate Lobatto face

In the [original ERK16 three-label Lobatto residual](../erk16-three-label-exact-lobatto-residual/README.md), suppose the coordinate algebra \(S\) of silent axes and active seed-fibre indicators has dimension \(z+r=13\). Then all three physical seed fibres are pairs, and every nonorigin physical seed site is live. Outside \(S\), the only repeated numerical clocks are those of the inactive seed fibres, each occurring twice. The original pure space has \(f_{12}=18\), and its constraints are explicit below. These are necessary properties, not an exclusion of this face.

## 1. The original clock spans must advance to \(S\)

Put \(R_0=F_8\) and \(R_{j+1}=R_j+CR_j\), so \(R_j\subseteq S\cap F_{8+j}\). The true outgoing bounds of five and the anchored caps \(f_{10}\le13,\ f_{11}\le15\) show that \(R_1\) and \(R_2\) cannot be invariant. The first two ranks are at least ten and eleven. If the second had rank at least twelve, its further advance would give \(S\subseteq F_{11}\). This is impossible: \(S\) has rank thirteen and the six-dimensional outgoing Hermite gain from \(S\subseteq F_{11}\) would force \(f_{12}\ge19>18\). This gain is fully paid: there are eight distinct nonzero live outside Lobatto clocks, and at each \(S\) fails to match the constant at the outside site. The genuine scalar primitive input degree is at most eleven and its defect lies in \(F_{12}\). The upper bound \(f_{12}\le18\) comes from the [true \(E_{12}\)-rank twenty-three](../erk16-width25-eighth-nine-three-quadratic-labels-full-trace/README.md) and the degree-four anchored scalar map.

Thus \(R_1,R_2,R_3\) have ranks ten, eleven, twelve. We next show \(R_3\) cannot be invariant. Otherwise the nonzero restriction of the actual \(\mathbf h\in L_3=E_{11}^\perp\) to \(S\), which kills \(R_3\), would be supported at a single numerical clock as a functional on \(S\): the annihilator of an invariant codimension-one subspace of \(S\) is a clock eigenline. Its restriction is indeed nonzero by the same duplicate argument below, which also covers the case of zero restriction.

The [paid reverse cyclic theorem](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md) gives at least four numerical clocks outside the seed labels with nonzero actual \(\mathbf h\)-entries. If the restriction to \(S\) is supported at just one clock, all numeric \(\mathbf h\)-pools are zero by Vandermonde: there are at most ten labels with a nonzero pooled contribution (nine outside Lobatto labels plus this clock), and \(\mathbf h\perp E_{11}\). At a nonseed clock, an \(S\)-contribution consists only of its silent axes, so any nonzero nonseed \(\mathbf h\)-clock must either equal that single possible restriction clock of \(S\) or be a duplicated **outside** Lobatto label. The number of duplicated outside labels is at most
\[
                    25-z-m_{\rm act}-9
                              =3+r-m_{\rm act}\le3-r .
\tag{1}
\]
For \(r\ge1\) this leaves at most three nonseed \(\mathbf h\)-clocks even with the possible additional restriction clock, a contradiction. For \(r=0\) the three possible duplicate slots would all have to use nonseed labels. But then \(S\) is entirely nonorigin silent axes, and all such axes except at the one possible restriction clock belong to \(R_3\subseteq E_{11}\) by its exact codimension. No physical seed site can have its coordinate axis in \(E_{11}\) because \(\mathbf d\) annihilates \(E_{11}\). Consequently at least two entire seed fibres are outside \(S\), each giving a duplicated outside **seed** clock, a contradiction. The same duplicate argument is stronger if the restriction of \(\mathbf h\) to \(S\) is zero.

Therefore \(R_3\) is noninvariant, and
\[
                               R_4=S\subseteq F_{12}.
\tag{2}
\]
Since \(\mathbf d\in E_{12}^\perp\), (2) prohibits any nonorigin silent seed axis, and the literal origin is outside \(S\) in any event. Every inactive seed fibre therefore uses its physical sites outside \(S\) and consumes at least one duplicate slot in (1). There are \(3-r\) such fibres. Thus equality holds in (1), all active seed fibres use exactly two physical sites, all inactive fibres are pairs, and every duplicate outside label is one of the inactive seed clocks occurring twice. In particular all outside nonseed Lobatto clocks occur at exactly one physical coordinate. The origin is not declared live in the rank cases in which it could be an inactive seed site.

## 2. Exact eighth and twelfth pure spaces

The restriction \(\mathbf h|_S\) has at least four nonzero numerical clock components. Otherwise its pooled support together with the outside Lobatto grid would have at most twelve labels, so again the \(\mathbf h\)-pools would all be zero by its actual scalar moments through degree eleven. At nonseed labels every outside clock is physically unique, and any nonzero \(\mathbf h\)-site there would have to share one of the at-most-three \(S\)-restriction clocks to cancel. Nonseed \(\mathbf h\)-sites in \(S\) also occur only on those clocks. This contradicts the four actual nonseed-clock components of \(\mathbf h\).

The reverse \(U\) restricts to zero on \(S\), since no silent axis is on a seed and the active seed indicators pair to zero with their signed rows. The actual \(E_8^\perp=L_6=U+\mathbf h\mathbb R[Y]_{\le3}\) therefore gives four independent linear conditions on \(S\), from \(\mathbf h|_S,C\mathbf h|_S,\ldots,C^3\mathbf h|_S\). Their common kernel has dimension nine; thus it is exactly \(F_8\). More generally the original ranks give
\[
       R_j=\{\mathbf v\in S:\mathbf h^\mathsf T C^\ell\mathbf v=0
                                    \ (0\le\ell\le3-j)\},
                           \qquad 0\le j\le3.
\tag{3}
\]

To get \(f_{12}\), use the [actual causal Hermite family](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) in its [finite-payment form](../../lean/RKCert/ReviewedNative/ERK8PaidNodalGain.lean) on invariant \(S\), with six failed nonzero clocks, which the outside Lobatto sites supply. In this family the chosen prefix lift \(q\mapsto B_q\in S\) is linear, and the six-dimensional test family
\[
                       D_q=I(P_q)(\mathbf c)-A P_q(\mathbf c)+A B_q
\]
is independent modulo \(S\) (only \(q=0\) has \(D_q\in S\)). It uses polynomial input degrees at most eleven. Restrict \(q\) by the one linear condition \(B_q\in R_3\), a hyperplane of \(S\). At least five dimensions remain, \(A B_q\in F_{12}\) because \(R_3\subseteq F_{11}\), and the scalar primitive discrepancies are also in \(F_{12}\) at the actual grade. Adding \(S\subset F_{12}\) gives \(f_{12}\ge13+5=18\). The anchored upper bound is eighteen, so this is equality.

The [full \(E_{12}\) trace](../erk16-width25-eighth-nine-three-quadratic-labels-full-trace/README.md) gives \(E_{12}^\perp=\operatorname{span}(\mathbf d,Y\mathbf d)\). The four ordinary scalar moments of a pure vector and its literal origin coordinate distinguish five independent directions in \(E_{12}\) (the degree-four anchored scalar map). Therefore
\[
 F_{12}=
 \left\{\mathbf v:
 \begin{array}{l}
 \mathbf d^\mathsf T\mathbf v=(Y\mathbf d)^\mathsf T\mathbf v=0,\qquad v_o=0,\\
 \mathbf b^\mathsf T C^j\mathbf v=0 \quad(0\le j\le3)
 \end{array}
 \right\}.
\tag{4}
\]
This characterizes the actual pure space, rather than asserting that any particular causal support pattern of the seven linear constraints is feasible.
