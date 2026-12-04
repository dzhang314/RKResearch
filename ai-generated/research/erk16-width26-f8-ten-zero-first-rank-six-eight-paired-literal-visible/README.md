# The paired literal rank-eight seventh space cannot use the extra ordinary row

Consider an original strictly explicit real order-sixteen width-26 tableau with \(f_8=10\), zero first reverse seed and \(\dim L_6=6\). Suppose its quadratic seed \(\mathbf d\) has eight numerical labels on sixteen actual physical sites, its terminal axis \(\mathbf e_t\) belongs to \(E_8\), and \(f_7=8\). Then
\[
                                  \mathbf b\odot F_7\subseteq D_6,
                                  \qquad D_j=\mathbf d\,\mathbb R[X]_{\le j-1}(\mathbf c).
\]
In particular the ordinary seventh-grade fit cannot use the original row outside \(D_6\). This leaves the invisible ordinary fit, and does not concern \(f_7=7\) or a nonliteral terminal axis.

The [offseed census](../erk16-width26-f8-ten-zero-first-rank-six-offseed-census/README.md) and the [eight-label seed-only exclusion](../erk16-width26-f8-ten-zero-first-rank-six-eight-seed-only/README.md) earn \(P=E_8^\perp=D_6+\mathbb R\mathbf h\) with an actual offseed component, \(\mathbf d\odot F_5\subseteq D_6\), and \(\mathbf b\odot F_6\subseteq D_6\). The eight original seed fibres are opposite signed pairs. Here \(\mathbf c=A\mathbf1,\ C=\operatorname{diag}(\mathbf c)\), and rooted grade is size minus one. We use \(D_5=L_5,D_6=L_6\), so \(N D_5\subseteq D_6\) for \(N=A^\mathsf T\); the actual reverse monomial credits through degree six are also in \(D_6\).

## 1. The literal cardinal fixes the original ordinary grid

Use the [paired carrier conclusion](../erk16-width26-f8-ten-zero-first-rank-six-clean/README.md#3-an-invariant-carrier-of-rank-at-most-eight-is-impossible-at-n8), whose fits are now supplied. There is an actual rank-nine invariant carrier \(G\) consisting of the silent offseed axes and the uniform indicators of the ordinary pooled-dead seed fibres, with the literal origin excluded as appropriate. The true mark sequence \(W_5=F_5,\ W_{i+1}=W_i+C W_i\) through \(i=8\) has ranks \(5,6,7,8,9\); \(F_6=W_6\), \(W_8=G\cap F_8\) and \(W_9=G\). If \(r\) counts ordinary pooled-living seed fibres and \(z,\ell\) count silent and living offseed sites, then the equality \(\dim G=9\) in the physical census gives \(z=r+1\), \(\ell+r=9\), with no anchor loss from the carrier. In particular the actual origin is neither silent offseed nor in a pooled-dead seed fibre.

There are exactly nine original ordinary living sources (a pooled-living seed pair or an individually live offseed row) and they are all at distinct numerical clocks. If a collision reduced the number of ordinary surviving distinct pools below eight, the square-of-the-hull test would fail. If exactly eight survived, the living literal terminal at \(1\) must still survive, since cancellation at that merged clock would consume at least two sources and leave at most seven. The endpoint-squared-hull test then also fails. This proves the distinctness and in particular makes the original origin the living source at numerical \(0\).

Choose an actual \(\mathbf w\in F_7\setminus G\); such a direction exists since \(W_7\subseteq G\cap F_7\) has rank seven, and \(F_7\subseteq G\) of rank eight would, if noninvariant, mark-fill \(G\subseteq F_8\), contrary to its rank-eight intersection; if invariant it would gain four into \(F_8\), also impossible. The signed \(\mathbf d\)-pools of \(\mathbf w\) cannot all vanish. Otherwise \(\mathbf w\) is uniform on the opposite signed pairs. The true \(\mathbf b\)-weighted row then has pools only on the nine original living source clocks, and annihilates all scalar powers through eight by \(1+7+8=16\). Interpolation kills all its pools. The uniform value at each ordinary pooled-living seed fibre is thus zero, as are its pointwise values at all live offseed rows. Anchoring would put \(\mathbf w\) in \(G\), contradiction.

Write \(\boldsymbol\mu\) for these eight nonzero-pattern signed pools (at least one is nonzero). The original order budget \(3+7+6=16\) gives their scalar moments through degree six. Thus all eight entries are nonzero by interpolation, and their moment of degree seven is nonzero. In particular the two true directions \(\mathbf w,C\mathbf w\) have independent signed pool profiles modulo \(G\), so
\[
                         F_8=W_8+\operatorname{span}(\mathbf w,C\mathbf w).
\]
Let \(L_8\) be the shifted Legendre polynomial normalized at \(1\), and put
\[
                 \mathbf u=\mathbf e_t-
                      b_t\,\mathbf c\odot L_8'(\mathbf c).
\]
It is in \(F_8\): both terms are in \(E_8\), and the anchor and scalar tests through degree seven vanish. For the latter, integration by parts and orthogonality of \(L_8\) give \(\int_0^1 X L_8'(X)R(X)\,dX=R(1)\) for \(\deg R\le7\), and this is a paid scalar quadrature test. Signed \(\mathbf d\)-pools of \(\mathbf u\) are all zero (its seed values are uniform and \(d_t=0\)); hence \(\mathbf u\in W_8\subset G\). Its terminal coordinate is zero, so \(72b_t=1\). Its values at all other nine-source living clocks must also be zero, either individually offseed or throughout a living seed pair, so those eight clocks are exactly the roots of \(X L_8'(X)\). Thus the actual ordinary living sources are on the fixed nine-point Lobatto grid, with the actual origin at \(0\) and last offseed terminal at \(1\).

## 2. A visible ordinary extra forces at most two living seed fibres

Suppose \(\mathbf b\odot F_7\not\subset D_6\). Since \(\mathbf b\odot F_6\subset D_6\) and \(F_7=W_7+\mathbb R\mathbf w\), take the original extra row to be \(\mathbf h=\mathbf b\odot\mathbf w\). It is in \(P\setminus D_6\), and has actual offseed support. It vanishes at every silent offseed site. Also \(W_8\) is precisely the kernel of \(\mathbf h^\mathsf T\) on \(G\), by the annihilator \(P\) and the fact that \(G\) already kills \(D_6\), the ordinary scalar probes, and the pure anchor.

Let \(U_0\) be the largest clock-invariant subspace of \(F_5\). The [one-mark filtration](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md#2-a-single-cyclic-span-with-a-bounded-invariant-part) gives a single cyclic string modulo \(U_0\) under \(C\), up to \(G=W_9\). On this quotient the functional \(\mathbf h^\mathsf T\) annihilates the first \(\dim(G/U_0)-1\) consecutive marks (they are in \(W_8\)) but is nonzero on the whole \(G\). Hence it is nonzero on every numerical clock component of that cyclic quotient, by interpolation. Thus \(U_0\) is the entire invariant kernel of \(\mathbf h^\mathsf T\) in \(G\), meaning the vectors whose every clock mark is killed by that row. Every silent offseed axis is in \(U_0\), since \(\mathbf h\) vanishes there. Conversely an invariant subspace of \(F_5\) cannot contain any vector with nonzero seed trace: separating an individual clock block by its polynomial projector leaves a seed polynomial of degree at most five supported on one of eight distinct labels, forcing zero. Thus \(U_0\) is exactly the \(z=r+1\) silent offseed axes. The original paid gain three from this invariant room inside \(F_5\), with \(F_6\) of rank six, gives \(z\le3\), so \(r\le2\).

In particular \(F_5\) has uniform seed trace rank \(q=5-z=4-r\). Its actual first clock mark gives the \(F_6\) trace rank \(q+1\) (the same \(z\) silent kernel, and \(F_6=W_6\)). Thus the \(F_5\) trace space is \(J\mathbb R[X]_{\le q-1}\) for one monic \(J\) of degree at most \(6-q=r+2\), by the polynomial one-mark filtration. For \(Q=J\), its ordinary seed fit is \(b_i J(c_i)=d_i P_0(c_i)\), and \(J\) and \(P_0\) vanish at each of the \(r\) living seed clocks, since \(\mathbf d\) has zero signed pool there, the genuine ordinary fit is in \(D_6\), and the ordinary pool is nonzero. The \(F_5\) ordinary fit degree can be taken at most four, by comparing after the actual \(C\)-mark into \(F_6\) whose ordinary fit is still in \(D_6\). The consecutive lifts for \(JX^j\), \(0\le j\le q-1\), thus have fits \(X^j P_0\) by polynomial equality on eight distinct seed labels, and \(\deg P_0\le5-q\).

In fact
\[
                                      \deg P_0\le4-q=r .
\]
The actual \(W_8\) has seed trace \(J\mathbb R[X]_{\le q+2}\), by its three marks from \(F_5\); it is contained in \(G\), so has no individually live offseed entries. Evaluate \(\mathbf h^\mathsf T\) on a \(W_8\) realization of \(J X^{q+2}\): its silent offseed contribution is zero. At a pooled-dead seed pair the ratios \(b_i/d_i\) are equal, because both pools cancel and \(d_i\ne0\), hence its pooled \(\mathbf h=\mathbf b\odot\mathbf w\) multiplied by \(J\) equals \(P_0\) times the signed pool \(\mu\) of \(\mathbf w\). At living seed labels both \(J\) and \(P_0\) vanish. Thus the pairing is the signed scalar \(\boldsymbol\mu\)-moment of \(P_0 X^{q+2}\), and is zero by \(\mathbf h\in E_8^\perp\). If \(\deg P_0=5-q\), its top term of degree seven has nonzero moment and all lower terms vanish, a contradiction. This proves the extra degree saving.

## 3. The original first and penultimate offseed ports

Let \(a\) be the first positive live offseed clock in physical time. It is internal to \((0,1)\) because there are \(\ell=9-r\ge7\) distinct live offseed clocks and the actual terminal \(1\) is last. For any \(Q=Jp\) in the \(F_5\) trace space, its seed contribution into each live offseed row vanishes: the actual \(A\)-advance of its realizing \(F_5\) vector is in \(F_6\), and all its silent offseed inputs can be subtracted using the individually silent axes already in \(F_5\). All \(F_6\) values at live offseed rows vanish by the clean ordinary fit. Thus the genuine forward primitive (degree of \(Q\) at most five) gives
\[
                                   \int_0^a J(X)p(X)\,dX=0
\]
whenever \(p\in\mathbb R[X]_{\le q-1}\) and, if the origin is live offseed, \(p(0)=0\). That condition just removes the only possible earlier live offseed coordinate.

Let \(y\) be the clock of the penultimate physically live offseed row. It too is proper and distinct from \(a\), since at least five live offseed nodes are proper. For any \(p\) of degree at most two with \(p(1)=0\), the actual reflected equation for \(Jp\) (degree at most six for \(r\le2\)) at its column gives
\[
                                   \int_y^1 J(X)p(X)\,dX=0 .
\]
Indeed all degree-at-most-six reflected scalar credits are in \(D_6\), hence zero at every offseed coordinate. The seed contribution computed from \(b_i J(c_i)p(c_i)=d_iP_0(c_i)p(c_i)\) is a component of \(N D_5\) by the improved degree \(\deg P_0\le2\), so also zero there. The only later live offseed contribution is the literal terminal; \(p(1)=0\) kills it. These are actual ports on original physical rows and columns, not tests on a merged tableau.

If \(r=0\), then \(q=4,\deg J\le2\) and the origin is offseed. The left tests \(p=X,X^2,X^3\) would make \(J\) orthogonal through degree two to the positive weight \(X\) on \((0,a)\), impossible. If \(r=1\) and the origin is a living seed, \(q=3,\deg J\le3\) and \(J(0)=0\). The left tests \(1,X,X^2\) similarly make \(J/X\) orthogonal through degree two for the weight \(X\) on \((0,a)\), impossible.

In the other cases let the known living seed roots be the factors of a monic \(L\) (one proper root for \(r=1\) with offseed origin; \(0\) and one proper root for \(r=2\) with seed origin; two proper roots for \(r=2\) with offseed origin). Then \(J=L R\), where \(\deg R\le2\). At \(r=1\) offseed-origin, the left \(X,X^2\) and right \(1-X,X(1-X)\) give four homogeneous rows on the three coefficients of \(R\). At \(r=2\) seed-origin, the left \(1,X\) and right \(1-X\) give three. At \(r=2\) offseed-origin, the left \(X\) and right \(1-X,X(1-X)\) give three; the last right test is paid by the improved fit degree. The attached exact outward-dyadic verifier checks full rank of those three coefficient columns for all respective choices of distinct proper \(a,y\) and the prescribed proper living seed roots in the fixed Lobatto grid. The counts are \(210,210,420\), with no failures. Thus \(R=0\), contrary to the nonzero monic \(J\).

This closes the ordinary-visible case under the stated literal-axis and rank-eight hypotheses. No new unconditional width bound or standalone Lean proof is asserted.
