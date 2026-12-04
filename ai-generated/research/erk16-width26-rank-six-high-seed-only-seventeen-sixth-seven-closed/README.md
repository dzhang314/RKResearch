# Seventh rank eight and sixth rank seven are impossible at the high seed-only seventeen-site midpoint

In the original real strictly explicit width-26, order-sixteen, zero-first reverse seed chart with actual \(\dim L_6=6\), \(f_8=10\), at least fifteen numerical quadratic seed labels on seventeen physical seed sites, and seed-supported \(P=E_8^\perp\), the ranks \((f_6,f_7)=(7,8)\) are impossible. The [rank-nine \(P+CP\) chart](../erk16-width26-f8-ten-zero-first-rank-six-high-seed-only-seventeen-rank-nine-closed/README.md) was already excluded; for rank eight, the [fixed alternative](../erk16-rank-one-eighth-fixed-branch-closed/README.md) is excluded. In the generic alternative the [four-site refinement](../erk16-rank-one-eighth-four-sites-offseed-origin/README.md) leaves exactly four nonzero live offseed sites and the literal offseed origin. The [degree-seven/eight exclusions and partner theorem](../erk16-rank-one-generic-four-sites-seven-eight-closed/README.md) leave only degree nine, with its actual monic complementary quintic \(M\), real \(F_5\) lift, ordinary \(\mathbf d\)-partner of degree at most three, and genuine stops
\[
                        \int_0^a XM=0,\qquad
                        \int_b^1(1-X)M=0,
\tag{1}
\]
where \(a,b\) are the first and last physical proper live offseed stages. There are exactly four physical silent non-origin offseed axes, all in \(F_6\), throughout this surviving chart. We close both possible statuses of the literal offseed zero origin. Together with the previously proved [\(f_6\le7\)](../erk16-width26-f8-ten-zero-first-rank-six-high-seed-only-seventeen-rank-eight-sixth-eight-closed/README.md), [\(f_7\le8\)](../erk16-width26-f8-ten-zero-first-rank-six-high-seed-only-seventeen-ninth-closed/README.md), and the paid strict pure growth from \(f_5\ge5\), the whole high seed-only seventeen-site chart, if present, must have \(f_6=6,\ f_7\in\{7,8\}\). No unconditional stage floor follows.

## 1. Literal silent origin: fixed-weight right-Radau pencil

The true generic kernel hull \(G\) has degree nine and satisfies \(\int_0^1 X G R=0\) through \(\deg R\le5\). The actual offseed origin has exact quotient weight \(b_0=\int G/G(0)\), with \(G(0)\ne0\). If this origin is silent, \(\int G=0\), so \(G/(X-1)\) is monic degree eight orthogonal through degree six for weight \(1-X\). Let \(q_7,q_8\) be consecutive monic polynomials for that weight; \(G/(X-1)=q_8+\tau q_7\). At the actual first root \(a\ne0,1\), coprimality gives \(q_7(a)\ne0\) and \(\tau=-q_8(a)/q_7(a)\).

The complementary \(M\) selects five of the seven root positions of
\[
                K_a(X)=
                    \frac{q_7(a)q_8(X)-q_8(a)q_7(X)}{X-a}.
\]
Its leading coefficient \(D(a)\) is nonzero. The remaining two positions are the other two proper live roots, one being the actual last \(b\). They are distinct and neither is \(1\), by genuine simple live roots. The replay calculates the exact normalized first-left norm over the 21 selections with the fifth exterior compound of the \(D\)-scaled companion of \(K_a\): the coefficient matrices of \(\bigwedge^5(I+t DT)\) have simultaneous diagonals \(D^i e_i\) on the selections after triangularization, valid also at repeated complementary roots. Its determinant has degree 840 and after exact division by the 90th power of the primitive \(D\) leaves degree 210. This division does not remove a true candidate.

The right check uses two successive synthetic quotients and two successive resultants, as in the degree-eight replay. Denote the two unselected roots by \(B,C\); on a candidate the first quotient by \(X-B\) vanishes at \(C\), and the twice-deflated polynomial is \(D(a)M\). The normalized \((1-X)\)-primitive from \(B\) to \(1\) is polynomial after dividing by \((1-B)^2\), a genuine nonzero factor. Eliminating \(C\) using the first quotient and \(B\) using \(K_a(B)\) gives the exact necessary right projection. The degree-749 residue of that projection at prime 65521 is coprime with the exact cleared left polynomial's degree-210 residue. Retention of the full left degree suffices for transfer; all rational denominators in the right construction are units there. Thus the actual stops (1) are incompatible with a silent literal origin.

## 2. Literal living origin: transfer of the precise quintic mask

Now let the physical living offseed order be \(0,a,c,b,1\), where \(a,c,b\) are distinct nonzero proper clocks, not assumed sorted numerically. Let \(H=XH_*\) be their five-node hull. The signed \(P_3\) fit and order-sixteen scalar moments give, for \(\deg R\le10\),
\[
                    \sum_{i\ {\rm offseed,\ live}}b_i M(c_i)R(c_i)
                                  =\int_0^1 MR .
\tag{2}
\]
Indeed every seed contribution is a signed \(\mathbf d\) moment of degree at most thirteen, and the ordinary degree is at most fifteen. The hull for the earlier exact quintic calculation is \(MH/[X(X-1)]=G/(X-1)\); it is monic degree eight orthogonal through five for \(X(1-X)\) because \(G\) is orthogonal through five for \(X\). Neither (2) nor this orthogonality requires separate support or sign assumptions about the individual seed weights.

To verify the additional mask, take the actual \(F_5\) lift \(\mathbf u\) of \(M\). The vector \(M(\mathbf c)-\mathbf u\) is a true seed-zero \(E_5\) vector, and its first two \(C\)-marks belong to \(E_7\). Its values at living offseed stages are \(M(c_i)\), since \(F_7\) is quiet there. For any scalar polynomial \(R\) of degree at most two, put
\[
       e_R(i)=\sum_{\substack{k<i\\{\rm offseed,\ live}}}
                         a_{ik}M(c_k)R(c_k)
                                      -\int_0^{c_i}M R .
\]
This is the restriction of a true \(F_8\) error: its true pure lift uses \(R(C)\mathbf u\in F_7\), the scalar input degree is at most seven, and subtracting the residual silent offseed inputs is legitimate because the actual silent axes are in \(F_6\) and their \(A\)-images vanish at living offseed through \(F_7\). For \(\deg R\le1\) the error vanishes at those living stages by the corresponding genuine \(F_7\) budget. The literal origin is living here, so there is no additional silently omitted zero-axis term.

Pair the actual weighted error with the seed-zero \(E_5,E_6,E_7\) inputs just described. It follows from \(\mathbf b\odot F_8\subset E_7^\perp\) that
\[
                    \sum_i b_i M(c_i)e_R(i)c_i^j=0,\qquad j=0,1,2 .
\]
For five distinct live labels, Lagrange interpolation gives the null vectors of these three moment tests as \((u+v c_i)/H'(c_i)\). The origin value is zero, hence
\[
             B_i e_R(i)=\lambda_R c_i,\qquad
             B_i=b_i M(c_i)H'(c_i)
                 =\int_0^1 \frac{M(X)H(X)}{X-c_i}\,dX.
\]
The last equality is an actual use of (2). At \(a\), use \(R=X^2\), and at \(c\), use \(R=X(X-a)\). Their respective genuine earlier living inputs are all masked, and the two \(\lambda_R\) agree because the masks differ by a degree-one polynomial whose error is zero. This proves the actual third port
\[
             \frac{B_a}{a}\int_0^a X^2M
                     =\frac{B_c}{c}\int_0^c X(X-a)M.
\tag{3}
\]
Here the denominators are the actual nonzero clocks; there is no division by a signed mass or a complementary root value.

Thus (1)–(3), the literal endpoint guards, the degree-eight monic hull \(MH/[X(X-1)]\), and its six weighted scalar moments match precisely the **live-origin scalar** calculation in the [quintic mask exclusion](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-quintic-closed/README.md#3-an-exact-elimination-from-4-and-8). Its [singular Jacobi computation](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-invisible-jacobi-pivot/README.md) uses the stopped pair and these hull moments alone. Its nonsingular exact eliminator uses only those same stops and (3); the degree bounds and characteristic-zero nuisance removal do not use any original \(P\) offseed component. This is a transfer of the scalar calculation, not of an earlier physical support conclusion. Its six singular checks and the exact rational/modular nonsingular replay are pinned here. The latter achieves residue degrees \(4500,4170,13260\) and gcd exactly \(p_7^{120}\), with that entire removed factor already proved in characteristic zero at the cited pin. Hence there is no live-origin candidate either.

These are scoped exact exclusions at the stated original ranks. The \(f_6=6\) pure-rank shapes and the other support counts are not settled here, and there is no new overall real stage bound or independent Lean theorem.