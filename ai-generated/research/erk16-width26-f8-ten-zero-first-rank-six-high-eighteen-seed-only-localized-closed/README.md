# The upper localized eighteen-seed Lobatto case is impossible

Consider the original real order-sixteen strictly explicit 26-stage chart with \(f_8=10\), zero first reverse seed, actual \(\dim L_6=6\), at least fifteen distinct numerical quadratic seed labels on eighteen physical sites, and seed-supported \(P=E_8^\perp\). In the [upper capacity still left by the saturation proof](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-saturation/README.md#5-the-live-origin-and-seed-origin-upper-capacity), \(q=2\), there are five distinct living offseed clocks including the literal origin and terminal, and \(J\) is their quartic complement in the fixed nine-point Lobatto hull. The three silent offseed axes span \(S\); its true seed-zero \(F_5\) subspace \(K\) has rank two and is invariant under \(C\). There is a true \(\mathbf u\in F_4\) with uniform seed trace \(J\). We use those original facts, not the existence of a particular \(f_6,f_7\) rank or the late placement of the localized seed block.

## 1. All five original living offseed rows are quiet even at grade eight

Write \(L\) for their indices and put \(\mathbf f=J(\mathbf c)-\mathbf u\). This is in \(E_4\), is seed-zero, and at each site \(i\in L\) has value \(J(c_i)\), since genuine \(F_7\) reads vanish there by seed-supported \(P\). Let \(\mathbf v\in F_8\) be arbitrary. The genuine product budget \(\mathbf b\odot F_8\subset E_7^\perp\) allows pairing with \(\mathbf f,C\mathbf f,C^2\mathbf f,C^3\mathbf f\in E_7\), giving
\[
                     \sum_{i\in L} b_i v_iJ(c_i)c_i^j=0
                                  \qquad(0\le j\le3).
\tag{1}
\]
There is no contribution on seed because \(\mathbf f\) vanishes there, or on silent offseed axes because \(b_i=0\). The term at the literal origin is zero because every genuine pure vector has value zero at that physical row. The remaining four clocks are distinct, so Vandermonde interpolation in (1) makes each product \(b_i v_iJ(c_i)\) zero individually. These are individually living sites, and \(J\) and their hull have disjoint roots because their product is the fixed simple Lobatto hull. Therefore \(v_i=0\) at every original living offseed site. This earns the missing degree-seven left primitive without assuming a reflected quiet row.

## 2. The three genuine stopped moments lie on one geometric progression

Let \(a\) be the first physically nonzero living offseed clock. It is a proper Lobatto node because the literal living zero origin is earlier and the unique unit is terminal. All earlier living offseed inputs have clock zero. Let \(\mathbf s\in S\) be the silent-offseed restriction of \(\mathbf f\), extended by zero. The \(A\)-read at the original row \(a\) annihilates \(K\), since \(AK\subset F_6\) is quiet there. The clock action on the one-dimensional quotient \(S/K\) is multiplication by one real scalar \(\zeta\).

For \(j=1,2,3\), take the scalar input \(X^jJ\), of degree at most seven, and the actual pure lift \(C^j\mathbf u\in F_{4+j}\). Its \(A\)-advance and the genuine discrepancy between \(A\) on the scalar input and its forward primitive are both in \(F_8\), hence vanish at \(a\). Subtract the lift from the scalar input. It vanishes on seed, and its only earlier possible living offseed input, the literal origin, is masked by \(X^j\). Only \(C^j\mathbf s\) remains. Consequently for the same real scalar \(\eta\) one has
\[
                         I_j\coloneqq \int_0^a X^jJ(X)\,dX
                                  =\eta\zeta^j,\qquad j=1,2,3 .
\tag{2}
\]
This pays \(I_1I_3-I_2^2=0\) with no division by \(\eta,\zeta\), by a primitive, or by a signed weight.

## 3. The fixed-grid check

The proper fixed Lobatto clocks are the seven roots of the degree-seven monic polynomial \(p_7\) orthogonal for \(X(1-X)\) on \([0,1]\). The replay verifies its rational moments and the seven distinct roots at the prime 1033. For each choice of four proper roots forming \(J\) and each of the three other proper roots \(a\), the exact residue of \(I_1I_3-I_2^2\) is nonzero. There are \(35\cdot3=105\) such checks. All denominators are units at 1033, and the monic characteristic-zero roots reduce bijectively to the seven distinct residues in their splitting field. Thus no characteristic-zero choice can have zero determinant. This contradicts (2) and excludes the stated upper capacity.

Combined with the [lower-capacity quintic exclusion](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-quintic-closed/README.md) and the previous [lower-capacity quartic exclusion](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-quartic/README.md), all high-label seed-only eighteen-site cases are gone. The resulting physical cap in this original rank-six seed-only slice is at most seventeen seed sites. No higher global stage bound or end-to-end Lean theorem is asserted.