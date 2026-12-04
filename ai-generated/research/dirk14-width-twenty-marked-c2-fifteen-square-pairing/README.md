# A genuine square pairing removes an adjoint numerator degree at the marked fifteen-row equality

**Necessary conditions.** Take the actual real ordinary order-14 width-twenty rank \((e_6,e_7,e_{11})=(12,14,20)\) with terminal mark \(\mathbf e_s\in E_7\). Assume exactly fifteen physical rows lie in the support of \(M_7^0\), and that \(F_4\) has a nonzero moving direction modulo the two-coordinate pure invariant core \(U\). Use the genuine pure head \(w\), fixed degree-five \(P=D/(x-a)\), nonzero affine \(L\) with \(w_iL(c_i)=-P(c_i)\) on those rows, and the actual reverse invariant core \(U_r\) of dimension \(k\le4\).

If no live clock is a root of \(L\), **for every \(k\)** the original signed spaces and weight multiplication satisfy
\[
        M_j\subset U_r+\eta L\mathcal P_{j-2-k}(c)\ (j=3,4,5),
     \qquad bw\in U_r+\eta L\mathcal P_{2-k}(c).
\]
In particular \(e_8\ge16\). If \(k\le2\) this also gives \(e_9\ge17,e_{10}\ge18\). For \(k\ge3\) all original numerical pools are the fixed Lobatto pools.

For the actual live-pole geometry, this packet treats \(k=0\). The same rank improvements hold, and precisely one of the two live pole rows has nonzero ordinary weight. That weight is its fixed positive Lobatto weight, on the row with \(w=0\); it occurs after the weighted clean row \(a\). The other pole row has zero ordinary weight and nonzero \(w\). Both literal pole axes belong to \(E_8\). The live-pole cases with \(k>0\) are not covered here.

Use the [marked ingress](../dirk14-width-twenty-marked-c2-core-coupling-lobatto/README.md) and the [cardinal rigidity](../dirk14-width-twenty-marked-c2-fifteen-clean-cardinal-rigidity/README.md). As usual a negative-degree polynomial space is zero. Since actual \(F_4\subset U+\mathbb Rw\) has a nonzero moving image, there is \(g\in F_4\) whose restriction to \(R\) equals \(w\), after rescaling its coefficient. There is no assertion that the chosen representative \(w\) itself belongs to \(F_4\). The squared vector \(g^{\odot2}\) has grade eight, and \(g^{\odot3}\) has grade twelve. These are genuine products of pure vectors, not surrogate polynomial profiles. Original \(b\) is zero on \(U\)'s two axes, and \(g,w\) are both zero on the weighted clean/terminal rows. Their weighted powers therefore agree on the whole tableau.

## 1. No live pole: exact grouped signed measures for all invariant ranks

All true profiles through \(E_7\) on \(R\) are functions of the numerical clock in this case: \(w=-P/L\), and the pure core is off \(R\). On each group of equal live clocks the sum-zero covectors are exactly its local invariant annihilator. Since \(M_6\subset M_7^0\) is supported on \(R\), the direct sum of those group differences is \(U_r\). Thus the number of distinct live clocks is \(n=15-k\), and we may take the genuine reverse head \(\eta\) orthogonal to the difference subspaces.

The physical restriction \(E_6|_R\) has rank eight (the four independent nonterminal clean axes in the projected grade-six kernel and no terminal axis in \(E_6\)). Its trace equals \(\mathcal P_7/L\): containment follows from the degree bounds of scalar \(\mathcal P_6\) and moving \(w\mathcal P_2\), and both spaces have rank eight. For a nonconstant \(L\), its root is therefore not a root of \(P\); cancellation would instead give \(w\) as a polynomial of degree four on all of \(R\), making this trace rank at most seven.

Let \(V\) be the monic polynomial of the \(n\) distinct live labels, and \(\bar\eta_\xi\) the sum of the actual signed head at a clock \(\xi\). Pair \(M_7^0=U_r+\eta \mathcal P_{6-k}(c)\) with this trace. The moments of \(\bar\eta_\xi/L(\xi)\) of degrees 0 to \(13-k=n-2\) vanish, so by Vandermonde
\[
           \bar\eta_\xi/L(\xi)=\kappa/V'(\xi)
\]
for a nonzero common scale \(\kappa\). It is nonzero because otherwise \(\eta\) itself would be in the difference subspace. Thus all pooled head entries are nonzero.

Clock shifts through \(M_6\) give \(M_j\subset U_r+\eta\mathcal P_{j-1-k}(c)\) for \(j=3,4,5\). In detail, if a numerator reached degree exceeding \(j-1-k\), a first allowed shift of it would already reach degree \(6-k\) while still lying in \(M_6\). Comparison on the \(n\) nonzero-head labels rules that out. Likewise the true weighted coupling gives \(bw\in U_r+\eta\mathcal P_{3-k}(c)\).

Write a member of \(M_j\) modulo \(U_r\) as \(\eta Q(c)\). Its genuine pairing with \(g^{\odot2}c^{\odot m}\) vanishes for \(0\le m\le5-j\), since \(8+m\le13-j\). The core kills these tests because they are constant on each clock group. After removing the common scalar, the condition is
\[
           \sum_{\xi}\frac{P(\xi)^2 Q(\xi)\xi^m}{L(\xi)V'(\xi)}=0 .
\]
If \(L\) is constant, use \(m=5-j\): the numerator degree is at most \(14-k=n-1\), and its coefficient at this degree must vanish. This removes the top coefficient of \(Q\). If \(L\) is affine nonconstant, use \(m=0\). Divide \(P^2Q\) by \(L\): the quotient has degree at most \(j+8-k\le n-2\), so contributes zero. For the remainder use \(\sum_\xi [V'(\xi)(\xi-\rho)]^{-1}=-1/V(\rho)\), with \(\rho\) the absent root of \(L\); it is nonzero. Since \(P(\rho)\ne0\), one gets \(Q(\rho)=0\). In either case \(Q=LQ_1\) with \(\deg Q_1\le j-2-k\).

For \(bw\equiv\eta T(c)\pmod{U_r}\), pair instead against \(g^{\odot2}c^{\odot m}\) with \(m=0,1\); these are precisely the ordinary pure moments of \(g^{\odot3}\) and its one clock shift. The same division and leading coefficient arguments now remove the top numerator degree from the initial bound \(3-k\), giving \(T=LS\), \(\deg S\le2-k\). If \(k\ge3\), this is zero. The actual terminal lift \(\mathbf e_s=xD(c)+f_s\) with \(f_s\in U+w\mathcal P_3(c)\) then gives \(b_s\mathbf e_s-b\,xD(c)\in U_r\). Local summation yields the fixed Lobatto support and, by the actual order-thirteen scalar moments, the exact fixed ordinary pools, as in the core-coupling packet. This does not assert positive weights on individual repeated stages.

## 2. A live pole with no invariant signed core

Now \(k=0\) and a live clock \(\rho\) is the root of \(L\). By the exact clean-cardinal classification, the two rows of that clock have distinct \(w\) values; at the other thirteen distinct clocks \(w=W(c)\), where \(W=-P/L\) is a degree-four polynomial. Its value \(W(\rho)\) is nonzero since \(P\) has a simple root there. Put \(\alpha_i=w_i-W(\rho)\) at the two pole rows. Both \(\alpha_i\) are nonzero. Their nonzero pooled signed weight \(m_\rho=\eta_1+\eta_2\) and the exact first moment \(\eta_1\alpha_1+\eta_2\alpha_2=0\) give
\[
                \Delta=\eta_1\alpha_1^2+\eta_2\alpha_2^2
                           =-m_\rho\alpha_1\alpha_2\ne0 .
\]
The pooled \(\eta\) moments through degree twelve vanish.

For \(\eta Q\in M_j\), pair again with \(g^{\odot2}\). Replacing \(w^2\) by \(W^2\) gives a pooled polynomial of degree at most \(8+j-1\le12\), hence zero. The difference at the pole is exactly \(Q(\rho)\Delta\), because the constant term cancels and the first moment is zero. Therefore \(Q(\rho)=0\). The same comparison for \(bw=\eta T\) and \(\sum b_i g_i^3=0\) uses degree at most eleven, and gives \(T(\rho)=0\). Consequently in this case too \(M_j\subset\eta L\mathcal P_{j-2}(c)\), \(bw\in\eta L\mathcal P_2(c)\). All of \(M_5=\operatorname{Ann}E_8\) vanishes on the two physical pole coordinates, so both individual coordinate axes are in \(E_8\).

At the pole \(b_i w_i=0\) for each row. If both ordinary \(b_i\)'s were zero, lift the nonzero local trace \(w-W(c)\) to \(E_6\), and subtract the four true clean nonterminal lifts to cancel their four coordinates. The resulting vector is supported only at the pole and the terminal. Testing its scalar profile against \(b(1-c)\mathcal P_6(c)\) is genuinely legal through grade thirteen. All the actual evaluations are zero, so the real positive \((1-x)\) scalar Gram forces that profile to be zero. It is therefore pure, and vanishes at the terminal. A nonzero new pure line supported at the pole is clock invariant and disjoint from \(U\), in contradiction to the rank-two forward invariant cap.

Thus exactly one of these two rows has nonzero ordinary weight \(b_\rho\), and has \(w=0\); the other row has \(w\ne0\). On \(R\), the genuine ordinary scalar moments equal the fixed Lobatto moment functional with the three individual clean/terminal contributions removed. Testing against \(W\) gives \(\sum_R b_iW(c_i)=\omega_\rho W(\rho)\), where \(\omega_\rho>0\) is the fixed Lobatto weight, because \(W\) vanishes at each of the four remaining fixed proper roots other than \(\rho\). Meanwhile \(\sum_R b_iw_i=0\) by ordinary purity, so the difference is exactly \(b_\rho W(\rho)\), forcing \(b_\rho=\omega_\rho\). The [physical chronology](../dirk14-width-twenty-marked-c2-fifteen-clean-physical-chronology/README.md) forbids a preceding fixed-root row with zero head, so the weighted pole row is strictly after the weighted clean row \(a\).

## Replay

The two exact replays check the numerator degrees for every \(k=0,\ldots,4\), barycentric leading-coefficient and reciprocal identities, and the split-pole quadratic residual. These exact formulas support the genuine order/chronology argument above; neither whole-width impossibility nor a new Lean-native theorem is claimed.
