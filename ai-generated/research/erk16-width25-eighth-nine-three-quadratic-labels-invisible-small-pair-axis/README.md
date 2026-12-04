# Two exact restrictions on the paired invisible three-quadratic-clock chart

Consider a real strictly explicit 25-stage order-sixteen tableau. Assume \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), and three numerical clocks on its actual reflected quadratic seed \(\mathbf d\). Suppose the genuine forward quadratic defect \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\), \(\mathbf c=A\mathbf1\), has \(\mathbf b\odot\mathbf q\ne0\), but \(\mathbf b\odot F_4=U\), the span of the three signed seed-fibre rows. We use rooted grade equal to tree size minus one, \(C=\operatorname{diag}(\mathbf c)\), \(Y=I-C\), and \(N=A^{\mathsf T}\).

The [terminal-fit exclusion](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-small-terminal-fit/README.md) proves that the true terminal pure cardinal \(\mathbf f_t\) is outside \(W=F_7+CF_7\). It also excludes a seed triple, so the actual seed sites form three live pairs, and says that \(\mathbf q\) has exactly three numerical support clocks. In its notation
\[
 Q=\{i:q_i\ne0\},\quad G=\{i:g_i\ne0\},\quad Q\cap G=\varnothing,\quad
 V=\mathbf q\,\mathbb R[X]_{\le2}(\mathbf c),\quad
 W=V+\mathbf g\,\mathbb R[X]_{\le4}(\mathbf c),\quad
 F_8=W+\mathbb R\mathbf f_t .
 \tag{1}
\]
Here \(V\) has literal indicators of the actual \(Q\)-fibres, and \(\mathbf g\) is silent on at least nine distinct labels. There are at least nine distinct live nonseed labels and \(\mathbf b\odot F_7=U\). The signed numerical pools of \(\mathbf h\odot\mathbf g\) have eight zero moments and at least nine are nonzero; \(\mathbf h\odot\mathbf g^{\odot2}\) has four zero moments. Also \(E_8^\perp=U+\mathbf h\,\mathbb R[X]_{\le3}(\mathbf c)\), where the class of the actual reflected head has at least seven nonzero numerical components modulo \(U\). We prove two restrictions in this residual chart, not a complete paired exclusion.

## 1. No silent coordinate outside the physical quadratic support has zero head read

More precisely, if \(i\ne o\) is silent and \(q_i=0\), then \(h_i\ne0\). To prove this, suppose \(h_i=0\). All true seed sites belong to \(Q\), so \(d_i=0\). Thus \(\mathbf e_i\in E_8\). Its ordinary moments and its anchored origin value are zero, so it is in \(F_8\). But \(\mathbf e_i\notin W\): outside \(Q\) the columns of \(W\) are \(\mathbf g\) times a polynomial of degree at most four, which cannot isolate one physical coordinate among at least nine \(G\)-labels. Hence \(F_8=W+\mathbb R\mathbf e_i\). Every column of \(F_8\) is now zero at the terminal and at every live nonseed site. It follows that \(b_t=1/72\), and at all live nonseed sites other than the literal terminal, the scalar model \(P_t=XL'_8/72\) vanishes, where \(L_8\) is shifted Legendre degree eight. Thus the at least nine distinct live nonseed labels are exactly the fixed Lobatto grid.

On the physical \(G\)-sites other than \(i\), the actual terminal fit gives \(P_t(c_j)=g_j S(c_j)\) for a polynomial \(S\) of degree at most four (with sign absorbed). These sites have nine numerical labels with nonzero pooled \(\mathbf h\odot\mathbf g\). Indeed, if \(i\notin G\), the physical budget permits only nine \(G\)-sites, which are all singleton and active. If \(i\in G\) is alone at its clock, that label has zero first pooled weight and the other nine physical \(G\)-sites are distinct and active. If \(i\in G\) is on a repeated label, the other member of its physical pair carries the nonzero pool, since \(h_i=0\); the nine remaining sites again have nine distinct active labels. In all cases deleting the \(h_i=0\) coordinate changes neither of the two relevant moment families. The four \(\mathbf h\odot\mathbf g^{\odot2}\) moments now force a genuine polynomial \(R\) of degree at most four for the nine values of \(\mathbf g\), by the same weighted Vandermonde argument as in the terminal-fit proof (the degree-four polynomial values span the five-dimensional kernel). Thus \(P_t=R S\), by agreement at nine numerical labels and degrees at most eight. This makes \(R\) a degree-four fixed factor of \(P_t\), possibly with a factor \(X\).

The only possible unmodeled silent site outside \(Q\) is \(i\) itself: if \(i\in G\), ten physical \(G\)-sites exhaust the allowance, and if \(i\notin G\), it fills the one spare position. Mask by \(C-c_iI\). At the first nonseed live proper receiver where \(c(X-c_i)R(c)\) is nonzero (evaluated at its actual clock), the inputs
\[
                  C^j(C-c_iI)(R(\mathbf c)-\mathbf g),\qquad j=1,2
\]
after clearing their values on the three physical quadratic fibres by \(V\), vanish at every physical predecessor. The current clock is a fixed proper grid node outside the roots of \(R\). Both pure corrections advance no later than \(F_8\), whose reads are zero at this receiver. Strictness and the two paid forward primitives give
\[
                      \int_0^a X^j(X-c_i)R(X)\,dX=0,\qquad j=1,2 .
\]
For \(m_j=\int_0^a X^{1+j}R(X)\,dX\), \(j=0,1,2\), this would give \(m_0m_2-m_1^2=0\). The exact replay checks all 105 interior quartics and 140 quartics including the zero endpoint, with complementary interior receiver. All 245 determinants are nonzero; the unknown \(c_i\) was eliminated before reduction. This contradiction proves the restriction. In particular a ten-label \(G\) cannot have a zero \(\mathbf h\odot\mathbf g\) pool, and a repeated physical \(G\)-pair cannot have a member with zero head read.

A separate consequence of (1) is that two nonterminal stages outside \(Q\cup G\) cannot have the same numerical clock. Their \(W\)-reads would both be zero and their \(\mathbf f_t\) reads would coincide, hence their coordinate difference would be in \(E_8^\perp\). A row supported on those two offseed sites cannot lie in \(U+\mathbf h\,\mathbb R[X]_{\le3}(\mathbf c)\): the head polynomial would vanish at at least six other nonzero quotient components, leaving a pure \(U\)-row. The same argument prohibits a repeated \(G\)-label with equal \(g_i\)-values at two physical members, since then their \(W\)-reads would also coincide. The literal terminal is not covered by this same-read argument.

## 2. A quartic ghost model with nine distinct live clocks cannot be paired and fixed

Assume in addition that the nonseed live sites are exactly nine physical sites, at distinct clocks including the literal origin and terminal, that \(\mathbf g\) agrees on all of \(G\) with a nonzero polynomial \(R\) of degree at most four, and that every additional silent stage outside \(Q\cup G\), if any, has zero clock. In particular this applies to the saturated ten-physical-\(G\) cases whenever that polynomial model of degree at most four exists. Then the same chart is impossible.

The physical seed ordinary pools cancel and the nonseed live rule is precisely the fixed nine-point Lobatto quadrature by scalar precision, with both endpoint masses \(1/72\). From (1), every \(F_8\)-column vanishes at these live nonseed sites: \(W\) vanishes there, and \(\mathbf f_t=\mathbf e_t-P_t(\mathbf c)\) vanishes there using the fixed grid.

At the first physical nonseed live receiver with \(cR(c)\ne0\) use \(C^j(R(\mathbf c)-\mathbf g)\), \(j=1,2,3\). This clears the whole \(G\)-support and any zero-clock silent stage, and subtract the literal \(V\)-indicators to clear \(Q\). Earlier live inputs are zero by choice. The pure corrections and the paid scalar forward primitives are in \(F_8\) or earlier (the highest scalar input has degree seven), and their reads vanish at this actual receiver. Thus three true forward stops at its proper fixed clock \(a\) are
\[
                             \int_0^a X^jR(X)\,dX=0,\qquad j=1,2,3.
 \tag{2}
\]

For \(m=0,\ldots,7\), the moments of \(\mathbf h\odot R(\mathbf c)\) vanish by scalar degree at most eleven, and those of \(\mathbf h\odot\mathbf g\) vanish by the actual marked grafts. Their difference is zero on \(G\). Its moments on \(Q\) separately vanish label by label since \(\mathbf h\) kills the literal indicators of \(V\). Thus the numeric pools outside \(Q\cup G\) of \(h_i R(c_i)\) are zero through degree seven. These sites have only the nine live labels and possibly an additional copy at zero, and \(h_t=0\) at the unique unit terminal. There are at most eight potentially contributing numerical labels, so every such pool is zero. At every actual proper live nonseed label with \(R(c)\ne0\), \(h_i=0\) individually by the distinct live labels and the restriction on other silent clocks.

Take the last actual live nonseed stage with \((1-c)R(c)\ne0\); its clock \(z\) is proper (there are at least three nonzero proper values, the origin is first and the terminal factor is zero). At this site both \(h_i,d_i\) are zero. For \(j=1,2\) use the true reverse input \(Y^j\mathbf b\odot R(\mathbf c)\) after clearing its seed part in \(U\), possible because the \(b/d\) ratio is uniform on each seed pair. Its strictly later inputs are zero by choice of the receiver. The seed correction advances to \(L_4\) and the scalar primitive of degree at most six has residual in \(L_6\), both zero there. Thus
\[
                            \int_z^1(1-X)^jR(X)\,dX=0,\qquad j=1,2 .
 \tag{3}
\]
The independent exact replay verifies nonsingularity of the five moment equations (2)–(3) on coefficients of polynomials of degree at most four for every \(a\) drawn from the seven fixed interior labels and \(z\) drawn from those labels or zero. All 56 determinants are nonzero, including all coincident numerical interior choices. Thus \(R=0\), contrary to the actual model on \(G\).

These are two written case exclusions using exact arithmetic. They do not exclude all physical seed pairs or assert a new unrestricted bound.
