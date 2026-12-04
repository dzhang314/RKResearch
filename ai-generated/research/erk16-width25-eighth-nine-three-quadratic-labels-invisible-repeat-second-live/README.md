# A repeated silent clock must first occur before the second proper live receiver

Use the paired invisible order-sixteen chart with ten actual silent \(\mathbf g\)-sites and nine numerical \(\mathbf g\)-labels. Let \(i<j\) be the repeated pair, with common numerical clock \(\eta\) and unequal nonzero \(g_i,g_j\). This is the saturated chart of the [first repeated-clock reduction](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-repeat-reduction/README.md). There are six live seed sites in three pairs, ten \(G\)-sites and nine distinct live nonseed sites, exactly the fixed Lobatto labels; \(F_8\) vanishes at every live nonseed site. The first two physical proper live nonseed sites have distinct fixed interior labels \(a,b\), without assuming their numerical order. The first package gives an actual polynomial \(R\) of degree at most four agreeing with \(\mathbf g\) at each singleton ghost. It is nonzero at every nonterminal live nonseed label. The repeated clock is not among the eight nonterminal fixed labels; in particular \(\eta\ne0,a,b\), though numerical one is not ruled out.

**Theorem.** The first repeat member \(i\) strictly precedes the second proper live nonseed receiver \(b\) in physical order. For each fixed ordered pair \(a,b\) and real \(\eta\) as above, the permitted nonzero \(R\)'s have projective dimension at most one. If both repeat members precede \(a\), or if \(i\) occurs between \(a\) and \(b\), then \(R\) is already determined up to rescaling. This is not a closure of the repeated chart.

## 1. A further actual test at the second proper live site

At either of the first two proper live nonseed sites, apply the original forward primitive to \(X^m(X-\eta)R(X)\), \(m=1,2\), removing the actual pure term \(C^m(C-\eta I)\mathbf g\) and the literal pure indicators of the physical \(\mathbf q\)-fibres. Every \(G\)-input is cleared, including both repeat members; the origin input is zero. The pure corrections and scalar primitive error advance no later than grade eight and their reads at these live sites are zero. At the first site the strict advance is zero. At the second site it can use only the first proper live site. Eliminating that actual entry of \(A\) gives the three true moments
\[
  \int_0^a X^m(X-\eta)R(X)\,dX=0\quad(m=1,2),\qquad
  \int_0^b X(X-a)(X-\eta)R(X)\,dX=0 .
 \tag{1}
\]
This uses \(a\) only as the first physical proper site, even when \(a>b\).

The third functional is independent of the first two on degree at most four for every real \(\eta\). Otherwise the nonzero signed density
\[
 X(X-\eta)\left((X-a)\mathbf1_{[0,b]}(X)
               -(\lambda+\mu X)\mathbf1_{[0,a]}(X)\right)
\]
would have zero moments through degree four. The bracket is piecewise linear on the two intervals cut by the smaller endpoint, and has at most three sign changes (one in each open piece and one across the join); the single linear factor \(X-\eta\) adds at most one. The density is not identically zero: if \(a<b\), its bracket on \((a,b)\) is \(X-a\); if \(b<a\), vanishing on \((b,a)\) forces \(\lambda=\mu=0\), which leaves \(X-a\) on \((0,b)\). A polynomial of degree at most four with simple roots at the sign changes and appropriate sign then has strictly positive pairing, contradiction. This establishes the projective dimension bound in all placements.

## 2. The first repeat cannot be later than both proper receivers

Suppose neither repeat member precedes the second proper receiver. The unmasked, actual inputs \(C^m(R(\mathbf c)-\mathbf g)\) for \(m=1,2,3\), with the same \(Q\)-fibre clearing, have zero residual on **every earlier ghost** at both proper receivers: all those ghost sites are singleton and have their true values \(R(c_i)\). Hence strictness gives
\[
 \int_0^a X^mR(X)\,dX=0\ (m=1,2,3),\qquad
 \int_0^b X^m(X-a)R(X)\,dX=0\ (m=1,2).
 \tag{2}
\]
The second pair arises by eliminating the tap to the first proper site, as above. The independent exact replay checks the matrix of these five functionals on \(1,X,\ldots,X^4\): all 42 ordered distinct interior \((a,b)\) choices give nonzero determinants at the simple seven-root prime-103 Lobatto reduction. All primitive denominators are units, so the nonvanishing transfers to characteristic zero. This contradicts \(R\ne0\). The argument requires no numerical order assumption on \(a,b\).

Now suppose \(a\) occurs before \(i\) and \(i\) is before \(b\). Then the three unmasked first rows in (2) hold. The two unmasked second functionals in (2) are independent on their two-dimensional kernel, by the same 42 determinants. The third row of (1) is the second of those functionals minus \(\eta\) times the first, so it cannot vanish identically on that kernel for any \(\eta\). Thus the surviving \(R\) has only one degree of freedom before scaling. Also the combined repeated residual at \(b\) cannot be zero, since that would earn the two unmasked second rows and give (2). If only the first member \(i\) precedes \(b\), this means its actual \(A\)-coefficient into \(b\) is nonzero, because \(R(\eta)-g_i\ne0\).

## 3. Exact rank four when both repeats precede the first proper receiver

If both copies are before \(a\), the repeat comparison of the first packet provides
\[
                              \int_0^\eta X(X-\eta)R(X)\,dX=0 .
 \tag{3}
\]
It combines with the three rows of (1) to give rank four. For explicit verification rescale \(a=1\) and put \(s=b/a,\ t=\eta/a\); a common invertible diagonal scaling of columns and nonzero row scales preserve rank. On \(1,X,\dots,X^4\) the normalized four rows are
\[
 \begin{aligned}
  l_{1,k}&=\frac1{k+3}-\frac{t}{k+2},&
  l_{2,k}&=\frac1{k+4}-\frac{t}{k+3},\\
  l_{3,k}&=\frac{s^{k+4}}{k+4}-\frac{(1+t)s^{k+3}}{k+3}
                                      +\frac{t s^{k+2}}{k+2},&
  l_{4,k}&=-\frac{t^{k+3}}{(k+2)(k+3)},\qquad 0\le k\le4 .
 \end{aligned}
\]
The two minors on column lists \((0,1,2,3)\), \((0,1,2,4)\) both have the explicit common factor \(s^2t^3(s-1)^2(t-1)^2\), which is nonzero on the physical case. The remaining two polynomials in \(t\) have respective degrees four and five. Their reductions for each of the 42 \(s=b/a\) are coprime, with both degrees preserved, in the degree-four field at prime 103. The replay computes the minors symbolically, removes only that displayed factor and checks the two modular gcds at each ratio. Since \(a,b\) have distinct simple nonzero reductions, the characteristic-zero resultant is nonzero by the same good-place argument. Thus the two minors cannot both vanish at any actual \(t\), and rank four yields the asserted uniqueness up to scale.

## 4. A further actual tap identity in the split interval

If the first two proper receivers both lie strictly between \(i\) and \(j\), a useful sharper constraint is already available without a new arithmetic certificate. Put \(\mathbf z=\mathbf g^{\odot2}-R(C)\mathbf g\), supported on \(i,j\), with both entries nonzero as in the first packet. The row \(\mathbf b\odot A\mathbf z\) has zero scalar moments through degree six (the column belongs to \(F_9\)). Its contributions from true seed pairs cancel because \(F_9\)-values agree across each physical seed pair (the signed seed row belongs to \(L_3=E_{11}^\perp\)), and the seed \(b\)-ratios are uniform. It is zero at the literal origin. Hence on the eight nonorigin live nonseed nodes it is either zero or the unique scalar multiple of barycentric weights on those eight nodes. If the tap \(a_{a,i}\) into the first proper receiver were zero, the whole weighted row would be zero (at most seven possible nonzero nodes), forcing \(a_{b,i}=0\) as well since \(j\) has not appeared. The five unmasked rows (2) would then apply, impossible. Thus the scalar multiple is nonzero, and for any proper live nonseed site \(u\) between \(i,j\), the actual tap ratio is
\[
                      \frac{a_{u,i}}{a_{a,i}}
                            =\frac{u L_8(u)}{a L_8(a)} .
 \tag{4}
\]
Indeed the nonorigin live nodal polynomial is proportional to \((X-1)L'_8(X)\); at an interior label its derivative is \(72L_8(X)/X\) up to that common factor, and the ordinary weight is \(1/(72L_8(X)^2)\). Neither factor is zero. In particular the two unmasked second equations now have the right sides determined by the first:
\[
 \int_0^b X^m(X-a)R(X)\,dX
       =\frac{b L_8(b)}{a L_8(a)}(\eta-a)\int_0^a X^m R(X)\,dX,\qquad m=1,2 .
\]
This is a relation on original physical entries, not an imposed scalar quadrature for the repeated ghost.

These written conclusions exclude the late-first-repeat ordering and reduce the actual scalar model; they do not yet exclude all paired invisible tableaux.
