# Sixteen physical quadratic seeds are impossible in the high seed-supported rank-seven chart

Take an original real strictly explicit ordinary order-16 tableau of width 26 with \(f_8=10\), zero first reflected seed, and \(\dim L_6=7\). If \(P=E_8^\perp\) is seed-supported and there are at least fifteen numerical quadratic seed clocks, then the number of physical seed sites cannot be sixteen. Together with the [census](../erk16-real-rank-seven-seed-only-sixteen-seventeen-census/README.md), this leaves only seventeen physical sites in that **high, seed-supported** chart. It says nothing about the surviving seventeen-site tableaux, offseed-supported charts, or an unrestricted width-26 exclusion.

The [reflected three-stop census](../erk16-real-rank-seven-sixteen-reflected-three-stop-census/README.md) leaves \(f_5=5,f_6=6,f_7=7\) and a cyclic degree-at-most-four ordinary generator \(J\) of the rank-two fifth seed trace. Its grades six and seven contain the true marks \(J\mathbb R[X]_{\le2}\) and \(J\mathbb R[X]_{\le3}\). The only two cases have distinct living offseed clocks: six living with literal silent offseed origin, or seven living with literal seed/living origin. In the former case all nonorigin silent axes already lie in \(F_6\); in the latter all silent axes do. There are no new field-transfer or Lean claims here.

## 1. Four original receiving clocks and the common hull

The true ordinary fit of \(J\) pays scalar moments against multipliers of degree at most eleven, from its three actual seventh clock marks. In the cases below that use right stops, the last proper living clock \(\beta\) and preceding proper living clock \(\gamma\) have the paid identities of the [census](../erk16-real-rank-seven-sixteen-reflected-three-stop-census/README.md#1-the-third-reflected-primitive-is-paid-on-an-original-row):
\[
 \int_\beta^1 (1-X)J=\int_\beta^1 X(1-X)J
       =\int_\gamma^1(1-X)(X-\beta)J=0.
\tag{1}
\]
For the left, take the first two physical proper living clocks \(a,b\). The inputs \(XJ,X^2J,X(X-a)J\) are actual sixth lifts, of scalar degree at most six. Their advances and the advances of the available silent axes are quiet through \(F_7\). The literal silent origin, if present, is masked by \(X\), as is any prior numerical zero; \(X(X-a)\) also masks the first proper input. Thus
\[
               \int_0^a XJ=\int_0^a X^2J
                    =\int_0^b X(X-a)J=0 .
\tag{2}
\]
All assertions concern the original physical order, not an ordering of the numerical clocks. The choices used below skip numerical zero only when it is the literal first living stage or is already masked by the integrand. Unit is the unique literal terminal in the distinct-clock chart.

In the six-live case, if \(JH(0)=0\) for the full live hull \(H\), no right stop is needed. Both endpoint factors can be removed and the weighted hull is exactly the six-numerical-clock one of the census: the two true left primary stops and the actual masked third left stop in (2) feed the fixed degree-two, moving degree-three, or genuine quartic certificate. Thus that anchored case is already impossible, regardless of whether zero came from \(J\) or \(H\). The remaining six-live case has every numerical live clock nonzero and \(J(0)\ne0\).

In the seven-live case, the actual nonsilent origin implies the factor zero in \(JH\). If \(J(0)=0\), a separate argument below uses a lower-degree anchored factor. Otherwise the actual origin is living offseed at zero. Thus in both yet unanchored cases the complete hull after removing the accounted endpoint factors has the same form
\[
         G=JH_5,\qquad
         H_5=(X-a)(X-b)(X-\gamma)(X-\beta)(X-\omega),\qquad
         \int_0^1 X(1-X)G(X)R(X)\,dX=0\quad(\deg R\le4).
\tag{3}
\]
Here \(H_5\) contains exactly the five proper original live clocks, with four distinct receivers \(a,b,\gamma,\beta\) outside zero and one. For six living the weighted formula follows by multiplying a \(1-X\) moment by \(X\): \(H=(X-1)H_5\) and the actual moment through eleven gives degrees through five for \(1-X\). For seven living at zero, \(H=X(X-1)H_5\) gives (3) directly. Root coincidences between \(J\) and \(H_5\) do not change this factorization or any rank test.

## 2. Seven living with \(J(0)=0\)

Write \(J=XQ\). The three actual left tests at \(a\) now include the unmarked input, also vanishing at earlier zero, so \(\int_0^a X^jJ=0\) for \(j=0,1,2\). After scaling, \(Q\) must be the monic degree-three orthogonal polynomial for weight \(t\) on the scaled interval; a positive self-test excludes lower degrees. Thus
\[
            Q=X^3-\frac{12a}{7}X^2+\frac{6a^2}{7}X-\frac{4a^3}{35}.
\]
The first two right stops, normalized by \(X=1-(1-\beta)t\), give the two polynomials \(\int_0^1 t^jJ(1-(1-\beta)t)\,dt\), \(j=1,2\). Their exact resultant in \(\beta\) is a nonzero rational multiple of
\[
 (a-1)^4 D_3(a)D_5(a),\quad
 D_3=4a^3-30a^2+60a-35,\quad
 D_5=4a^5+43a^4+124a^3-70a^2-1960a+1715 .
\]
The exact field gcd at \(D_3\) gives \(\beta=1\), excluded. The gcd at the irreducible \(D_5\) gives the single \(\beta\) polynomial verified in the replay. The third left and right ports normalized by \(b^3(b-a)^2\) and \((1-\gamma)^2(\gamma-\beta)^2\) then give degrees two and three in the actual second receivers. The divisions are exact: at zero the left integrand has \(X^2\), at one the right integrand has \(1-X\), and the two primary stops and the derivative of each secondary stop give the double factors at \(a,\beta\). All divided factors are nonzero at the selected proper clocks. The leading coefficients are \(1/7\) and \(1/7\), so the two receiver equations can be made monic with unit leading coefficients.

Here the actual hull \(JH/[X(X-1)]\) factors as
\(Q(X)(X-a)(X-b)(X-\gamma)(X-\beta)S_2(X)\), with monic quadratic \(S_2\), even if there is a numerical offseed zero. Its five weighted moment equations through degree four give a \(5\times3\) homogeneous matrix. At the verified prime \(10000000141\), \(D_5/4\) remains monic irreducible and all denominators are units. The exact determinant of rows \(0,1,2\) is a unit in the six-dimensional algebra of the two monic receiver equations over that residue field: the replay checks the determinant of multiplication on \(b^i\gamma^j,\ 0\le i<2,\ 0\le j<3\). Hence that three-row minor cannot vanish at any residue root pair, including non-simple root specializations. The actual algebraic \(a,\beta,b,\gamma\) are integral at this prime by their monic equations, so a characteristic-zero candidate would reduce to such a root pair. This excludes the anchored seven-live branch.

## 3. Common hull of degree at most eight

In (3), degree at most one for \(J\) contradicts the first two genuine left ports by a positive self-test with weight \(t\) after \(X=at\). For degree two, the two primary left and two primary right ports both force the monic \(t\)-weighted quadratic \(t^2-6t/5+3/10\) under the respective affine transports. The two transports cannot agree pointwise since one starts at zero and the other at one. Exchanging both roots forces \(a=1-\beta=5/6\), since their sum is \(6/5\). Thus \(\beta=1/6\) and \(J=X^2-X+5/24\). The four-by-four weighted moment block of \(J(X)(X-a)(X-\beta)\) times a monic cubic has the nonzero rational determinant in the low-degree replay, contrary to (3).

For degree three put \(c=1-\beta\), a real parameter outside \(\{0,1\}\). The actual left pair makes \(J=J_0+uJ_1\), where
\[
 J_0=X^3-\frac65 a^2X+\frac25 a^3,\qquad
 J_1=aX^2-\frac65 a^2X+\frac3{10}a^3 .
\]
The right pair gives \(A+Bu=C+Du=0\) by normalized moments of \(J(1-ct)\) against \(t,t^2\). Simultaneous zero of all \(A,B,C,D\) is excluded by the exact gcd of their pairwise resultants. Otherwise solve for \(u\) using a nonzero coefficient \(B\) or \(D\); the compatibility polynomial is \(AD-CB\). Use the scaled numerator \(\widehat J=BJ_0-AJ_1\) or \(DJ_0-CJ_1\), and form the five moments of \(\widehat J(X)(X-a)(X-\beta)S_3(X)\) for a monic cubic \(S_3\). Every four-column maximal minor must vanish.

The low-degree replay divides only powers of the stated nonzero \(a,c,a-1,c-1\) and the chosen nonzero coefficient. The two exact first projections give residual quintic and quartic fields (projection degrees 104 and 100, respectively). In those number fields the true compatibility polynomial and all projected moment minors have gcd of degree one in \(c\), and that entire degree-one factor is a zero of the chosen forbidden coefficient. All resultants are used only in the finite-common-root direction. This excludes degree three in both original hulls.

## 4. Common monic quartic and the actual second stop

For the remaining degree-four case the left pair gives
\[
\begin{split}
 J_0&=X^4-\frac87a^3X+\frac37a^4,\\
 J_1&=aX^3-\frac65a^3X+\frac25a^4,\\
 J_2&=a^2X^2-\frac65a^3X+\frac3{10}a^4,\qquad J=J_0+uJ_1+vJ_2 .
\end{split}
\]
The normalized right pair is \(A+Bu+Cv=D+Eu+Fv=0\), again the \(t,t^2\)-moments of \(J(1-ct)\). Write
\[
               \Delta=BF-CE,\qquad U=CD-AF,\qquad V=AE-BD .
\]
When \(\Delta\ne0\), use \(L=\Delta J_0+U J_1+V J_2\). The moment matrix of \(L(X)(X-a)(X-\beta)S_3(X)\), \(S_3\) the monic cubic of three remaining live roots, has five rows and four columns. Let \(N_i\) be the five four-row determinants divided by exactly \(a^{12}c^4\); all have bidegree \((28,28)\). Take the signed cofactor polynomial \(S_{\rm cof}\) of the first three rows. If their rank is three, it is proportional to the actual \(S_3\); if lower, it is zero. In either event the following necessary scalar resultant vanishes:
\[
 R_b=\operatorname{Res}_b\left(S_{\rm cof}(b),
              \frac{\int_0^b X(X-a)L(X)\,dX}{b^2(b-a)^2}\right).
\tag{5}
\]
The quotient is an actual polynomial: both primary left moments of \(L\) vanish identically, and the derivative of the secondary stop vanishes at \(a\); the origin factor is immediate. The dividing factors are nonzero at the selected second receiver. The resultant is used without any division, has exact bidegree \((114,93)\), and encodes the **original second physical receiver**, not just the scalar hull rank. The moment minors alone do not give the needed projection.

For projections in \(c\), use \(\operatorname{Res}_c(N_0,N_i)\) for \(i=1,\ldots,4\) and \(\operatorname{Res}_c(N_0,R_b)\). Their degree and transfer certificates are as follows.

* The first projection has exact characteristic-zero degree 1120 and keeps it modulo the prime 10007. The factor bidegrees, in particular the input degrees in \(c\), are preserved, and all displayed rational denominators are units there. The exact modular gcd of the projections is the monic associate of
\[
                      (a-1)^{64}\big[(8a-5)F_6(a)\big]^{16},
 \quad F_6=432a^6-1440a^5-160a^4+4840a^3-6300a^2+3250a-625 .
\tag{6}
\]
* Every projected polynomial has all the multiplicities in (6) already **in characteristic zero**. For \(a=1\) take the basepoint \(c=1\). The exact \(N_0(1,c)\) still has degree 28 in \(c\) and has a root there of multiplicity eight. At this basepoint \(\Delta,U,V\) vanish to total order at least two and all the normalized moment minors to order at least eight. For \(a=5/8\) and for each root of the irreducible \(F_6\), the exact compatibility gcd of \(\Delta,U,V\) in \(c\) is \(c(c-c_0)\), with \(c_0\ne0,1\); \(N_0(a,c)\) retains degree 28 and has multiplicity four there. The coefficients of \(L\) vanish to order at least one, and the four-row determinants to at least four, since only the locally nonzero \(a^{12}c^4\) was divided out. At a basepoint where the order of \(L\) is at least \(r\) (\(r=1\) or \(2\)), the cofactor coefficients in (5) have order at least \(3r\). The normalized stop coefficients have order at least \(r\) by division by a polynomial monic in the receiver variable. Hence the raw resultant \(R_b\) vanishes to order at least \(12r\); there is no removed nuisance factor in it.
* To turn these local orders into the exact powers: at a base \(a=a_0,c=c_0\) let \(u=a-a_0,\ v=c-c_0\), and let \(m\) be the multiplicity eight or four. For small nonzero \(u\), exactly \(m\) roots of \(N_0(a_0+u,c)\) tend to \(c_0\). Each obeys \(v=O(u)\): otherwise dividing the local equation by \(v^m\), using total order at least \(m\), would leave its nonzero specialized coefficient of \(v^m\) as the limit. Since the leading coefficient in \(c\) at \(a_0\) is nonzero, all other roots stay bounded. The product formula for each projection then gives order at least \(m^2\) in \(u\), because every one of these \(m\) factors has order at least \(m\). These are precisely 64 at \(a=1\) and 16 at each other base parameter. This argument is over the complex numbers and is applied to every root of \(F_6\), not just a real embedding.

Divide the exact projections by the monic associate of (6). These integral divisions keep the first leading coefficient a unit at 10007, and the reduced gcd is one. Hence the exact quotients have no common root: a monic common factor would be integral at that prime by dividing the first unit-leading polynomial, and would reduce without degree loss. No exact degree of any projection other than the first is assumed. Consequently the generic candidate's \(a\) must be \(1,5/8\), or a root of \(F_6\). The first is excluded by a true proper clock. In the other two exact number fields, the gcd in \(c\) of the actual five normalized minors is \((c-c_0)^4\), so \(c=c_0\) makes \(\Delta=0\), contrary to the generic branch.

## 5. The actual singular quartic branch

When \(\Delta=0\), compatibility necessarily gives \(U=V=0\). Divide the primary compatibility polynomials only by powers of the nonzero \(a,c,a-1,c-1\). The exact pair projections in \(c\) have degrees \(12,16,22\) and common gcd \((a-1)^4(8a-5)F_6\) up to scalar. In either surviving exact field the compatibility gcd in \(c\) is the already earned \(c(c-c_0)\); hence \(c=c_0\neq0,1\). At least one specified right linear coefficient is nonzero in both fields. Solve that one exact equation and leave the other quartic coefficient free. For this genuine monic quartic pencil, take the weighted moment matrix of \(J(X)(X-a)(X-\beta)S_3(X)\) over the field. Its five maximal minors as polynomials in the remaining free coefficient have gcd one in both fields. This is a direct check of the actual singular pencil, not division by \(\Delta\) or by its residue.

Together with the anchored seven-live and six-live dispositions, this excludes both distinct-clock cases, and hence the entire stated sixteen-seed chart. The three attached workpapers separate the low degrees, the seven-live endpoint-zero field proof, and the common quartic with exact basepoint and leading-degree guards.
