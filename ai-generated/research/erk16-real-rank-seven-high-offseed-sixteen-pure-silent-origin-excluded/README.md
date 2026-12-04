# Four scalar stops close the pure sixteen-seed silent-origin residue

Use the [purely offseed relocation proof](../erk16-real-rank-seven-high-offseed-sixteen-one-live-silent-pure-relocation/README.md). Its only remaining original real width-26, order-16, high sixteen-seed, zero-first, rank-seven purely offseed extra chart has five original living offseed sites and a literal silent origin in the support. The living support \(p\) has clock zero and is last nonunit in the corrected causal order. The exact living scalar order is \(a,c,b,0,1\), with the first three clocks pairwise distinct and outside \(\{0,1\}\). Write \(J\) for the actual monic quintic fifth trace generator; its full scalar hull is
\[
                         G=J(X)(X-a)(X-c)(X-b).
\]
The true discounted quadrature moments make \(G\) orthogonal through degree five for \(X(1-X)\) on \([0,1]\). This final chart is impossible. In particular, together with the previous support exclusions, the entire purely offseed extra case at these original sixteen seeds is closed. This does not address the mixed or divided extras or change the unrestricted real stage bound.

## 1. The fourth stop is an original forward consequence

The relocation proof already pays the first two actual left stops and the last reflected stop:
\[
             \int_0^a J=0,\qquad
             \int_0^a XJ=0,\qquad
             \int_0^1(1-X)J=0 .
\]
At the second corrected living receiver \(c\), the only earlier living read in the corrected causal formula is the original \(a\). The actual degree-six input \((X-a)J\) kills that input. Its original seed-zero difference and forward advance are those of the already earned description, and the true scalar and pure errors of degree at most six and grade seven are quiet at every originally living offseed site. Thus
\[
                              \int_0^c (X-a)J=0 .
\]
No assertion of full order for the corrected reads is needed. The four scalar stops and weighted orthogonality of \(G\) are the only inputs to the elimination below.

## 2. Normalize the four affine conditions

Set \(z=c/a\). Here \(a\ne0,1\), \(z\ne0,1\) and \(az\ne1\), all from the genuine physical clocks. For \(2\le j\le5\) let
\[
                  P_j(T)=T^j-\frac{6j}{(j+1)(j+2)}T
                              +\frac{2(j-1)}{(j+1)(j+2)} .
\]
These are the monic polynomials whose prescribed degree-\(\le1\) correction annihilates the two integrals of \(1,T\) against them on \([0,1]\). Scaling the first two stops by \(X=aT\) thus writes
\[
                    J(aT)/a^5=P_5(T)+uP_4(T)+vP_3(T)+wP_2(T).
\]
For \(2\le j\le5\) write the remaining normalized integral coefficients as
\[
            L_j(z)=\frac{\int_0^z(T-1)P_j(T)\,dT}{z(z-1)^2},
       \qquad
            R_j(a)=\frac{\int_0^1(1-X)a^5P_j(X/a)\,dX}{(a-1)^2}.
\]
The pinned replay checks these are the exact polynomials
\[
\begin{array}{c|l|l}
 j & L_j(z) & R_j(a)\\
 2&(3z-2)/12&a^3/12\\
 3&(4z^2+3z-4)/20&a^2(2a+1)/20\\
 4&(5z^3+4z^2+3z-6)/30&a(3a^2+2a+1)/30\\
 5&(6z^4+5z^3+4z^2+3z-8)/42&(4a^3+3a^2+2a+1)/42 .
\end{array}
\]
All normalizing factors are nonzero on the actual chart. The right equation gives \(w=-(R_5+uR_4+vR_3)/R_2\), since \(R_2=a^3/12\ne0\). With \(E_j=L_jR_2-L_2R_j\), the remaining equation is \(E_5+uE_4+vE_3=0\). Its pivot is
\[
                      E_3=\frac{a^2}{240}D,
                   \qquad D=az(4z-3)-3z+2 .
\]

## 3. Generic pivot \(D\ne0\)

Solve \(v=-(E_5+uE_4)/E_3\), then \(w\) from the right equation. Multiply the normalized quintic by the known nonzero \(R_2E_3\), so its coefficients are affine in \(u\) without a denominator. Multiply by \((X-a)(X-az)\) and write the resulting scaled polynomial as \(L_0(X)+u L_1(X)\) after restoring the physical variable \(X\). Thus the original \(G\), up to the same nonzero scalar, is \((X-b)(L_0+u L_1)\).

Use the six genuine orthogonality moments. They give a \(6\times4\) matrix with rows
\[
 \left(
 \int_0^1 X^{i+2}(1-X)L_0,\;
 \int_0^1 X^{i+2}(1-X)L_1,\;
 -\int_0^1 X^{i+1}(1-X)L_0,\;
 -\int_0^1 X^{i+1}(1-X)L_1
 \right),\qquad 0\le i\le5,
\]
annihilating the nonzero vector \((1,u,b,ub)^{\mathsf T}\). Thus every maximal minor is zero. No assumption about a chosen smaller minor's rank or its leading coefficient is necessary.

The exact multivariate script forms all 15 maximal minors by fraction-free elimination, asserting every division. It removes only exact powers of \(a,a-1,z,z-1,az-1,D\), each already known nonzero in this branch. All fifteen remaining polynomials have bidegree \((22,12)\) in \((a,z)\). Their fourteen \(z\)-resultants with the first minor have degree 424 in \(a\). Their exact rational gcd is \(a^{104}(a-1)^8\) up to a unit. A common finite specialization of the minors forces these Sylvester determinants to vanish, even if specialized leading coefficients drop. Therefore \(a=0\) or \(1\), impossible.

## 4. Singular pivot \(D=0\)

Here \(4z-3\ne0\), since substituting \(z=3/4\) into \(D\) gives \(-1/4\). Thus
\[
                        a=\frac{3z-2}{z(4z-3)} .
\]
Its nonzero value also gives \(3z-2\ne0\). Substitution into the two remaining coefficients yields
\[
 E_4=-\frac{(z-1)^2(3z-2)^2}{360z(4z-3)^3},
 \qquad
 E_5=-\frac{(z-1)^2(3z-2)(10z^2-z-4)}{504z(4z-3)^3}.
\]
Hence \(E_4\ne0\); solve \(u=-5(10z^2-z-4)/(7(3z-2))\), and solve \(w\) from the right equation, retaining \(v\) as the free coefficient.

The same physical moment construction now gives a matrix on \((1,v,b,vb)^{\mathsf T}\), with entries rational in \(z\). Its cleared denominators have no zeros away from \(z(4z-3)=0\), as verified exactly. Each of the fifteen cleared univariate maximal minors has degree 40. Their exact gcd is, up to a unit,
\[
                             z^4(3z-2)^4(4z-3)^2 .
\]
Every root is excluded by the already verified physical guards. Thus the singular branch is impossible as well. Both replays use characteristic-zero rational arithmetic throughout, and do not rely on any finite-prime transfer or numerical root screening.

The earlier [support count](../erk16-real-rank-seven-high-offseed-saturated-support-excluded/README.md), one-live fifth-rank and septic reductions, and pure relocation theorem together leave no purely offseed extra at sixteen original high seed sites in this rank-seven chart. Mixed and divided diagrams, other seed counts and the unrestricted width are separate.
