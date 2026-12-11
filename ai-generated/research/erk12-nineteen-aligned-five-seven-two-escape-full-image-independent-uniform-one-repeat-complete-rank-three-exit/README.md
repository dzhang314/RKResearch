# A single rank-three gate excludes every uniform exactly-one-repeat inlet

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart with uniform square \(v^2=vR(c)\), \(\deg R\le3\). Suppose exactly one genuine first-seven inlet is fresh and the other repeats. We prove that the once-advanced pairing cannot have rank three, without assuming any specific middle-pair chronology or a nonzero three-step pairing. By the already established [one-repeat two-middle-pair exit](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-uniform-one-repeat-two-pair-exit/README.md) and the rank-four two-consecutive-pair theorem, rank four is impossible too. Thus **the entire uniform exactly-one-repeat chart is excluded**. In particular this subsumes the earlier case-specific no-pair and repeat-end sole-pair exclusions without changing their historical statements. Both-repeat and mixed nonzero-pool charts remain separate. Unrestricted real ERK12 stays **19--20**. Exact written proof and arithmetic replay, not native Lean.

## 1. The actual rank-three condition, expressed as one small gate

Orient the genuine fresh inlet forward and the repeat reflected. Let \(p=2t,\ r=1-u,\ q=1-2u,\ c=1-u w\), with nonzero half scales \(t,u\), and \(w\notin\{0,1,2\}\). The four active labels \(t,p,r,q\) are pairwise distinct and the repeated harmonic label \(c\) is another distinct active label.

Normalize \(R(t)=t^3,\ R(p)=-4t^3,\ R(r)=k,\ R(q)=-4k\), \(k\ne0\). Its integer interpolation numerator is \(\mathscr R=\Delta R\), affine in \(k\), with nonzero Vandermonde \(\Delta\). The actual fresh parameter is \(\rho=-\mathscr R(p)/\mathscr R(0)\), where \(\mathscr R(0)\ne0\), and its scalar model hyperplane is \(\pi(0)=0,\ \pi'(p)=\rho\pi'(0)\). The reflected repeat hyperplane, in the anchored basis \((1-X)^i\), has row proportional to
\[
\ell_{r,i}=\frac{u^i[16w^i-2^iw^3(3w^2-15w+20)]}{u w(w-2)},
\quad i=1,\ldots,5.
\]
This is an integer polynomial row: the divisions are exact, with nonzero common denominator before cancellation. It is the true repeat equation \(\pi_r(1-u w)=M(w)\pi_r(1-2u)\), \(M(w)=w^3(3w^2-15w+20)/16\), expressed in physical coefficients. The row is nonzero by the distinct nonzero repeat and first-pair clocks.

Use the [anchored sparse-endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-sparse-endpoint-exclusion/README.md): both actual zero-inlet grade-five middle restrictions have rank four, their once-advanced pairing \(G_A\) is the restriction of the invertible anchored matrix \(B_J\), with \(B_J(i,j)=i!j!/(i+j+2)!\), and \(\operatorname{rank} A_M=\operatorname{rank}G_A\ge3\).

If \(G_A\) has rank three, its nonzero right null model has coefficient column \(B_J^{-1}\ell_r^{\mathsf T}\) in the forward basis \(X^j\). Indeed this column is (up to scale) the unique nonzero vector annihilated by all reflected-model rows under \(B_J\), and rank three says it lies in the forward model hyperplane. Write \(\pi\) for its scalar polynomial, jointly scaled by nonzero rational content if desired. The true forward derivative condition therefore yields the necessary equation
\[
\boxed{Q(t,u,k,w)=\mathscr R(0)\pi'(p)+\mathscr R(p)\pi'(0)=0.} \tag{1}
\]
This is affine in \(k\), independent of every unknown middle clock, and applies even when some of the scalar derivatives themselves vanish. No division by \(\pi'(0)\) or a numerical middle pairing is involved.

## 2. Exact polynomial gates and two half-scale families

The other necessary equations are the genuine fresh-marker and repeat-harmonic equations (as verified in the [uniform one-repeat inlet arithmetic](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-uniform-one-repeat-no-pair-exit/README.md)):
\[
\begin{aligned}
E_f&=t D'(p)\mathscr R(0)^2+
\mathscr R(p)((20t-1)\mathscr R(0)+t\mathscr R'(0))=0,\\
G&=\mathscr R(c)-\Delta k w^2(2-w)=0,\\
R_r&=[16D(uw)-w^3(3w^2-15w+20)D(2u)]/(w-2)=0.
\end{aligned}
\]
Here \(D=D_5\), reflection uses \(D(1-X)=-D(X)\), and \(R_r\) is a polynomial of degree four in \(w\). Strip the genuine nonzero factors \(t^7,tu(w-1),t^3\) from \(E_f,G,Q\), respectively, and integer content, obtaining primitive \(E_{f0},G_0,Q_0\) of multidegrees \((10,10,2,0),(5,5,1,2),(7,9,1,3)\) in \(t,u,k,w\).

With the actual nonzero cross-difference factor
\[
\mathcal C=(t+u-1)(t+2u-1)(2t+u-1)(2t+2u-1),
\]
the three pairwise \(k\)-resultants have the following exact guard quotients:
\[
\begin{aligned}
S_0&=\operatorname{pp}\bigl(\operatorname{Res}_k(E_{f0},G_0)/(tu^2\mathcal C^2)\bigr),\\
B_0&=\operatorname{pp}\bigl(\operatorname{Res}_k(G_0,Q_0)/(tu\mathcal C)\bigr),\\
\operatorname{pp}\bigl(\operatorname{Res}_k(E_{f0},Q_0)/(tu^2\mathcal C^2)\bigr)
&=\pm H_{23} Q_F ,
\end{aligned}
\]
where the multidegrees in \(t,u,w\) of \(S_0,B_0,Q_F\) are \((9,8,4),(6,8,5),(9,11,6)\), and
\[
H_{23}=12t^2u-10t^2+24tu^2-36tu+15t+12u^3-24u^2+18u-5 .
\]
No factor of \(H_{23}\) or \(Q_F\) is discarded as a guard. Thus the actual clocks satisfy \(S_0=B_0=R_r=0\) and one of \(H_{23}=0,\ Q_F=0\).

## 3. The small \(H_{23}\) family

Put \(V=\operatorname{pp}\operatorname{Res}_w(R_r,S_0)\), of bidegree \((36,40)\). Its exact integer resultant with \(H_{23}\) in \(u\) has degree 160 and factors into two simple irreducible polynomials of degrees 38 and 122. The replay verifies all factorizations by integer equality and proves irreducibility via full-degree squarefree residue-degree partitions, each factor's Rabin test, and intersection of possible characteristic-zero factor degrees.

For degree 122, use its simple root \(t=23\) at prime 31. Both \(u\)-polynomials retain their full degrees 3 and 40 and their common gcd is \(u-3\), giving integrality of the actual \(u\) and its unique residue 3 at any place above the chosen one. Then \(R_r\) retains full degree four in \(w\), so \(w\) is integral, but the common residue gcd of \(R_r,S_0,B_0\) is one. This rejects that entire field.

For degree 38, use its simple root \(t=8\) at prime 41. The analogous full-degree \(u\)-gcd forces residue \(u=25\), and the full-degree \(R_r\) with \(S_0,B_0\) forces \(w=38\). The original \(k\)-polynomials \(E_{f0},G_0,Q_0\) now have degrees \(1,0,0\), all losing their formal leaders, and common gcd one. Thus no integral \(k\) can occur at this place. We must not assume \(k\) integral; the original equations are nonzero in characteristic zero because their reductions are nonzero, so any actual \(k\) is algebraic. Extend the place to it. If there were a solution, it would have negative valuation, and \(k^{-1}\) would be integral with residue zero. The following homogeneous rank condition excludes that projective infinity alternative as well.

By the [uniform inactive Cauchy theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-uniform-hull-and-hidden-endpoint/README.md), the actual monic inactive hull \(H_5\) includes the three distinct early paired labels \(p,q,c\), and
\[
R H_5\equiv-\sigma K\pmod D,\qquad
K=42X^2(1-X)^2D',\quad \sigma\ne0 .
\]
Consequently with \(J_3=(X-p)(X-q)(X-c)\), the four coefficient columns of
\[
\mathscr R J_3,\quad X\mathscr R J_3,\quad X^2\mathscr R J_3,\quad K
\]
modulo \(D\) must have rank at most three: \(H_5=J_3Q_2\) for some monic quadratic \(Q_2\). This is homogeneous in the first three columns and makes no integrality assumption on the unknown quadratic coefficients or \(\sigma\).

At the specified place divide \(\mathscr R\) by \(k\); it is integral and reduces to the coefficient of \(k\) in \(\mathscr R\), namely \([0,10,34,2]\) in ascending powers. The scaled four-column matrix is
\[
\begin{pmatrix}
13&38&28&40\\
37&32&11&4\\
1&5&30&28\\
12&40&10&18\\
14&6&14&32
\end{pmatrix}\pmod {41},
\]
of rank four. The leading divisor of \(D\) is a unit. This contradicts the required characteristic-zero minor identities and rejects the entire degree-38 field, including nonintegral \(k\).

## 4. The large \(Q_F\) family: eliminating the fresh scale first

In this family \(S_0=B_0=Q_F=0\) as well as \(R_r=0\). Unlike three separately projected bivariate half-scale gates, the useful small exact elimination starts by removing the fresh scale \(t\):
\[
F_1(u,w)=\operatorname{pp}\operatorname{Res}_t(S_0,B_0),\qquad
F_2(u,w)=\operatorname{pp}\operatorname{Res}_t(S_0,Q_F).
\]
Their bidegrees are \((100,69),(165,90)\). Both vanish at the actual \(u,w\), including any eliminated-degree drop. The repeat polynomial \(R_r(u,w)\) does not involve \(t\); hence the two integer \(w\)-resultants of \(F_1,R_r\) and \(F_2,R_r\) necessarily vanish at \(u\).

These univariate resultants have exact degrees 552 and 804, and their primitive integer gcd is **a single irreducible polynomial \(P_{360}\) of degree 360**. No guard or factor is omitted in this nested elimination. The replay proves irreducibility by the full-degree squarefree factor-degree partitions at primes 23,31,37,41. The only common possible characteristic-zero factor degrees are 0 and 360.

Take its simple root \(u=6\) at prime 17. At that residue the actual repeat polynomial \(R_r\) retains degree four and the three polynomials \(R_r,F_1,F_2\) have common gcd \(w-3\). This proves \(w\) is algebraic and integral with forced residue 3 at the chosen extended place. At these \(u,w\), the original \(t\)-polynomials \(S_0,B_0,Q_F\) have common gcd \(t-5\), and \(S_0,B_0\) retain their full degrees 9 and 6. So \(t\) is integral with residue 5. At these clocks \(E_{f0}\) retains degree two and its common gcd with \(G_0,Q_0\) is \(k-10\). Thus \(k\) too is integral with forced residue 10.

The actual integer cubic numerator \(\mathscr R\) now reduces to ascending coefficients \([15,3,10,7]\). The same necessary inactive Cauchy matrix from §3 reduces to
\[
\begin{pmatrix}
2&12&10&14\\
4&0&16&1\\
11&16&10&2\\
12&15&8&11\\
3&11&0&3
\end{pmatrix}\pmod {17},
\]
which has rank four. Again the leading divisor of \(D\) is a unit, and no uncomputed hull coefficient is assumed integral. This eliminates the entire irreducible degree-360 field and thus all possible rank-three solutions.

## 5. Exhaustion

For exactly one genuine repeat the actual middle rank is at least three by the anchored theorem and at most four by strictness. Rank three is impossible by §§1--4. Rank four forces two disjoint adjacent complete middle pairs by the earlier grade-four commutator theorem. The exact uniform one-repeat two-pair proof already excludes that entire chronology. Hence no uniform exactly-one-repeat independent fifth-marker chart exists.

## Replay

The exact FLINT replay verifies the anchored inverse, every guard quotient, both nested integer resultant families, all three irreducibility certificates, the original residue gcds and all necessary degree guards, including the projective infinity case, and the two inactive matrix rank obstructions. Measured read-only Dot cloud cold runtime 57.097 s, exit 0.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
