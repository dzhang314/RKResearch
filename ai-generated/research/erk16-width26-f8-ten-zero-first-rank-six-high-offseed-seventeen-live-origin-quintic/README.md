# Endpoint tests exclude the live-origin quintic without an earlier unit

Use the real order-sixteen, width-26 chart with \(f_8=10\), zero first reverse seed and original \(\dim L_6=6\). Assume there are at least fifteen numerical quadratic-seed labels on exactly seventeen physical seed stages, \(E_8^\perp\) has an offseed extra, \(f_5=5,f_6=7,f_7=9\), the sixth seed trace has one genuine nonuniform direction, and its seed-zero kernel is full. In the [degree-eight residue](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-maximal-hull/README.md), suppose the uniform sixth rank is two, the literal origin is living offseed, and no living unit copy precedes the first living proper nonzero offseed stage. This slice is impossible.

## 1. Original forward and reflected moments

In the rank-two residue the uniform sixth seed trace is \(J\mathbb R[X]_{\le1}\) for a monic quintic \(J\), and its true seventh trace contains \(J\mathbb R[X]_{\le2}\). The hull \(H\) has precisely five distinct living offseed clocks, including the literal zero and actual unit endpoints. Let \(a\) be the first physically proper nonzero living offseed clock and \(b\) the last physically nonunit living offseed clock. There are three distinct proper nonunit clocks, and the only possible living duplicate is at unit; the literal origin precedes all of them. Hence \(a\ne b\) and \(a,b\notin\{0,1\}\). Unit may have two physical copies, but by hypothesis neither occurs before the stage at \(a\).

The \(F_8\) row is zero at the actual stage at \(a\). Its earlier living scalar inputs have only zero clock, and the full sixth kernel earns every silent-axis subtraction. Any possible living offseed contribution to the actual seventh-trace representative is supported at unit, after that row. Therefore the genuine seventh traces \(XJ,X^2J\) of degrees six and seven give
\[
  \int_0^a XJ(X)\,dX=\int_0^a X^2J(X)\,dX=0 .
\]
The [reflected physical-port argument](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-reflected-quartic/README.md#1-the-right-test-has-all-v-available-moments) applies at rank two as well. The seventh traces \((1-X)J,X(1-X)J\) have degree at most seven and their weighted seed fits lie in \(D_6\); the latter advances are seed-supported in \(ND_6\subseteq T_7\). All later living scalar inputs there have unit clock and are masked. Thus the original reflected row at \(b\) pays
\[
  \int_b^1(1-X)J(X)\,dX=\int_b^1 X(1-X)J(X)\,dX=0 .
\]

The same degree-eight residue certifies orthogonality of \(G=JH/[X(X-1)]\) for weight \(X(1-X)\) against all six degrees zero to five. Here both displayed endpoint factors are supplied by the physical offseed hull, not by assumptions on \(J\). Factoring the further two distinct hull roots gives
\[
 G(X)=J(X)(X-a)(X-b)S(X),
\]
where \(S\) is monic linear. In particular these moment equations concern the actual hull, with no genericity assumption on its other roots.

## 2. The three reflected pivots

Normalize the forward quintic by \(J(aT)/a^5\) and write its top three free coefficients as \(u,v,w\). Solving the two forward equations gives exactly
\[
 T^5+uT^4+vT^3+wT^2
 -\Bigl(\frac87u+\frac65v+\frac65w+\frac{15}{14}\Bigr)T
 +\frac37u+\frac25v+\frac3{10}w+\frac37.
\]
Normalize each reflected equation by the nonzero \((b-1)^2\). Their \(2\times3\) coefficient matrix in \((u,v,w)\) and their constant column have rational polynomial entries in \(a,b\). For any nonzero pair of coefficient columns with determinant \(D\), solve the two coefficients by Cramer's rule and multiply \(J\) by \(D\). This produces a quintic affine in the remaining coefficient \(t\). If \(S=s_0+s_1 X\), the hull equations give a genuine \(6\times2\) pencil
\[
 [M_0(a,b)+tM_1(a,b)](s_0,s_1)^\mathsf{T}=0 .
\]
The tabulated entries are monomial integrals for \(X(1-X)\) applied to the coefficients of \(D J(X)(X-a)(X-b)\). Thus the concatenation \([M_0\ M_1]\) has a nonzero kernel vector \((s_0,s_1,t s_0,t s_1)^\mathsf{T}\); every \(4\times4\) minor is a necessary equation, not a substitute for the true pencil.

The three normalized coefficient-matrix minors remove only factors \(a\) and \(b-1\) and have bidegrees \((6,6),(5,5),(4,4)\) in column order \((u,v),(u,w),(v,w)\). If the coefficient matrix has rank at most one at an actual solution, the augmented matrix also has rank at most one. Projecting the two other normalized coefficient minors against the normalized \((v,w)\) minor in \(b\) yields degrees sixteen and twelve; the three constant-column minors add degrees twenty-four, twenty and sixteen. Their exact gcd is the monic associate of \((a-1)^4\), impossible. If the \((v,w)\) pivot vanishes but the rank is two, either alternate pivot is available. In each alternate pivot the first six reduced moment minors, projected against the normalized \((v,w)\) minor, have projection gcd the monic associate of \((a-1)^8\), also impossible. In the moment minors we remove only powers of \(a\), \(b-1\) and the actual nonzero normalized pivot. A common finite \(b\) makes all the respective Sylvester determinants vanish even if degrees drop on specialization.

## 3. The nonzero principal pivot

For the \((v,w)\) pivot all fifteen reduced moment minors have bidegree twenty by twenty. In lexicographic order on the four-row subsets of six rows, take the first minor against the second and fifth in \(b\). The two exact resultants have \(a\)-degrees 650 and 651 and gcd the monic associate of
\[
 (a-1)^{16}a^{20}(10a-7)Q_6(a)P_6(a)^2 ,
\]
where
\[
\begin{aligned}
 Q_6(X)&=480X^6-1680X^5-3220X^4+16324X^3-21168X^2+11662X-2401,\\
 P_6(X)&=10X^6-120X^5+615X^4-1624X^3+2310X^2-1680X+490 .
\end{aligned}
\]
Both sextics are irreducible over the rationals, verified in replay. At the three allowable projected factors, the normalized exact \(b\) gcd is linear. The rational root gives \(b=3/10\); the \(P_6\) fibre gives \(b=1\) and is inadmissible. In the \(Q_6\) fibre the value of \(b\) is the explicit degree-five representative in the replay. The replay certifies each asserted value by exact division/remainder in the named characteristic-zero field and certifies uniqueness as follows. At the prime 10,000,000,141 it uses one simple irreducible residue factor of each field polynomial. Every specialized coefficient is integral at this place and the first minor preserves its degree twenty. The reduced gcd of all fifteen minors is exactly the asserted linear factor. A monic characteristic-zero common divisor is integral at the place, since it divides the first polynomial made monic by a unit; its leading coefficient remains one on reduction, so its degree is at most one. This is a finite residue certificate for uniqueness, not a substitution of finite-field nonexistence for characteristic-zero existence.

For the two admissible fibres, return to the actual \(6\times2\) pencil. Its fifteen two-row minors have exact gcd one in the remaining coefficient \(u\) over each respective field. Thus no nonzero \(S\) can meet the six hull equations and the claimed slice is excluded.

This argument neither covers a literal seed origin nor an earlier living unit copy. It also does not address the smaller sixth-kernel unit-only case, other seventh ranks, or an unrestricted width-26 lower bound.
