# Disjoint supported models exclude one fresh and one repeated inlet without a middle pair

**Scope.** Retain the real width-nineteen full ordinary-image independent fifth endpoint-marker chart, with exactly one genuine fresh first-seven inlet, one genuine repeated inlet, and **all five middle clocks distinct**. We exclude the chart without any hypothesis on the scalar Cauchy pools or the nonsingularity of \(G_0\). This completes the remaining one-repeat branch of the mixed nonuniform \(L=12\) chart. Its both-fresh split is excluded by the [sole-middle-pair result](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-bothfresh-sole-pair-complete-exit/README.md), and two repeated inlets already consume too many complete double labels. Thus **the full mixed nonuniform \(L=12\) chart is impossible**. The mixed \(L=10,11\) charts are separate, and the unrestricted real ERK12 interval remains **19--20**. Exact algebraic proof and characteristic-zero projection, not native Lean.

## 1. Actual supported models and three advance identities

Orient the fresh inlet forward. Let \(p=2t\) be its first paired clock, and let \(r=1-u,\ q=1-2u,\ a=1-u w\) be the other first-half, first-pair, and genuine repeat clocks. In the actual inlet, \(t,u\ne0\) and \(w\notin\{0,1,2\}\). The forward and reflected grade-four scalar seed polynomials can be taken as
\[
f(X)=X^2(X-p)^2,\qquad
g(X)=g_r(1-X),\qquad
g_r(Y)=Y(Y-u)(Y-2u)(Y-u w).
\]
We use \(J f(X)=\int_0^X f(Y)\,dY\), and \(J_r g(X)=\int_X^1 g(Y)\,dY\). These are the true advances in the two scalar model spaces of the [genuine inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-general-compression-and-independent-inlet/README.md).

Let \(u_f,v_g\) be the corresponding actual prefix-zero and suffix-zero grade-four columns on the five middle positions. By the [middle sparse-endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-sparse-endpoint-exclusion/README.md), their middle commutator identities are exact. At the second middle position the forward one reads \(a_{21}(c_1-c_2)(u_f)_1=0\) in middle coordinates. As \(c_1\ne c_2\), \((A_M u_f)_2=0\), and its first read is already zero by strictness. By the same argument in the genuine opposite direction, the last two reads of the actual reflected advance of \(v_g\) are zero. Independently, any twice-advanced original column vanishes on the first two rows of the strict middle block and any twice-advanced reflected column vanishes on its last two rows.

The actual grade-five prefix-zero and suffix-zero model spaces are both four-dimensional on the middle block. Choose a nonzero actual suffix-zero model supported on the first two middle positions and a nonzero actual prefix-zero model supported on the last two. Such columns exist because a four-dimensional subspace of a five-dimensional space has a nonzero intersection with every two-dimensional coordinate plane. Let their genuine scalar models be \(d(X)\) and \(e(X)\), respectively; the model map is injective. The paid pairings just established give
\[
\begin{aligned}
\int_0^1 d\,Jf&=\int_0^1 d\,XJf=\int_0^1 d\,J^2f=0,\\
\int_0^1 e\,J_rg&=\int_0^1 e\,(1-X)J_rg=\int_0^1 e\,J_r^2g=0 .
\end{aligned}
\]
All are actual original or reflected payments of total grade at most eleven, including the twice-advanced grade-four seeds. For example, the second integral in the first line is paid at grade \(5+1+5=11\). The actual support separation also gives the ordinary and marked cross pairings
\[
\int_0^1 d e=\int_0^1 d X e=0 .
\]
Outside-middle reads do not contribute: forward prefix-zero columns and reflected suffix-zero columns have disjoint outside-middle supports, and these vanishings are preserved by the allowed advances in their respective directions.

## 2. Two necessary polynomial tests, with all rank losses retained

Represent \(d,e\) by five coefficients in the anchored bases \((1-X)^i\) and \(X^j\), \(1\le i,j\le5\). Write \(M_f\) for the \(3\times5\) moment matrix with rows \(Jf,XJf,J^2f\), each integrated against the five reflected anchored basis functions. Define \(M_g\) by the opposite-direction moments of \(J_r g,(1-X)J_r g,J_r^2g\) against the forward anchored basis. The replay forms both exactly by the rational moments
\(\int_0^1(1-X)^i X^j=i!j!/(i+j+1)!\).

The reflected repeat hyperplane is the true original repeat equality \(\pi(a)=M(w)\pi(q)\) in physical coordinates, where \(M(w)=w^3(3w^2-15w+20)/16\). A convenient integer coefficient row proportional to it is
\[
(\ell_r)_i=\frac{u^{i-1}\bigl[16 w^i-2^i w^3(3w^2-15w+20)\bigr]}{w(w-2)}.
\]
Each displayed quotient is polynomial; the removed factors and the common half-scale factor \(u\) are earned nonzero. Thus the actual \(d\) is in the kernel of \([M_f;\ell_r]\). The five signed cofactors of that matrix form a vector \(\mathbf d_{\mathrm{cof}}\). If it is nonzero it spans the one-dimensional kernel; if it is zero, polynomial tests using that vector are trivially satisfied. With a fixed rational moment scaling, its primitive common polynomial content is exactly \(t^2\), so divide out its nonzero scalar content and \(t^2\) and call the result \(\mathbf d_0\).

For the forward analog, the rank of \(G_A\) is exactly three: it is at least three by the sparse-endpoint theorem, and rank four would force two complete middle pairs. The anchored \(B_J\) is invertible, so its genuine forward scalar null polynomial \(\pi\) has coefficient column \(B_J^{-1}\ell_r^{\mathsf T}\). Rank three says that it belongs to the actual fresh hyperplane. With \(P_1=\pi'(0),P_p=\pi'(p)\), the actual compatibility is \(P_p=\rho P_1\), where \(\rho\) is the forward fresh derivative parameter. Thus a polynomially scaled row annihilating the forward hyperplane is
\[
\widetilde\ell_f=(P_1-P_p,\ 2pP_1,\ 3p^2P_1,\ 4p^3P_1,\ 5p^4P_1).
\]
If \(P_1=P_p=0\), this is allowed to be the zero row; there is no division by either derivative.

Let \(\mathbf e_{\mathrm{cof}}\) be the signed cofactors of \([M_g;\widetilde\ell_f]\). Their primitive common polynomial content is \(t u^2 E(t,u,w)\), where \(E\) has multidegrees \((3,6,3)\). Divide out this content and constant content as a polynomial operation to define \(\mathbf e_0\). We **retain the entire root locus \(E=0\)** separately. When \(E\ne0\) and the cofactor vector is nonzero, \(\mathbf e_0\) spans the kernel containing the actual supported \(e\). If the cofactor vector is zero at such a point, \(\mathbf e_0\) is also zero there.

Write \(B_0,B_C\) for the actual ordinary and marked full anchored moment matrices; in these bases their entries are the integrals against \(X^j\) and \(X^{j+1}\), respectively. The cross payments give the necessary tests:
\[
\begin{split}
E\,\Psi&=0,\qquad
  \Psi=\operatorname{pp}(\mathbf d_0^{\mathsf T} B_0\mathbf e_0),\\
K&=0,\qquad
  K=\operatorname{pp}\det[\,M_g;\mathbf d_0^{\mathsf T}B_0;
                                     \mathbf d_0^{\mathsf T}B_C\,].
\end{split}
\]
For the first, if both cofactor vectors are nonzero and \(E\ne0\), it is the ordinary cross payment on the actual supported models, up to nonzero scales. Otherwise the allowed product vanishes by construction. The second requires no rank assertion about \([M_g;\widetilde\ell_f]\). If \(\mathbf d_0\ne0\), both appended rows annihilate the genuine \(e\) by the original cross payments, and if \(\mathbf d_0=0\) both appended rows are zero. The determinant vanishes in either case. Here \(\operatorname{pp}\) removes only nonzero constant content; the replay uses a fixed common rational scale for the moment rows.

This yields \(\deg_{t,u,w}\Psi=(3,8,6)\), \(\deg_{t,u,w}K=(6,16,9)\). The algebraic content removal in \(\mathbf e_0\) has not canceled a possible actual rank-loss configuration.

## 3. Exact projection in both branches

The original causal commutator argument for five distinct middle clocks gives \(I_3=\int_0^1g J^3f=0\); otherwise a strict length-three path would force a complete adjacent equal-clock pair. The primitive integer polynomial \(H\) of this integral has multidegree \((2,3,1)\). The true reflected repeat marker gives the other exact gate
\[
R_r(u,w)=
\frac{16D_5(u w)-w^3(3w^2-15w+20)D_5(2u)}{w-2}=0 .
\]
It has formal \(w\)-degree four. There is no need to solve \(H\) for \(w\) or to assume its \(w\)-leader nonzero.

Define \(G=\operatorname{pp}\operatorname{Res}_w(R_r,H)\), and for \(A=E,\Psi,K\) define \(F_A=\operatorname{pp}\operatorname{Res}_w(A,H)\) and \(T_A=\operatorname{pp}\operatorname{Res}_u(F_A,G)\). The bivariate degrees of \(G,F_E,F_\Psi,F_K\) are respectively \((8,14),(9,13),(15,22),(24,37)\); the \(t\)-degrees of \(T_E,T_\Psi,T_K\) are \(230,386,632\). In particular any actual \(t\) belongs to the common zero set of \(T_K\) and at least one of \(T_E,T_\Psi\), including eliminated degree drops in the original gates.

The exact integer projection gcds are
\[
\begin{aligned}
\operatorname{pp}\gcd(T_K,T_E)&=P_{24}P_{30}^3P_{44}^{12}P_8^{12},\\
\operatorname{pp}\gcd(T_K,T_\Psi)&=P_{24}^4P_{30}^8P_{44}^{24}P_8^{24},
\end{aligned}
\]
where \(P_{24}=24t^2-9t+1,\ P_{30}=30t^2-10t+1,\ P_{44}=44t^2-12t+1\) are named by their quadratic leading coefficients, and the remaining polynomial of degree eight is
\[
P_8=14374800t^8-19819800t^7+12126400t^6-4286590t^5
     +956725t^4-138160t^3+12638t^2-672t+16 .
\]
All three quadratic discriminants are negative. The replay checks the full gcd identities and the irreducibility of \(P_8\) using full-degree squarefree reductions with factor degrees \([4,4]\) and \([2,6]\) at primes 13 and 29 respectively, with Rabin checks. Thus the sole possible real half-scale field is \(\mathbb Q[t]/(P_8)\).

## 4. The exceptional field does not solve the original gates

Use the simple root \(t=17\) of \(P_8\) modulo 19, with full degree retained. The polynomial \(G(t,u)\) has its full \(u\)-degree 14 with a unit leader, so any actual \(u\) is algebraic and integral at an extended place. The triple residue gcds \(G,F_K,F_E\) and \(G,F_K,F_\Psi\) are respectively \((u-14)^3\) and \((u-14)^4\). Hence the residue of \(u\) is necessarily 14 in either branch. No simple-root condition is imposed on these \(u\)-gcds.

At those \(t,u\) residues the original \(H\) is identically zero in \(w\). This is a real degeneration of the projected linear-in-clock test; we do not discard it or divide its lost coefficient. The actual original repeat-marker polynomial \(R_r\) still retains \(w\)-degree four with unit leader, so any actual \(w\) is integral at a further extended place. But the original \(R_r\) and \(K\) have common residue gcd one. This is a contradiction for every lift in this field, including these vanishing-coefficient cases.

This proves the stated pool-free one-repeat no-middle-pair exclusion. Applying the [mixed clock count](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-mixed-L13-exit-and-L12-hulls/README.md) and the sole-pair both-fresh exclusion leaves only mixed \(L=10,11\) in the nonuniform nonzero-pool branch. In any surviving mixed chart with exactly one repeated inlet there must now be a complete middle pair.

## Replay

The replay verifies the cofactor contents, the exact causal and support polynomials, all integer projection gcds and the irreducibility and unit-leader residue obstruction. It requires Python and python-flint. Measured cold exact replay: 22.160 s, exit 0.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
