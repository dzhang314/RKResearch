# Uniform both-repeated inlets: the entire zero three-step pairing branch

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart with uniform square \(v^2=vR(c)\), \(\deg R\le3\), and suppose **both** genuine first-seven inlets repeat. Define \(I_3\) to be the paid three-step scalar pairing of their grade-four zero-inlet seeds. We exclude the entire branch \(I_3=0\), including both possibilities for its linear coefficient in the forward repeated clock. In particular any surviving both-repeat chart must have a genuine complete middle pair at one end and a nonzero three-step pairing. This is a scoped exclusion, not an unrestricted stage-count increase: real ERK12 remains **19--20**. Exact written proof and arithmetic replay, not native Lean.

## 1. Two genuine repeat inlets and the rank-three condition

Use the [actual independent inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-general-compression-and-independent-inlet/README.md). Put
\[
p=2t,\quad a=tz,\qquad r=1-u,\quad q=1-2u,\quad c=1-u w ,
\]
where \(t,u\ne0\) are the two half scales and \(z,w\notin\{0,1,2\}\) are the normalized repeated harmonic clocks. The uniform active census makes the six active labels \(t,p,a,r,q,c\) distinct. There are four genuine inactive peers at \(p,a,q,c\).

Normalize \(R(t)=t^3,R(p)=-4t^3,R(r)=k,R(q)=-4k\), \(k\ne0\). Write \(\mathscr R=\Delta R\) for the integer Lagrange interpolation numerator on the four labels \(t,p,r,q\), with distinct-label Vandermonde \(\Delta\ne0\). The actual harmonic reads and repeated marker ratios give
\[
\begin{aligned}
G_f&=\mathscr R(tz)-\Delta t^3 z^2(2-z)=0,\\
G_r&=\mathscr R(1-u w)-\Delta k w^2(2-w)=0,\\
R_f&=\frac{16D(tz)-z^3(3z^2-15z+20)D(2t)}{z-2}=0,\\
R_r&=\frac{16D(uw)-w^3(3w^2-15w+20)D(2u)}{w-2}=0 .
\end{aligned}
\]
Here \(D=D_5\), and both displayed repeat quotients are exact polynomials of degree four in their respective normalized clock variables. The physical reflected ratio uses \(D(1-X)=-D(X)\).

The true harmonic equations \(G_f,G_r\) are affine in \(k\). Strip the earned nonzero factors \(t^3(z-1)\) and \(tu(w-1)\), respectively, and integer content to obtain \(G_{f0},G_{r0}\). With
\(\mathcal C=(t+u-1)(t+2u-1)(2t+u-1)(2t+2u-1)\ne0\)
the primitive resultant quotient
\[
S_0=\operatorname{pp}\frac{\operatorname{Res}_k(G_{f0},G_{r0})}
 {tu\mathcal C}
\]
has multidegree \((4,4,2,2)\) in \(t,u,z,w\). Its vanishing is necessary, without division by a coefficient of one of the affine \(k\)-equations.

Since the uniform inactive hull has only five physical inactive positions, the four early completed pairs leave at most one complete middle pair. The [sparse-endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-sparse-endpoint-exclusion/README.md) and earlier two-pair requirement for rank four therefore imply that the actual once-advanced pairing \(G_A\) has rank exactly three.

In the anchored basis \(X^j\) at the forward end and \((1-X)^i\) at the reflected end, the two true repeat model hyperplanes have row functionals proportional to
\[
\ell(s,h)_j=\frac{s^j[16h^j-2^jh^3(3h^2-15h+20)]}{s h(h-2)},
\quad j=1,\ldots,5 .
\]
Every division is exact, with nonzero common denominator in the original chart. Indeed the true repeat model is the scalar equation at the repeated clock and the first pair with ratio \(M(h)=h^3(3h^2-15h+20)/16\). Both rows \(\ell_f=\ell(t,z)\), \(\ell_r=\ell(u,w)\) are nonzero.

The anchored full once-advance matrix \(B_J\) has entries \(i!j!/(i+j+2)!\) and is invertible. Rank three of its restriction to the two four-dimensional hyperplanes says exactly that its right null model \(B_J^{-1}\ell_r^{\mathsf T}\) belongs to the forward hyperplane. Thus
\[
H=\operatorname{pp}(\ell_f B_J^{-1}\ell_r^{\mathsf T})=0 ,
\]
a polynomial of multidegree \((4,4,3,3)\) in \(t,u,z,w\). The replay verifies the anchored inverse directly.

## 2. The true three-step pairing and its potentially degenerate linear equation

The forward and reflected genuine grade-four zero-inlet seeds have, up to nonzero scales, scalar models
\[
 f(X)=X(X-t)(X-p)(X-a),\qquad
 g(X)=(1-X)(X-r)(X-q)(X-c).
\]
Their actual three-step payment is \(\int_0^1 g J^3 f\), since the total grade \(4+3+4=11\) is paid at order twelve, and original strictness and prefix/suffix zeros remove all outside-middle terms. Thus the hypothesized zero payment is exactly
\[
I_3=\operatorname{pp}\left(\int_0^1g(X)J^3f(X)\,dX\right)=0.
\]
This is a primitive integer polynomial of multidegree \((3,3,1,1)\) in \(t,u,z,w\), obtained by rational integration. We do not assume that its coefficient of \(z\) is nonzero. The following projections handle that degeneration explicitly.

## 3. Exact characteristic-zero projection leaves just two fields

Eliminate the normalized forward repeat variable \(z\) with the linear polynomial \(I_3\):
\[
A=\operatorname{pp}\operatorname{Res}_z(R_f,I_3),\quad
B=\operatorname{pp}\operatorname{Res}_z(S_0,I_3),\quad
C_0=\operatorname{pp}\operatorname{Res}_z(H,I_3).
\]
Their multidegrees in \(t,u,w\) are \((14,12,4),(8,10,4),(11,13,6)\). They all vanish at the actual \(t,u,w\), even if \(I_3\) loses its formal linear coefficient.

Now eliminate \(t\), rather than \(w\) first:
\[
F_1(u,w)=\operatorname{pp}\operatorname{Res}_t(A,B),\qquad
F_2(u,w)=\operatorname{pp}\operatorname{Res}_t(B,C_0).
\]
These bivariate polynomials have degrees \((236,88),(214,92)\). Their exact integer resultants in \(w\), respectively with \(R_r\), have degrees 1,120 and 1,024 in \(u\). Their primitive integer gcd is exactly of degree 420. More precisely write \(I_3=I_0(t,u,w)+zI_1(t,u,w)\), and form
\[
P=\operatorname{pp}\operatorname{Res}_w
\left(\operatorname{Res}_t(I_0,I_1),R_r\right).
\]
This much smaller polynomial has degree 70 and factors into two simple irreducible polynomials \(P_{14},P_{56}\) of degrees 14 and 56. The exact gcd of the two large resultants is **\(P^6\)** up to sign. The replay checks this integer identity exactly; merely observing a loss of the coefficient of \(z\) would not have been sufficient. Neither factor is a discarded guard.

The two smaller polynomials are irreducible over \(\mathbb Q\), verified by full-degree squarefree residue partitions and their Rabin irreducibility tests (the degree-56 factor is already irreducible modulo 13). Every actual solution must lie in one of these two number fields for \(u\).

## 4. Both lost-linear-coefficient residue strata fail their original equations

For \(P_{14}\) take its simple root \(u=7\) modulo 13. The original repeat polynomial \(R_r\) retains full degree four in \(w\); its common gcd with \(F_1,F_2\) is \(w-4\). Thus any actual \(w\) is algebraic and integral at a place above this chosen number-field place, with forced residue 4. At these \(u,w\), \(A,B,C_0\) all retain their full degrees 14,8,11 and their common gcd is \(t^2\), so \(t\) is integral and reduces to zero. We do **not** reject this residue just because the original half scale was nonzero.

Instead evaluate the original \(z\)-equations \(R_f,S_0,H,I_3\) at these residues. The first three retain their full degrees 4,2,3, and \(I_3\) is identically zero. Their common \(z\)-gcd is one. The full degree of \(R_f\) already makes actual \(z\) integral; hence a common characteristic-zero solution cannot exist. This excludes the whole degree-14 factor, including its lost-linear-coefficient case.

For \(P_{56}\) use its simple root \(u=14\) modulo 17. The same full-degree \(R_r\) and \(F_1,F_2\) force \(w=14\) by their common linear gcd. With these residues all three \(t\)-polynomials retain degrees 14,8,11 and have common gcd \((t-11)^3\), so \(t\) is integral with forced residue 11. Again \(I_3\) is identically zero at that reduction. The other original \(z\)-polynomials retain degrees 4,2,3 and have common gcd \(z-16\), giving integral \(z\) with forced residue 16. Finally the two original harmonic \(k\)-polynomials \(G_{f0},G_{r0}\) retain degree one and their common gcd is \(k-3\). Hence \(k\) is integral with residue 3. These are all algebraic extensions of the chosen place; no reduced nonzero-coordinate assumption is used.

## 5. The degree-56 field violates the true inactive Cauchy rank

Use the [uniform inactive hull theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-uniform-hull-and-hidden-endpoint/README.md). The five distinct inactive labels include the four genuine prior paired clocks \(p,a,q,c\). Therefore their monic hull has form \(H_5=J_4(X-\eta)\) with
\[
J_4=(X-p)(X-a)(X-q)(X-c).
\]
The true weighted inactive Cauchy identity requires
\[
R H_5\equiv-\sigma K\pmod D,\qquad
K=42X^2(1-X)^2D',\qquad \sigma\ne0.
\]
It follows that the three columns in the residue space modulo \(D\),
\[
\mathscr R J_4,\quad X\mathscr R J_4,\quad K,
\]
must be linearly dependent. This remains necessary for every degree of \(R\) and does not require the unknown fifth inactive label or residue constant to be integral.

At the degree-56 place established above the integer numerator \(\mathscr R\) reduces to \([7,3,13,2]\) in ascending coefficients. The three-column matrix modulo \(D\) is exactly
\[
\begin{pmatrix}
1&1&14\\
10&15&1\\
13&11&2\\
13&2&11\\
13&3&3
\end{pmatrix}\pmod {17},
\]
of rank three. The leading divisor of \(D\) is a unit there. This contradicts the characteristic-zero zero-minor requirement, excluding the entire degree-56 factor.

The two factors exhaust the exact projected gcd. Thus every uniform both-repeat chart with actual zero three-step pairing is impossible. By the already proved exact grade-four commutators, a surviving both-repeat chart must have a nonzero three-step pairing and the sole complete middle pair must be adjacent and at one end; this is the remaining separate branch.

## Replay

The exact FLINT replay verifies the marker and interpolation guard quotients, the anchored inverse, the rational integral, the two nested integer resultants, their exact gcd identity with the sixth power of the smaller degeneracy resultant, the two irreducibility certificates, all original residue polynomials and leading-degree guards, and the final inactive rank obstruction. Measured read-only Dot cloud exact cold runtime 5m18.618 s, exit 0.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
