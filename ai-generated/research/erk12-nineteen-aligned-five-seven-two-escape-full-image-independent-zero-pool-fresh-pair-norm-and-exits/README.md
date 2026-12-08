# An unordered fresh-pair norm and two one-fresh zero-pool exits

**Theorem.** In the independent fifth-head endpoint-marker chart with nonuniform square and all pooled cubic-head reads zero, suppose one actual first-seven inlet is fresh and the other has the genuine seventh repeat. The following two subcharts are impossible:

1. The two first half-clocks coincide in physical coordinates.
2. There is no cross-end singleton match and the two normalization scales are equal.

These are complete conditional exclusions of the stated two subcharts, not a claim that every one-fresh chronology is impossible. The method also yields a reusable exact polynomial fresh-pair gate when four remaining clock labels are recovered by the Cauchy inverse. The unrestricted real ERK12 interval remains **19--20**. Exact characteristic-zero arithmetic, not native Lean.

By the true reflected-transpose theorem one may interchange which inlet is fresh: it preserves the original full-image chart, the marker independence, and the zero pooled \(Bv\) property under the genuine nonzero scaling. We take the fresh direction to be forward. No arbitrary transpose or changing the scalar clock reference is used.

## 1. A compact polynomial test for an unordered pair of fresh harmonic clocks

Use \(D=D_5\). If the forward first half-clock is \(t\ne0\), the own paired clock is \(p=2t\), and its two fresh harmonic physical clocks are \(a,b\). They are distinct and avoid \(0,t,p\). In the notation of the [independent inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-general-compression-and-independent-inlet/README.md), their normalized labels are \(z=a/t,y=b/t\), and
\[
\rho=\frac{(2-z)(2-y)}{zy},\qquad h=1/z+1/y,\qquad
tD'(2t)=\rho(20t-2-h).
\]
Write \(S=a+b,\ P=ab\ne0\). Multiplying the last equation by \(P^2\) gives the exact pair condition
\[
K_f(t,S,P)=
tD'(2t)P^2-(4t^2-2tS+P)\big((20t-2)P-tS\big)=0.             \tag{1}
\]
This polynomial expression involves just the sum and product, not the order, of the two included roots.

Suppose the two actual fresh labels must belong to a given monic squarefree quartic \(N(X)=X^4+n_3X^3+n_2X^2+n_1X+n_0\). Let \(M\) be the usual companion multiplication matrix of \(X\) on the four-dimensional polynomial quotient by \(N\). On the six-dimensional second exterior power form its additive compound \(S_{\wedge}\), acting by \(M\mathbf x\wedge\mathbf y+\mathbf x\wedge M\mathbf y\), and its multiplicative compound \(P_{\wedge}\), acting by \(M\mathbf x\wedge M\mathbf y\). Over the splitting field of the four distinct roots, these are simultaneously diagonal in the exterior products of the eigenvectors. At the eigenvector for the unordered pair \(\{a,b\}\) their two eigenvalues are precisely \(a+b,ab\). Therefore
\[
\Phi_f(t,n_0,n_1,n_2,n_3)=
\det K_f(t,S_{\wedge},P_{\wedge})
\]
is the exact product over the six unordered root pairs of the six values of (1). In particular \(\Phi_f=0\) is necessary for the actual fresh pair even if the other roots are not arranged in numerical order.

This generic integer polynomial is generated exactly in the reusable checker: construct the two compounds from the symbolic monic companion and take the six-by-six determinant by its finite permutation formula. The replay checks degrees \((30,6,6,5,5)\) in \(t,n_0,n_1,n_2,n_3\), 1925 nonzero terms, and, importantly, total degree exactly six in the four quartic coefficients. Thus if \(n_i=N_i/N_4\) are the Cramer coefficients of a recovered monic quartic, multiplication by \(N_4^6\) clears all the coefficient denominators, giving an exact necessary polynomial gate. This denominator is nonzero at the actual parameter by monicity and the earlier Cauchy inverse proof. No pair-sum division or assumption that all pair sums are distinct is used; the exterior-compound construction treats all six pairs together.

## 2. No cross-end match and equal normalization scales

In the one-fresh no-cross zero-pool chronology the early active labels are all seven distinct labels, with one completed forward pair, two completed reverse pairs, and four unmatched early singletons. The four initial half/paired labels \(t,p=2t,r=1-u,q=1-2u\) are distinct and nonfixed. By the [four-half-clock Cauchy reconstruction](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit/README.md), they uniquely determine the remaining monic quartic \(N\) by the five fixed residues. Its roots are the two fresh forward labels, the reverse repeat, and the silent root.

Use the exact same five Cramer numerator polynomials \(N_i(t,u)\) as in that theorem, and substitute \(N_i/N_4\) into the fresh norm of §1, clearing by \(N_4^6\). The checker constructs this integer polynomial of bidegrees \((78,48)\) and 3871 terms. Let \(F_f(t,u)\) be its primitive integer normalization. The reverse repeat already gives the exact guarded resultant gate \(F(u,t)\) of that theorem, of bidegrees \((32,36)\) in \(t,u\). Thus both gates must vanish.

If the actual normalization scales are equal, \(u=t\), the two diagonal univariate polynomials have degrees 126 and 68. The replay computes their exact integer polynomial gcd. Its primitive normalization is exactly
\[
\left(\frac{D(2t)}{4t-1}\right)^3
\left(\frac{D(t)}{2t-1}\right)^4 .
\]
It has degree 28. These quotient factors are actual polynomials and are nonzero at any actual parameter of this chart, since its two forward initial labels \(t,2t\) are nonfixed. Hence the two necessary gates cannot have a common actual root. This completely excludes the no-cross equal-scale one-fresh case by polynomial gcd, with no specialization assumptions.

The general unequal-scale no-cross case still has the above necessary two-variable gates, but is not excluded by this argument.

## 3. Shared physical first half-clock: an exact irreducible univariate gate

Suppose now the single early reverse singleton coincides with the forward first half-clock, so \(r=t\). Then \(u=1-t,\ p=2t,\ q=2t-1\) with both scales nonzero. Write the actual reverse repeated physical label as \(c=1-uw\), where \(w\notin\{0,1,2\}\) in the reverse normalization. The four distinct known active labels \(t,p,q,c\) are all nonfixed. The remaining two forward fresh harmonic labels, the one new middle active pair label, and the lone silent site form the roots of a monic quartic \(N\).

The same zero-pool Cauchy identity holds for the full eight-label hull. But using the four known labels in this chronology, its known part is now
\[
J_4=(X-t)(X-2t)(X-(2t-1))(X-(1-(1-t)w)).
\]
As before the fixed remainder \(Z=42X^2(1-X)^2D'/J_4\bmod D\) has degree exactly four and the actual \(N\) is its monic normalization. Use the five Cramer determinants of the multiplication matrix of \(J_4\) modulo \(D\), with the same fixed right-hand column, and a common integer normalization. Their parameter bidegrees in \(t,w\) are now \((16,4)\), since each known-hull column has degrees at most \((4,1)\) and the determinant uses four of them. The last Cramer numerator is nonzero at every actual parameter.

Apply the fresh norm of §1 to these Cramer polynomials and clear by its proven degree six. The exact polynomial gate has degrees \((126,24)\) and 2875 terms. At the same time the true reverse repeat marker equation gives
\[
R_r(t,w)=\left[\frac{16 D((1-t)w)-w^3(3w^2-15w+20)D(2(1-t))}{w-2}\right]_{\rm prim}=0.
\]
The division is exact and \(w-2\ne0\). Taking the exact polynomial resultant in \(w\) of this quartic with the fresh gate yields a nonzero integer polynomial in \(t\), of degree 552 (a direct degree bound is \(4\cdot126+24\cdot5=624\)). A common finite root implies its vanishing even at any special leading-coefficient drop, by the formal resultant construction.

The replay divides that resultant exactly in \(\mathbb Q[t]\) by \(D(2(1-t))^{24}\); this factor is nonzero at an actual parameter because \(D(2(1-t))=-D(q)\). The quotient has degree 432, and taking its primitive integer part \(P_{432}\) gives the only remaining necessary univariate gate \(P_{432}(t)=0\).

Its irreducibility is checked by exact finite-field factorizations, Fermat/Frobenius irreducibility of each factor, and the subset-sum degree intersection as in the preceding packets. The prime partitions are
\[
\begin{array}{c|l}
19&2,15,80,111,224\\
23&2,2,7,18,52,56,138,157\\
31&1,10,36,109,109,167 .
\end{array}
\]
The degree intersection sizes are 32, 10, and finally 2, leaving only \(\{0,432\}\). All factor products and degree-preserving reductions are checked. Thus the one irreducible number field of degree 432 accounts for every actual \(t\), without assuming its quartic leading coefficient generic.

## 4. An exact early square compatibility test independent of the unknown amplitude scale

Before using the good place, we derive a useful necessary condition for this shared-half chronology. It uses the genuine pure square and actual early harmonic amplitudes, not a numerical trial of the middle entries.

Rescale the original pure \(v\) by the common nonzero scalar \(t^3/v_3\). In these units the actual forward harmonic polynomial is \(X^2(p-X)\): it gives \(t^3\) at the first half-clock, and its actual first own-paired amplitude is \(-4t^3\). Thus the four prescribed original early \(v\)-reads at the four distinct labels \(t,p,a,b\) are known nonzero numbers \(L_x\),
\[
L_t=t^3,\quad L_p=-4t^3,\quad L_a=a^2(p-a),\quad L_b=b^2(p-b).
\]
The rescaled genuine square still has form \(v^2=vR(X)+D(X)Q(X)\) on nondirty nonendpoints, with \(R\) cubic and \(Q=\kappa(X-\eta)\), \(\kappa\ne0\). The rescaling is a mathematical change of variables, not a modification of the tableau.

By the genuine reflected harmonic reserve and the nonzero relation \(v^\dagger\propto v\), the three specific reflected \(v\)-reads in the same original units, at its first half \(t\), own paired clock \(q\), and repeat \(c\), are \(K L'_x\) for a single nonzero unknown scale \(K\), where
\[
L'_t=u^3,\qquad L'_q=-4u^3,\qquad L'_c=(1-c)^2(c-q).
\]
All six prescribed normalized amplitudes are nonzero by the inlet and zero-pool census.

At the shared half-clock \(t\), the two actual nonzero \(v\)-peers are distinct roots of the actual quadratic square. Their product is \(-D(t)\kappa(t-\eta)\). This yields the nonzero, now clock-determined ratio
\[
\ell\coloneqq\kappa/K=-\frac{t^3u^3}{D(t)(t-\eta)}.
\]
No additional relation at the silent site is inferred from this equality.

At each of the four prescribed forward reads, the actual square now determines the cubic value
\[
 R(x)=L_x-K\ell\,D(x)(x-\eta)/L_x .
\]
Let \(R_0,R_1\) be the unique cubic interpolants in the four distinct labels of \(L_x\) and \(-\ell D(x)(x-\eta)/L_x\), respectively. The actual cubic equals \(R_0+K R_1\). At each of the two remaining prescribed reflected reads \(x=q,c\), the same actual square instead gives
\[
R(x)=K L'_x-\ell D(x)(x-\eta)/L'_x .
\]
Define the two clock-determined pairs
\[
A_x=R_0(x)+\ell D(x)(x-\eta)/L'_x,\qquad
B_x=R_1(x)-L'_x,\qquad x=q,c .
\]
The actual common scale must satisfy \(A_x+K B_x=0\) at both labels. In particular the following necessary scalar determinant is zero:
\[
                         A_q B_c-A_c B_q=0.                 \tag{3}
\]
This formulation does not require reducing or assuming the integrality of the unknown scale \(K\), or dividing by either \(B_x\). Every division in defining the coefficient determinant is guarded by actual nonzero amplitudes, fixed-polynomial values and distinct clock labels.

## 5. Complete good reduction rejects all shared-half candidates

Prime 71 admits the simple root \(t=28\) of the irreducible \(P_{432}\), with its degree preserved. Fix that good place of the one parameter field (extend the Hensel embedding if needed). The reverse repeat quartic has ascending coefficient list \((8,64,25,53,57)\), so its leading coefficient is a unit and every actual \(w\) is integral when extending the place to its field.

The exact gcd of this quartic with the fresh norm gate at \(t=28\) is \((10,1)\) in ascending coefficients. Thus the only possible residue of \(w\) is 61. These checks cover all roots of that quartic in the residue algebraic closure, not just the roots found in the base field. The four known early labels \(t,p,q,c\) then have values \(28,56,55,15\); their distinctness, nonfixed values, and two nonzero scales are checked. The Cramer leading coefficient is a unit, giving the actual integral recovered monic quartic with reduction
\[
N(X)=X^4+X^3+56X^2+26X+9\pmod {71}.
\]
Its four simple roots are precisely \(48,50,54,60\) in the base field, checked by their product. They are disjoint from all early and fixed labels. Every actual fresh pair and silent root must reduce to one of these roots, since the quartic is monic integral at the chosen place. The actual distinct roots remain distinct in this residue chart because the reduced quartic is squarefree.

The exact fresh condition (1) is checked on **all six** unordered pairs of these roots. Its only qualifying pair is \(\{48,50\}\). The silent root can consequently be either 54 or 60, the other remaining root being the new active clock. For each possibility all denominators of the exact square coefficient determinant of §4 are units in the residue check. The two exact determinant values (3) are
\[
\begin{array}{c|c|c}
\{a,b\}&\eta&A_qB_c-A_cB_q\pmod {71}\\\hline
\{48,50\}&54&16\\
\{48,50\}&60&40 .
\end{array}
\]
Both are nonzero, contrary to the necessary exact zero at every actual candidate. The undetermined scale \(K\) was not reduced or assigned a value: the determinant relation involves only the guarded, integral clock quantities. The contradiction excludes the entire shared-half one-fresh zero-pool subchart.

Both stated subcharts are thus closed. The generic pair norm and its exact Cramer substitution can be reused in the other fresh-inlet chronologies. The checker imports the already pinned no-cross both-repeat gate generator for identical four-clock Cramer arithmetic, rather than maintaining a second copy.

    sha256sum -c SHA256SUMS
    set -o pipefail
    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff -u replay.expected.txt -
