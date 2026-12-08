# A reverse first-half clock cannot be the new forward harmonic clock in the one-fresh zero-pool chart

**Theorem.** Retain the nonuniform square and zero pooled cubic-head branch of the independent fifth-head endpoint marker in real nineteen-stage ERK12. Suppose the forward first-seven inlet is fresh and the reflected inlet has a seventh repeat. Then the reflected first half-clock cannot coincide with either of the two new forward harmonic clocks.

Together with the [shared-half exit](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-fresh-pair-norm-and-exits/README.md), this excludes **every cross-end singleton match** in the one-fresh/one-repeat zero-pool chronology, in either physical orientation by the genuine reflected-transpose theorem. The same earlier packet also excludes no-cross equal normalization scales; the no-cross unequal-scale case remains separate. The unrestricted real ERK12 interval remains **19--20**. Exact characteristic-zero result with bounded polynomial replay, not native Lean.

The proof uses a quadratic fresh-pair test, not the larger six-pair norm, since one of the two harmonic labels is already known as the opposite half-clock. Two exact bivariate parameter gates produce a finite univariate candidate field census. A collision obstruction and a scalar square-compatibility resultant reject the two remaining irreducible fields.

## 1. Known four half/paired labels and a quadratic fresh test

Use \(D=D_5\). The forward and reflected scales are \(t,u\ne0\); their physical half-clocks are \(t,r=1-u\) and own paired clocks \(p=2t,q=1-2u\). Suppose the reflected half-clock \(r\) coincides with a new forward harmonic physical clock, rather than with the original half-clock \(t\). Each single-clock peer count is the exact two-active-peer census of the [independent marker theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-cauchy-hidden-pairing/README.md). Thus the four labels \(t,p,r,q\) are distinct and nonfixed. Also \(r\ne0\) because a fresh harmonic nonzero amplitude cannot be at physical origin in its own forward scale.

The other forward fresh harmonic label is denoted \(b\), and the reverse repeat is \(c=1-u w\), \(w\notin\{0,1,2\}\). These are distinct from each other and from the four initial labels: an overlap with a reverse completed pair would create a forbidden third peer. The six early distinct active labels are \(t,p,r,q,b,c\). The middle contains one new active double label and the sole silent site \(\eta\), at two other distinct nonfixed labels.

As in the [four-half-clock Cauchy gate](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit/README.md), the hull
\[
J_4=(X-t)(X-2t)(X-(1-u))(X-(1-2u))
\]
of those initial four labels determines the full monic remaining quartic \(N\). It is the monic normalization of \(42X^2(1-X)^2 D'(X)/J_4(X)\bmod D\) by the five fixed residues. Its roots are \(b,c,\eta\) and the new active label, all distinct and nonfixed. Reuse the exact five common Cramer numerator polynomials \(N_i(t,u)\) of that theorem, of bidegrees \((8,8)\), so the actual
\[
                 N(X)=\frac{\sum_{i=0}^4 N_i X^i}{N_4},
                 \qquad N_4\ne0.
\]
All the guards arise from the original label census and monicity.

The actual forward fresh pair in this chart is \(\{r,b\}\). The exact fresh marker relation, in the pair sum and product form of the [fresh pair theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-fresh-pair-norm-and-exits/README.md), is
\[
K_f(t,S,P)=tD'(2t)P^2-(4t^2-2tS+P)((20t-2)P-tS)=0 .
\]
Here \(S=r+b,\ P=rb\). Hence the **quadratic** polynomial in \(X\)
\[
T_f(t,u,X)=K_f(t,r+X,rX)
\]
vanishes at the actual \(b\). It has coordinate degree bounds \((5,2,2)\) in \((t,u,X)\). In particular the two polynomials \(N,T_f\) have a common finite root. The primitive integer normalization of the resulting exact formal polynomial resultant
\[
G(t,u)=\left[\operatorname{Res}_X
     \left(\sum_{i=0}^4 N_i(t,u)X^i,\ T_f(t,u,X)\right)\right]_{\rm prim}
\]
therefore vanishes. The checker constructs it and verifies degrees \((36,24)\) and 925 nonzero terms. The bound follows directly from the four-by-two formal resultant and the Cramer bidegrees. No leading coefficient of \(T_f\) is assumed nonzero under an arbitrary actual specialization; any common finite root forces the formal determinant zero.

The reflected repeat at \(c\) gives the other exact primitive guarded half-scale gate of the four-half-clock theorem, \(\overline F(t,u)=F(u,t)\), of bidegrees \((32,36)\). It is the resultant of the reverse repeat quartic and the reflected remaining-quartic test, after dividing the nonzero \(D(2u)^4\) factor. Thus both
\[
                        G(t,u)=\overline F(t,u)=0           \tag{1}
\]
are necessary conditions. In particular no pair-sum norm over all six pairs is used for this chronology.

## 2. A bounded exact resultant and its complete guarded factor census

Form the integer polynomial
\[
                         A(t)=\operatorname{Res}_u(G,\overline F).
\]
Its formal Sylvester size is \(24+36=60\), with parameter degree bound \(36\cdot36+32\cdot24=2064\). The replay reconstructs the exact integer determinant by modular resultants and coefficient-wise CRT, as in the preceding no-cross both-repeat proof. If \(\|L\|_1\) denotes the sum of absolute values of all integer coefficients of a polynomial, each coefficient of the resultant is bounded in absolute value by
\[
B=60!\,\|G\|_1^{36}\|\overline F\|_1^{24}.
\]
This follows by bounding each of the determinant's products of shifted coefficient polynomial norms. The exact computed bound has bit length 9347. The checker uses 154 distinct proven primes near \(2^{61}\), skipping any prime that would drop a formal \(u\)-degree, so that each modular resultant is exactly the reduction of the original determinant. The product of used primes has bit length 9395 and is greater than \(2B\). Centered CRT therefore determines the **exact integer** resultant, of degree 2064.

Its exact division over \(\mathbb Q[t]\) by
\[
D(t)^{56}D(2t)^{56}
\]
has zero remainder and leaves degree 1504. Both divided factors are actual nonzero guards (the known half and paired labels avoid fixed roots). The primitive quotient factors into degree 340 and degree 1164, each multiplicity one, with the exact factorization product checked. There are no other candidate factors.

For characteristic-zero irreducibility, the replay verifies exact factor-degree partitions at the following primes, including finite-field irreducibility of every listed factor by Frobenius gcd/power conditions. For degree 340:
\[
\begin{array}{c|l}
19&2,5,65,268\\
23&1,1,1,1,2,12,12,14,21,21,31,223\\
29&4,4,59,273\\
37&1,1,3,3,46,140,146
\end{array}
\]
whose subset degree intersection sizes are 16,14,4,2. For degree 1164:
\[
\begin{array}{c|l}
19&1,2,3,4,6,9,18,47,51,159,864\\
31&8,10,69,327,353,397\\
37&3,22,315,411,413
\end{array}
\]
whose intersection sizes are 544,16,2. In each case the final intersection is precisely \(\{0,\deg\}\), proving irreducibility by Gauss's lemma. The finite-field factor products and preservation of the whole polynomial degrees are also checked. Thus there are two irreducible parameter fields to test, not a collection of merely numerical candidate clocks.

## 3. Degree 340: the two intended distinct roots would have identical residue projectors

The degree-340 polynomial has a simple root \(t=21\bmod23\) with its degree preserved, as the replay checks. The irreducible characteristic-zero parameter field therefore admits a place with this reduction. In this place both necessary equations (1) retain their full \(u\)-degrees 24 and 36, respectively. Their unit leaders ensure that any actual common \(u\) is algebraic and integral at the extended place. Their exact residue gcd is \((21,1)\) in ascending coefficient order, forcing \(u=2\bmod23\) in any extension.

The four known initial labels \(t,p,r,q\) reduce to \(21,19,22,20\), all distinct and nonfixed. Both scales and the cross label \(r\) are nonzero there, the fixed polynomial is simple, and the Cramer leader \(N_4\) is a unit. Thus the actual monic \(N\) is integral at this place. Its residue has ascending coefficients
\[
                         (16,2,10,19,1).
\]
The checker verifies that this quartic is squarefree and coprime to \(D\). The exact gcds of it with both the fresh quadratic test \(T_f(X)\) and the physical reverse repeat test \(R_r(u,(1-X)/u)\) are the same linear polynomial \(X+19\).

A collision merely modulo a prime is not a characteristic-zero conclusion. Instead, use the same exact adjugate argument as in the [both-repeat collision exit](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit/README.md). In the actual rank-four polynomial quotient by the monic simple \(N\), the two multiplication matrices \(M_f,M_r\) associated with those two tests have integral coefficients at this place. There is one required actual fresh harmonic root \(b\) of the first and a distinct required reverse repeat root \(c\) of the second. In a splitting eigenbasis the two multiplication matrices are diagonal, and their adjugate product is exactly zero: at each root coordinate at least one of the two products of the other three values includes a zero at \(b\) or \(c\). This remains true if either test has additional actual roots (then its adjugate may itself be zero).

In the checked residue algebra, however, \(N\) is simple and the two tests each vanish at precisely the same single root, so both adjugates are nonzero at that coordinate and their product is nonzero. Monic quotient arithmetic and adjugates commute with reduction, contradicting the required exact zero product. This rejects the entire degree-340 parameter field.

## 4. A scale-free square determinant for the harmonic-cross chronology

We next derive the exact necessary equation used for the other factor, before specializing any parameter.

Rescale the pure \(v\) so the forward known harmonic values are \(X^2(p-X)\), the first half-clock amplitude \(t^3\), and the first own paired amplitude \(-4t^3\), as in the previous shared-half square test. At the four distinct prescribed forward labels \(t,p,r,b\), write the actual four nonzero values as \(L_x\). Explicitly,
\[
L_t=t^3,\quad L_p=-4t^3,\quad
L_r=r^2(p-r),\quad L_b=b^2(p-b).
\]
The reflected three prescribed amplitudes in the same original units, at \(r,q,c\), are some common nonzero scale \(K\) times \(L'_x\), where
\[
L'_r=u^3,\quad L'_q=-4u^3,\quad L'_c=(1-c)^2(c-q).
\]
The rescaled actual square on nondirty nonliteral sites is \(v^2=vR+D Q\), with \(R\) of degree at most three and \(Q=\kappa(X-\eta)\), \(\kappa\ne0\).

The two actual distinct values at the shared harmonic label \(r\) are roots of the same true square, so their product is \(-D(r)\kappa(r-\eta)\). All appearing factors are nonzero. Define
\[
\tau\coloneqq-\frac{L_r u^3}{D(r)},\qquad
\ell\coloneqq\kappa/K=\frac{\tau}{r-\eta}.
\]
Let \(R_0,P_0,P_1\) be the three cubic interpolants at the four prescribed forward labels of \(L_x,\ D(x)x/L_x,\ D(x)/L_x\), respectively. The original square at those labels gives
\[
R=R_0-K\ell(P_0-\eta P_1).
\]
At the two other prescribed reverse reads \(x=q,c\), the same actual square gives
\[
R(x)=K L'_x-\ell D(x)(x-\eta)/L'_x.
\]
Multiply the two resulting linear equations in \(K\) by the actual nonzero \(r-\eta\). Their constant and scale coefficients are
\[
\begin{aligned}
\widetilde A_x(e)&=(r-e)R_0(x)+\tau D(x)(x-e)/L'_x,\\
\widetilde B_x(e)&=-\tau(P_0(x)-eP_1(x))-(r-e)L'_x,
                                      &&x=q,c .
\end{aligned}
\]
They are affine polynomials in the candidate silent variable \(e\); their only denominators are from the fixed distinct forward interpolation nodes and prescribed nonzero \(L,L'\) and \(D(r)\). The actual \(K\) must satisfy two equations at \(e=\eta\), hence
\[
\boxed{E(e)=\widetilde A_q(e)\widetilde B_c(e)
          -\widetilde A_c(e)\widetilde B_q(e),\quad E(\eta)=0.}             \tag{2}
\]
This is a polynomial condition of degree at most two in \(e\), independent of the unknown amplitude scale. It needs no division by an unknown \(\widetilde B\) and no integrality assumption on \(K\) or \(\kappa\). Multiplication by \(r-\eta\) also avoids the need to split the remaining two-root hull in a residue field.

### A related determinant requiring no nonsingularity for the remaining no-cross branch

In the no-cross one-fresh chronology the four forward prescribed amplitudes and three reflected ones occur at seven distinct active labels. For fixed clock data and candidate silent root \(e\), the seven actual square equations are linear in the seven unknowns consisting of the four coefficients of \(R\) and \(K,\kappa,\ell=\kappa/K\). Explicitly at every forward prescribed read the equation is
\[
R(x)+\kappa D(x)(x-e)/L_x=L_x ,
\]
and at every reflected prescribed read it is
\[
R(x)-K L'_x+\ell D(x)(x-e)/L'_x=0 .
\]
Let \(\Delta\) be the determinant of that seven-by-seven coefficient matrix, and let \(N_K,N_\kappa,N_\ell\) be the column-replacement determinants for its corresponding three unknowns. The adjugate identity gives \(N_K=\Delta K,\ N_\kappa=\Delta\kappa,\ N_\ell=\Delta\ell\) at every actual solution; this statement also holds when \(\Delta=0\). Since \(\kappa=K\ell\), a necessary clock-only equation is
\[
                       N_\kappa\Delta-N_KN_\ell=0 .
\]
It is therefore valid without assuming or reducing the unknown amplitude scales or the determinant \(\Delta\). This is a prospective additional gate for the still-open unequal-scale no-cross case, not a claim of its exclusion.

## 5. Degree 1164: the square determinant rejects the entire silent-root hull

The degree-1164 factor has a simple root \(t=11\bmod19\), with its whole degree preserved. Choose that place of the irreducible parameter field. Both necessary polynomials in \(u\) retain their formal degrees, so every actual \(u\) is integral there, and their exact residue gcd \((12,1)\) forces \(u=7\bmod19\).

The four initial labels \(t,p,r,q\) reduce to \(11,3,13,6\), all distinct and nonfixed. Their two scales, cross label and Cramer leader are units, and the fixed polynomial is simple. The residue monic remaining quartic \(N\) has ascending coefficients \((0,11,8,3,1)\), is squarefree and coprime to \(D\). Its gcd with the fresh quadratic is \(X+11\), and with the actual physical reverse repeat test is \(X\). Thus every actual residue candidate has \(b=8,c=0\). There is no division by a physical zero at \(c\); its reflected harmonic amplitude \((1-c)^2(c-q)\) is nonzero. All six early labels are distinct and nonfixed, and the repeated-root normalizing quartic has unit leader.

Divide \(N\) by its two forced distinct factors \(X-b,X-c\); the monic remaining two-root hull \(H_{\rm new}\) has ascending coefficients \((1,11,1)\). It is squarefree and disjoint from the early and fixed labels, and the direct exact Cauchy inverse of the six-label hull recovers the same monic quadratic. Thus the actual monic two-root hull is integral at the chosen place, with this reduction. Every possible silent root \(\eta\) is integral and reduces to a root of this quadratic in the residue algebraic closure.

The exact checker constructs (2) by the preceding interpolant values and its affine coefficient arithmetic. The forward interpolation node differences and every prescribed amplitude divisor are nonzero at this place. It gives
\[
                       E(e)=12e^2+6e+10\pmod {19}.
\]
The exact resultant of \(E\) with the entire monic \(H_{\rm new}\) is \(17\bmod19\), nonzero. Thus no root of the reduced quadratic in any residue extension can satisfy the necessary actual square equation (2). This excludes the entire degree-1164 parameter field, without ever assigning or reducing the unknown scale \(K\).

All branches of the stated noninitial harmonic cross are excluded, with no assumption of a nonsingular middle pairing or any numerical root ordering. By genuine reflection the other physical orientation is also covered. Together with the earlier shared-half result this closes all one-fresh cross matches.

The standalone replay imports the pinned Cramer and fresh test helpers from the earlier two packets; it constructs and bounds its exact resultant anew, rather than reading saved candidate polynomials. It requires python-flint for exact arithmetic.

    sha256sum -c SHA256SUMS
    set -o pipefail
    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff -u replay.expected.txt -
