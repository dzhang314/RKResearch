# Two causal clock collisions, the all-cross fresh exit, and the singular middle pairing

**Scope.** Retain the full ordinary-image, independent fifth-head endpoint-marker, width-nineteen real ERK12 chart, in the nonuniform square and zero pooled \(Bv\) branch of the [Cauchy hidden-pairing theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-cauchy-hidden-pairing/README.md). The middle physical sites are 8 through 12. All seven active labels have exactly two distinct nonzero \(v\)-peers, and the one silent nondirty nonendpoint label \(\eta\) is nonfixed; all eight labels avoid the five roots of \(D_5\). Each genuine first-seven inlet is either the fresh harmonic inlet or the genuine repeat described in the [independent inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-general-compression-and-independent-inlet/README.md).

We prove three new results.

* In any such chart, **nonsingularity of the once-advanced middle pairing forces two disjoint consecutive equal-clock pairs entirely inside the five middle positions**. The argument is a general causal commutator argument and uses neither the unknown clock amplitudes nor determinants of their numerical values.
* In the both-fresh case, an overlap of all three singleton labels across the two inlets is impossible, for either shared or distinct physical first-half clocks. This eliminates the only remaining zero-pool fresh chronology that could contain both of the required middle pairs.
* Consequently, using the earlier complete both-repeat exclusions, every still possible independent-marker zero-pool chart has a **rank-three** once-advanced middle pairing. Its degeneracy has a single simple scalar expression in the two inlet parameters, provided below. In particular the condition holds even for the remaining one-fresh/no-cross unequal-scale case.

The new exclusion is of entire scoped chronologies, not the unrestricted ERK12 lower bound. The unrestricted real interval remains **19--20**. Written algebraic proof and exact integer/number-field replay, not native Lean.

## 1. A causal commutator on the five middle sites

Let \(U,V\) denote the two four-dimensional spaces of grade-five prefix-zero and suffix-zero columns restricted to the five middle sites. Their actual restrictions have rank four by the Cauchy hidden-pairing theorem, without any pairing-nonsingularity assumption. Write \(A_M,C_M,B_M\) for the actual middle strict triangular, clock-diagonal and invertible weight-diagonal blocks. The paid scalar model of the once-advanced mixed pairing is
\[
G_A=\left(\int_0^1 g(X)\,Jf(X)\,dX\right)_{g,f}
=V^{\mathsf T}B_M A_M U,\qquad Jf(X)=\int_0^X f(Y)\,dY.
\]
Here and below matrices of the spaces use any bases. Suppose \(G_A\) has rank four. Necessarily \(A_M\) has rank four. Since \(A_M\) is a strict \(5\times5\) lower triangular matrix, its four subdiagonal entries are nonzero. Its first four source columns and last four receiver rows form an invertible matrix. Consequently the first four rows of \(U\) and the last four rows of \(V\) have rank four.

Let \(z_f\) be the actual nonzero middle restriction of the pure grade-six forward hidden column from the hidden-pairing theorem. It spans the annihilator of \(V^{\mathsf T}B_M\). Its first middle entry is nonzero: otherwise the invertible last-four-row restriction of \(V\), with the nonzero individual weights, would force \(z_f=0\).

The independent inlet theorem supplies a genuine grade-four prefix-zero seed \(u\). The three columns \(u,Cu,Au\) belong to the grade-five prefix-zero space and are linearly independent there, because their scalar models are independent. They remain independent on the middle restriction. Consider the genuine grade-six column
\[
w=(AC-CA+A^2)u.
\]
Its scalar model vanishes identically, by the polynomial identity \(J(Xf)-XJf+J^2f=0\). It vanishes throughout the first seven sites by strictness and diagonal clock multiplication. Thus its pairing against every suffix-zero grade-five column vanishes by the paid grade \(6+5\) identity (order twelve). The product is supported only in the middle, so \(w|_M\) is a multiple of \(z_f\). Its first middle entry is zero by strictness, whereas the corresponding \(z_f\) entry is nonzero. Hence \(w|_M=0\), i.e.
\[
(A_MC_M-C_MA_M+A_M^2)u|_M=0.                       \tag{1}
\]

Let \(j\) be the first nonzero middle entry of the seed \(u\), indexing the five middle sites by \(1,\ldots,5\). We have \(j\le2\): if both first two entries vanished, then the three independent columns \(u,Cu,Au\) would all vanish there, and their restrictions to the first four sites would lie in a space of dimension at most two. This contradicts injectivity on \(U\) of that restriction. Read (1) at site \(j+1\). The \(A_M^2\) term is zero there because \(A_Mu\) vanishes through site \(j\), and the other two terms have just one possible source entry. We obtain
\[
a_{j+1,j}(c_j-c_{j+1})u_j=0.
\]
The subdiagonal and seed factors are nonzero. Hence \(c_j=c_{j+1}\). This is a consecutive equal-clock pair among the first three middle sites.

Apply the identical proof in the genuine reflected order, whose strict matrix is the weighted reflected transpose and whose clocks are the complemented original clocks. It gives a consecutive equal-clock pair among the last three middle sites. The two pairs cannot overlap: overlap would force three distinct physical positions with the same label, contrary to the local two-peer census. Thus at least two complete active pairs lie in the middle, and both are consecutive. The silent label cannot occur in such a pair.

This argument only used the actual rank four of both spaces, a paid grade-six pure hidden annihilator and an independent grade-four seed with its two marks, plus the two-peer census. In particular it did not require nonsingularity of the unadvanced pairing \(G_0\).

In the zero-pool chart the number of completely new active labels in the middle is
\[
n=2-\tfrac12(s_f+s_r)+l,
\]
where \(s_f,s_r\) are the numbers of early singleton occurrences (three for a fresh end, one for a repeat), and \(l\) is their cross-end overlap count. The complete middle pairs are exactly these \(n\) labels. In a one-fresh chart \(n=l\le1\), so (1) excludes nonsingular \(G_A\). In a both-fresh chart \(n=l-1\) and \(1\le l\le3\), so nonsingular \(G_A\) would force \(l=3\). We now exclude that chronology without assuming nonsingularity.

## 2. A scale-free affine compatibility at three common harmonic labels

Let \(t\) be the forward first-half clock, \(r=1-u\) the reflected first-half clock in physical coordinates, and \(p=2t,\ q=1-2u\) the two completed first-pair clocks. Both \(t,u\) are nonzero. When both inlets are fresh, their singleton sets each have three labels, consisting of their first-half clock and two new harmonic labels. All four early active labels within one inlet are distinct. Neither completed first-pair label \(p,q\) can occur anywhere else because its two physical peers are already used.

Suppose all three singleton labels coincide as sets across the two inlets. Normalize \(v\) globally so its forward harmonic reads have the values
\[
F(x)=x^2(p-x).
\]
This includes the value \(t^3\) at the first-half clock. The reflected harmonic reads have values \(K G(x)\), where \(K\ne0\) and \(G(x)=(1-x)^2(x-q)\). These two reads are the two actual nonzero peers of every common singleton label. In this zero-pool chart their true square is \(v^2=vR+D_5(c)\kappa(c-\eta)\), \(\kappa\ne0\). Vieta's product of the two distinct roots therefore requires, at every common label,
\[
L(x):=\frac{F(x)G(x)}{D_5(x)}=-\frac{\kappa}{K}(x-\eta).     \tag{2}
\]
All denominators here are nonzero by the nonfixed-label census. Set \(B(X)=F(X)G(X)\). Equation (2) says that \(B/D_5\) is affine on the three common labels. It is a condition on clocks alone, not on any choice of amplitudes or of the silent root.

The [fresh pair norm theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-fresh-pair-norm-and-exits/README.md) gives the necessary fresh-marker polynomial for any pair of new physical harmonic clocks \(a,b\), with sum \(S=a+b\) and product \(P=ab\):
\[
K_t(S,P)=tD_5'(2t)P^2-(4t^2-2tS+P)\bigl((20t-2)P-tS\bigr)=0.    \tag{3}
\]
The reflected pair uses \(K_u\) at its complemented physical pair.

## 3. Shared physical first-half clock

First suppose \(t=r\), so \(u=1-t\). The singleton sets both equal \(\{t,a,b\}\). Write \(H_2=X^2-SX+P\) for the monic pair hull and \(H_3=(X-t)H_2\). All early distinct active labels have hull
\[
H_E=(X-t)(X-2t)(X-(2t-1))H_2.
\]
It has degree five; the remaining two active labels and the silent label have a monic cubic hull \(H_{\rm new}\).

The fixed-root Cauchy theorem requires \(H_EH_{\rm new}\) to be a nonzero scalar multiple of \(42X^2(1-X)^2D_5'\) modulo \(D_5\). Hence the coefficient matrix in the five-dimensional residue space modulo \(D_5\) of
\[
H_E,\ XH_E,\ X^2H_E,\ X^3H_E,\ 42X^2(1-X)^2D_5'
\]
has zero determinant. Call its primitive integer numerator \(F_0(t,S,P)\). Similarly, (2) requires the coefficient matrix of \(D_5,XD_5,B\) modulo the **monic** common-clock hull \(H_3\) to have zero determinant. Call its primitive integer numerator \(E_0(t,S,P)\). The replay computes the latter by ordinary leading-in-\(X\) monic polynomial division, not by multivariate monomial-order division.

By (3) the two marker polynomials
\[
A=K_t(S,P),\qquad B_0=K_{1-t}(2-S,1-S+P)
\]
also vanish. Compute the integer resultants
\[
R=\operatorname{Res}_P(A,B_0),\quad
Q=\operatorname{Res}_P(A,F_0),\quad
Z=\operatorname{Res}_P(A,E_0).
\]
Their bidegrees in \(t,S\) are respectively \((20,4),(44,8),(32,8)\). Thus the actual \(t,S\) would be a common zero. But
\[
\operatorname{Res}_S(R,Q),\quad \operatorname{Res}_S(R,Z)
\]
are nonzero univariate integer polynomials of degrees 336 and 272, whose exact polynomial gcd is the constant 2097152. They have no common complex root, which excludes this case. No division by an unknown resultant coefficient is used.

## 4. Distinct physical first-half clocks

Now suppose \(t\ne r\), so the common singleton set must equal \(\{t,r,a\}\) for a third label \(a\) distinct from both. The forward new harmonic pair is \(\{r,a\}\); the reflected new pair is \(\{1-t,1-a\}\). The first four known distinct active labels have hull
\[
J_4=(X-t)(X-2t)(X-(1-u))(X-(1-2u)).
\]
The same fixed-root Cauchy equations as in the [four-known-clock reconstruction](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit/README.md) determine the remaining monic quartic hull \(N\) through the jointly scaled integer Cramer vector \(N_i(t,u)\). In particular its leading numerator \(N_4\ne0\), and
\(\mathcal N(t,u,a)=0\), where \(\mathcal N(t,u,X)=\sum_i N_i(t,u)X^i\).

Define the following integer polynomials in \(t,u,X\):
\[
A(t,u,X)=K_t(r+X,rX),\qquad
B_0(t,u,X)=K_u(2-t-X,(1-t)(1-X)).
\]
By (3) they vanish at \(X=a\). At the same point the affine compatibility (2) gives zero for the polynomial
\[
\begin{split}
&(B(t)D_5(r)-B(r)D_5(t))(t-X)D_5(X)\\
&\qquad -(B(t)D_5(X)-B(X)D_5(t))(t-r)D_5(r).
\end{split}
\]
The displayed numerator is exactly divisible by \((X-t)(X-r)(t-r)\). Since all these factors are nonzero at the actual \(X=a\), its quotient \(E(t,u,X)\) also vanishes there. It has multidegree \((5,5,4)\).

The three first resultants, eliminating \(X\), are
\[
P_0=\operatorname{Res}_X(A,B_0),\quad
G=\operatorname{Res}_X(\mathcal N,A),\quad
F=\operatorname{Res}_X(A,E).
\]
Their bidegrees are \((14,14),(36,24),(30,18)\) respectively. The two second resultants \(\mathcal R=\operatorname{Res}_u(P_0,G)\) and \(\mathcal R'=\operatorname{Res}_u(P_0,F)\) are nonzero integer polynomials of degrees 808 and 636. Their exact gcd, up to a nonzero integer constant, is
\[
t^{56}H(t)^8,\qquad
H(t)=528t^4-528t^3+180t^2-24t+1=D_5'(2t)/20 .
\]
In particular we do not discard the derivative-zero case as a nonzero guard: it is a genuine remaining algebraic stratum. Because \(t\ne0\), this stratum is the only one left.

The quartic \(H\) has its full degree and is irreducible modulo 5 (verified by the degree-four finite-field irreducibility test), hence is irreducible over \(\mathbb Q\). Work in the number field \(\mathbb Q[T]/H(T)\). In this field the exact univariate gcd in \(u\) of \(P_0,G\) has degree two, and its squarefree radical has degree one. Its radical divides the following polynomial in the same number field:
\[
tu(t+u-1)(2t+2u-1)(t+2u-1)(2t+u-1)
D_5(t)D_5(2t)D_5(u)D_5(2u).
\]
Every factor of this guard is nonzero in the actual chart: \(t,u\) are nonzero, the four known early labels are pairwise distinct, and none is a fixed root. For the reflected fixed-label factors use \(D_5(1-X)=-D_5(X)\). Therefore no root of that gcd is an actual \(u\). This exact number-field computation also deals with all repeated roots and any eliminated-degree drop at \(H=0\).

Both nested-resultant arguments use only the implication from an actual common root to vanishing of the specialized Sylvester determinant, which remains valid if a leading coefficient specializes to zero. No claim conversely equates all resultant roots with actual clocks. The arithmetic is exact in characteristic zero, with only the small quartic irreducibility check in a finite field.

This excludes every both-fresh chronology with three cross matches, including all possible shared-half or distinct-half arrangements.

## 5. The remaining once-advanced pairing has rank exactly three

For the still-open zero-pool fresh chart, §1 and §§3--4 force \(G_A\) singular. The both-repeat chronology has already been excluded by the [shared-half](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-shared-half-exit/README.md) and [distinct-half](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit/README.md) arguments. Thus every still possible independent-marker zero-pool tableau must have singular \(G_A\).

This singularity can be used without a large four-by-four determinant. The anchored scalar polynomials at either end are the two five-dimensional spaces with physical bases \(X^j\) and \((1-X)^i\), \(1\le i,j\le5\). The full once-advanced pairing in these bases is the invertible matrix
\[
\mathcal B_{ij}=\int_0^1(1-X)^i J[X^j]\,dX
=\frac{i!j!}{(i+j+2)!}.
\]
The replay verifies its determinant and inverse exactly. Each four-dimensional model space is the kernel of a single nonzero linear form on its anchored space. In the forward fresh case it is \(\ell_f=(j p^{j-1}-\rho\delta_{j1})_{j=1}^5\), using the fresh-inlet parameter \(\rho\). In the forward repeat case it is \((a^j-Mp^j)_{j=1}^5\), where \(a\) is the repeated harmonic clock and \(M=D_5(a)/D_5(p)\). The reflected forms \(\ell_r\) are obtained by complementing the clocks and using the reflected inlet parameters in the basis \((1-X)^i\).

Restriction of a nondegenerate five-dimensional pairing to two hyperplanes has rank at least three. It is singular precisely when
\[
\boxed{\ell_f\,\mathcal B^{-1}\ell_r^{\mathsf T}=0.}       \tag{4}
\]
Indeed the right annihilator of the reflected hyperplane in the full forward coefficient space is the line spanned by \(\mathcal B^{-1}\ell_r^{\mathsf T}\); a nonzero kernel of the restricted pairing is exactly its containment in the forward hyperplane. Thus the singularity has **rank exactly three**, and (4), affine in each fresh derivative parameter, is a low-degree necessary equation even for the remaining unequal-scale no-cross one-fresh chart. It is not yet an exclusion of that chart.

## Replay

The standalone arithmetic replay uses python-flint 0.9.0 and the pinned earlier Cramer-vector generator in the distinct-half both-repeat packet. It computes all integer resultants and gcds directly, without modular CRT reconstruction or an unknown-coefficient reduction. The small quotient-field gcd is likewise exact. The causal commutator and rank deductions are algebraic proofs in §§1 and 5.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
