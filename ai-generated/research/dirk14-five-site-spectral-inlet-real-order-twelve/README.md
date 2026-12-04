# A degree-five obstruction turned into a construction

The [previous order-thirteen obstruction](../dirk14-sixteen-mark-thirteenth-order-fixed-geometry-exclusion/README.md) gives three simultaneous requirements on six early marked stages. Each failed strongly on the original inlet. Here is an actual real twenty-stage DIRK tableau for which all three hold. Its ordinary order is exactly twelve. This repairs a necessary condition for using the additional adjoint row at order thirteen; it does not establish that the row annihilates the full ninth-size space, or improve the order-fourteen stage bound.

## Construct a moment functional before choosing the stage marks

Fix the physical scale \(s=.923664805205\). Among the six early marked clocks, one is \(s\); denote the other five by \(r_i\), with nonzero marks \(f_i\). They are distinct and avoid \(0,s\). With shifted Legendre polynomials \(L_j\), define
\[
 \pi(X)\coloneqq\prod_{i=1}^{5}(X-r_i),\qquad
 \nu(p)\coloneqq\sum_{i=1}^{5}\frac{r_i p(r_i)}{f_i\pi'(r_i)},\qquad
 \chi(X)\coloneqq\frac{L_6(X)+L_7(X)}{L_6(s)+L_7(s)}.
 \tag{1}
\]
A nonzero common multiple of \(\nu\) gives the same construction. Write \(Jp(x)=\int_0^x p(t)\,dt\). Introduce the linear operator from \(P_4\) to \(P_5\)
\[
 K_s V\coloneqq
 \frac{J[X(X-s)V](X)-\chi(X)J[X(X-s)V](s)}{X(X-s)} .
 \tag{2}
\]
Here \(P_d\) is the mathematical space of polynomials of degree at most \(d\). Since \(\chi(0)=0,\chi(s)=1\), the quotient is a polynomial; the denominator in \(\chi\) does not vanish.

The three inputs in the veto are \(P=X(X-s)V,\ Q=(X-s)q\) with \(q\in P_2\), chosen so \(P+fQ=0\) at the six marks. A singleton column handles the hidden coordinate. At the five sites other than \(s\), \(q(r_i)=-r_i V(r_i)/f_i\). The leading coefficient of the degree-four interpolant to these five numbers is \(-\nu(V)\). If that coefficient vanishes, its degree-three coefficient is \(-\nu(XV)\). Thus precisely the \(V\) in \(\ker\nu\cap\ker(\nu\circ X)\) are allowed. This subspace has dimension three, since the nodes are distinct and all \(r_i/f_i\) are nonzero.

The adjusted primitive in the original veto is exactly \(X(X-s)K_sV\). Its marked correction, which vanishes at \(s\), has degree at most four precisely when it is \((X-s)\) times a cubic interpolating \(-r_i(K_sV)(r_i)/f_i\) at the other five sites. Hence the *three* leading coefficients vanish if and only if there exist \(\alpha,\beta\) satisfying
\[
                \nu(K_sV)=\alpha\nu(V)+\beta\nu(XV)\qquad(V\in P_4).
 \tag{3}
\]
This equivalence is pure linear algebra; no actual RK tableau is presumed during this step.

## Enforce the two original Lobatto marks and chronological stage eight

Take \(\alpha=-.1236,\beta=-.0493\). In (3) solve for the six moments of \(\nu\) through degree five, normalizing \(\nu(1)=1\). The resulting five-by-five rational matrix is nonsingular. Two of the five old sites are prescribed by the Lobatto inlet, namely \(r_1=(1-u)s,\ r_2=us,\ u=(5-\sqrt5)/10\), with \(f_1=(1+\sqrt5)s^4/1800,\ f_2=(1-\sqrt5)s^4/1800\).

Let \(D\) be the monic cubic whose three roots will be the remaining physical marked clocks at stages seven through nine. The two constraints
\[
       \nu((X-r_1)(X-r_2)D)=0,\qquad
       \nu((2X-s)D)=0
 \tag{4}
\]
are linear in the coefficients of \(D\). The first gives \(\nu(\pi)=0\), where \(\pi=(X-r_1)(X-r_2)D\); so five-node interpolation recovers the chosen moments through degree five, not only through four. The second is the ratio condition on the two prescribed marks: \(r_1f_2=-r_2f_1\), and \(\nu((X-r_1)D)=-\nu((X-r_2)D)\). Recover the individual physical marks by
\[
     f(r)\coloneqq \frac{s^4\nu(D)}{1800}\frac{r}{\nu(\pi/(X-r))}.
 \tag{5}
\]
At \(r_1,r_2\) this fixes not just their ratio but their original scale. Thus the realized inverse-mark functional (1) is a nonzero multiple of the one solving (3).

The cubic pencil in (4) has rational coefficients because \((X-r_1)(X-r_2)=X^2-sX+s^2/5\). Set its seventh-stage root to \(sa\); then \(D(sa)=0\) determines the free coefficient rationally in \(a\). The two further roots are quadratic over \(\mathbb Q(a)\). At stage seven, as in the [original sixteen-site construction](../dirk14-single-defect-sixteen-mark-real-order-twelve/README.md), determine the two cubic corrections from the diagonal equation. At stage eight impose the actual determinant of its three vanishing-input columns and their prescribed extensions. Because of (5) this determinant on either chronological branch belongs to the same quadratic field. The product of the two conjugate determinants, after exact cancellation, has numerator a nonzero rational constant times the square of a square-free degree-18 polynomial. The replay computes this with rational polynomial arithmetic, not interpolation of floating-point coefficients.

The degree-18 factor changes sign between .86643149 and .86643151. On its isolated root near .8664314982824 the quadratic discriminant is positive, all divisions in the original chronological expressions are nonzero, and the determinant on the opposite branch has magnitude greater than ten. Thus the chosen determinant is exactly zero. The original two predecessor input rows have a nonzero two-by-two minor. This gives a genuine causal eighth stage, not an alias. The normalized marked clocks at stages seven through nine are approximately \(.8664315,\ .14601,\ -2.7143\). The large negative clock is admissible for a real DIRK tableau.

## Complete and check an actual tableau

Retain the [sixteen-site scalar quadrature](../dirk14-single-defect-sixteen-mark-real-order-twelve/README.md), but now the ninth mark is prescribed by (5). At the five known sites \(r_1,r_2,s,r_7,r_8\) interpolate quartics \(U(t)=T(t)/f(t)\) and \(V(t)=f(t)\). At the ninth site \(c\) with mark \(f\) take
\[
 \kappa\coloneqq\frac{f^2-fV(c)}{T(c)-fU(c)},\qquad S\coloneqq\kappa U-V .
 \tag{6}
\]
The denominator is nonzero; \(\kappa\in(9.36090,9.36091)\cdot10^{-9}\). At the terminal clock take the positive-square-root branch of \(z^2+S(1)z-\kappa T(1)=0\). The third unmarked measured clock is the root of \(T\) near .785166; set the quartic leading coefficient \([X^4]L=-2300000\). The seven marked interpolations determine \(F,L\) and hence \(G=F^2+SFL-\kappa T L^2\), exactly as in the predecessor. The remaining nine roots of \(G\) are real, simple, and distinct from the old seven; they are isolated separately by sign changes in intervals of radius \(10^{-6}\) near .05128507, .08614937, .16562071, .30795228, .34918736, .49415597, .63483350, 1.11335550, and 1.57939790. The sixteen marked clocks have pairwise separation greater than .03075. Nineteen weights are nonzero: fourteen positive and five negative. The scalar quadrature is exact through degree thirteen; the first, second and third powers of the mark give zero moments through degrees ten, seven and two, respectively, by the partial-fractions and cardinal identities in the predecessor.

Use the nine original low-action constraints, then the same complete and restricted terminal adjoint corrections as in the predecessor. All required physical minors are nonzero, including the actual through-six and through-seven basis minors of dimensions nine and twelve. The rows remain lower triangular. The proof of ordinary order twelve is therefore precisely the predecessor's product and extension induction: its only numerical hypotheses were the low-action fits, nonzero pivots and the stated quadrature identities, all earned here. The original quintic interpolation is also repeated independently of (3) for \(q=1,X,X^2\), checking all six values for each.

`tableau.tableau()` returns \(\mathbf c,\mathbf b,\mathbf f,\mathbf h,A\) first. Run `python -B replay.py` with python-flint and the hash-pinned predecessor alongside this folder (or set `RK_RESEARCH_DIR` to the common parent). The 7,813 direct original-tree evaluations through twelve have absolute defect enclosures less than \(1.06\cdot10^{-219}\). At size thirteen, the tree with a three-leaf star and a seven-leaf star as children has defect in \((-.000000283193,-.000000283192)\). This is a mathematical construction with exact arithmetic and real root isolation, not a Lean-native result.
