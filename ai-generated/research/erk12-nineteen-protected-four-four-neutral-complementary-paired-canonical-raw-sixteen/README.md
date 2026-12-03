# The canonical later-Q raw cannot be original stage 16

Retain the original real width-19, strictly explicit, ordinary order-twelve, neutral complementary four/four hypotheses of the [paired nonliteral ingress](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-nonliteral/README.md), with both positive \(Q\)-root accessories at the early raw pairs 4/5 and 6/7, an actual canonical \(w=P(q)\) peer at the later \(Q\)-clock, and \(hA\ne0\). Then the canonical late raw \(R\) at the later \(Q\)-clock cannot be physical 16.

The [tail restriction](../erk12-nineteen-protected-four-four-neutral-complementary-nonliteral-tail/README.md) then puts the last two honest \(P\)-scores \(d,e\) at 17 and 18. We first show that the actual first honest score \(a\) is physical 12; then a linear consistency test excludes all six orders at 13–15. The remaining cases in which 16 is a \(P\)-score are not covered.

## 1. The first honest score is physical 12

As in the neighboring [honest-16 proof](../erk12-nineteen-protected-four-four-neutral-complementary-paired-honest-sixteen-remaining/README.md), use \(C,H,I\) as stage labels for the third honest \(P\)-score \(c\), the honest later \(Q\)-score \(q\), and the sixth exterior raw. Write \(x=1-e,\ y=1-d,\ v=1-c,\ t=1-q,\ z=Y_I\) for their reflected clocks (with \(R,H\) both reflected \(t\)). The exterior clock is distinct from \(v,t,y,x\). Let \(K_\xi=A_{\xi,a}\) be the true selector taps at the honest scores \(\xi=c,q,d,e\), and set
\[
 B_\xi\coloneqq\beta_\xi(1-\xi)^2K_\xi/2,
\]
where \(\beta_\xi\) is its ordinary Lobatto weight. These \(K_\xi\) are fixed by the first-score primitive, independently of the order considered.

Since stage 16 is \(R\), the [nonstationary slope law](../erk12-nineteen-protected-four-four-neutral-complementary-nonstationary-tail-law/README.md#1-the-two-final-scores-are-the-adjacent-original-rows-17-and-18) gives
\[
 2y(t-x)\tau^2+\bigl[2t(y-x)+xy\bigr]\tau+xt=0,\qquad
 \chi=1+2\tau(y-x)/x,\qquad
 E(s)=s/3+\tau(2y/(3x)-1)(s-x).
\tag{1}
\]
Here \(hA=h\tau(Y-x)\), \(\gamma=bYA\), and \(\gamma_d=\beta_d y^2(1-\chi^{-1})/2\), while \(\gamma_e=\gamma_{19}=0\). In particular \(\chi\ne0\).

The [three original first-score moment comparisons](../erk12-nineteen-protected-four-four-neutral-complementary-paired-nonstationary-adjacent/README.md#1-three-genuine-adjoint-reads-at-the-first-honest-score-fix-a-scalar-decoder) use only \(h_a=0\), the absence of \(K\) at \(a\), and the ordinary fixed quadrature. They are therefore also valid with \(R=16\). Projecting by the quadratic \((Y-v)(Y-t)\) as in the [exterior-tap proof](../erk12-nineteen-protected-four-four-neutral-complementary-paired-honest-sixteen-exterior-tap/README.md) gives
\[
 \chi\gamma_I A_{I,a}(z-v)(z-t)
     =B_d(y-v)(y-t)+\chi B_e(x-v)(x-t).
\tag{2}
\]
The right side is a unit in the quadratic algebra of (1) over the fixed Lobatto splitting field, verified for every ordered choice of the five fixed clocks in the replay below. This proves the actual tap \(A_{I,a}\ne0\), including the possibility of \(I\) before \(a\) until it is ruled out by strictness. The two late \(q\)-peers and all three other positive ordinary scores also follow \(a\), so \(a=12\). Thus \(C,H,I\) have exactly the six original orders at 13–15.

## 2. Solve the actual suffix from each internal column

Solve the same three first-score moments at the reflected nodes \(v,t,z\). As in the [selector construction](../erk12-nineteen-protected-four-four-neutral-complementary-paired-honest-sixteen-p-thirteen/README.md#1-actual-selectors-from-the-first-a-column) this gives the two affine functions
\[
 \begin{aligned}
 \mathcal C(z)&=\frac{2[(B_d/\chi)(y-t)(y-z)+B_e(x-t)(x-z)]}{K_c(v-t)},\\
 \mathcal Q(z)&=\frac{2[(B_d/\chi)(y-v)(y-z)+B_e(x-v)(x-z)]}{t-v}.
 \end{aligned}
\tag{3}
\]
The same proof gives \(h_c=\mathcal C(z)/(v-z)\) and \(Z_H=K_q(t-z)/\mathcal Q(z)\). Both numerators in (3) are nonzero at the actual \(z\): \(h_c\ne0\) on the full \(P\)-fibre, and \(\mathcal Q(z)/(t-z)=h_R A_{R,a}\ne0\) by the true later-\(Q\) tap. This step does not use the physical order of \(H,R\). We do not specialize \(\tau\) to the honest-16 slope.

As in the previous proof, normalize the equations by \(\mu_i=h_i\) at \(C,I,R,d,e\) and \(\mu_H=1\). Thus \(\widehat A_{ij}=\mu_i A_{ij}/\mu_j\), and \(\widehat b_j=b_j/\mu_j,\ \widehat h_j=h_j/\mu_j,\ \widehat\gamma_j=\gamma_j/\mu_j\). This gives \(\widehat h_C=\widehat h_I=\widehat h_R=\widehat h_d=\widehat h_e=1,\ \widehat h_H=0\). The nonzero \(\widehat b\) entries in these six positions are at \(C,H,d,e\); specifically \(h_d=-\beta_dy^2/\chi,\ h_e=-\beta_e x^2\). With \(s_j\) the reflected clock of \(j\), one has \(\widehat\gamma_j=(\widehat b_js_j^2+\widehat h_j)/2\).

Keep the three actual lower-triangular entries among the internal ordered rows \(C,H,I\) arbitrary. After subtracting internal-successor contributions from the exact \(bYA,\ bY^2A,\ hA\) rows, the remaining three reads into each internal column \(j\) are
\[
 \begin{pmatrix}
 0&\widehat b_d y&\widehat b_e x\\
 0&\widehat b_d y^2&\widehat b_e x^2\\
 1&1&1
 \end{pmatrix}
 \begin{pmatrix}\widehat A_{Rj}\\\widehat A_{dj}\\\widehat A_{ej}\end{pmatrix}
 =
 \begin{pmatrix}
 \widehat\gamma_j\\ \widehat b_js_j^3/3+\widehat h_jE(s_j)\\
 \widehat h_j\tau(s_j-x)
 \end{pmatrix}
 -
 \sum_{\substack{i \text{ internal}\\i>j}}
    \begin{pmatrix}\widehat b_i s_i\\\widehat b_i s_i^2\\\widehat h_i\end{pmatrix}
       \widehat A_{ij}.
\tag{4}
\]
The terminal contributes zero to these rows. The first two equations solve the \(d,e\) entries, since \(x,y\) are distinct nonzero clocks and \(\widehat b_d,\widehat b_e\ne0\). The third then gives the entry from \(R\). This neither sets an internal tap to zero nor divides by one. At the actual \(R\)-column, only \(d,e\) contribute; the first two right-hand entries are \(1/2,E(t)\); the replay verifies that their solution satisfies the third equation by (1). The normalized \(e,d\) tap follows from \(\widehat b_e x\,\widehat A_{ed}=\widehat\gamma_d\).

## 3. Impose the forward and corrected reflected readings

Take the original \(Z_6\in E_6,Z_7\in E_7\) with normalized \(R,H\) values \(1,Z_H\). Compensate each \(h\)-read by minus the Lagrange cardinals at \(t\) on \(z,v,y,x\) for \(Z_6\), or \(z,y,x\) for \(Z_7\); all other coordinates are zero. Its degree-at-most-six scalar polynomial \(P_m\) interpolates the **unscaled** values at the seven honest nodes. The [membership and scalar model argument](../erk12-nineteen-protected-four-four-neutral-complementary-paired-honest-sixteen-p-thirteen/README.md#1-actual-selectors-from-the-first-a-column) remains unchanged. At \(a\), both actual advances are zero. Thus the [forward relations (4)](../erk12-nineteen-protected-four-four-neutral-complementary-paired-honest-sixteen-remaining/README.md#2-five-requirements-on-the-same-three-unknowns) apply without change: the grade-six input's advance at \(C,H\) gives two affine relations, and the grade-seven input's advance at \(H\), calibrated at \(a,C\), gives the third. In particular the observed read at \(C\) is not guessed.

For the two remaining affine equations use \(r_2=\gamma YA-\gamma Y^2/4\in K+hP_2\). Write \(\widehat k_H=1,\ \widehat k_R=-Z_H\) for the nonzero \(K\) generator on the late peers; it is zero at \(C,I,d,e\). The normalized \(d,e\) values of \(r_2\) are \(L_0(y-x),0\), where \(L_0=\tau y^2/(4x)\), by the same original \(e,d\) computation as for honest 16. Its observed value \(\widehat r_{2,H}\) at \(H\) fixes the actual \(K\) coefficient, since \(\widehat h_H=0\). Hence the expressions
\[
 \frac{\widehat r_{2,j}-\widehat r_{2,H}\widehat k_j-L_0(s_j-x)}
            {(s_j-y)(s_j-x)}
       \quad(j=C,I,R)
\tag{5}
\]
are equal. Use \(C-I\) and \(I-R\). In contrast with the honest-16 calculation, \(\widehat r_{2,H}\) can involve internal and \(R\) taps; it is computed by the original sum \(\sum_i\widehat\gamma_i s_i\widehat A_{iH}-\widehat\gamma_Hs_H^2/4\), not by a fixed suffix formula.

## 4. The exact two-variable elimination

For a fixed orientation and internal order, each of the five equations is affine in the three internal taps. An actual solution forces every four-row minor of the three tap coefficients and the constant term to vanish. Give the abscissa \(z\) its full domain: it is not reduced or assumed algebraic.

Multiplying each row by
\[
             \mathcal C(z)\mathcal Q(z)(z-v)(z-y)(z-x)
\tag{6}
\]
makes it polynomial of degree at most six in \(z\). To see the bound, only \(\widehat b_C\) is nonconstant among the nonzero ordinary weights, with linear numerator and denominator \(\mathcal C\). The right-hand sides of (4) have degree at most two after multiplication by \(\mathcal C\); the extra degree can arise at the moving \(I\) through \(E(z)\) or \(\tau(z-x)\). The forward rows use only the internal entries. Their normalized \(I\)-values are constants divided by \((z-v)(z-y)(z-x)\) or \((z-y)(z-x)\). Their normalized \(H\)- and \(C\)-values have one linear denominator, and the unscaled honest model values also have just one linear denominator and linear numerator. The \(C\)-model value cancels its \(v-z\) pole when divided by \(h_c\). The calibration at \(C\) for the grade-seven advance introduces only \(1/h_c\) times an internal advance. Thus (6) clears the three forward rows with degree at most five. In (5) at \(I\), multiplication by \(\mathcal C\) leaves degree at most three before its quadratic denominator is removed. At \(C\) or \(H\) only the successor contribution from \(I\) can introduce a new factor of \(z\), so the numerator after \(\mathcal C\) has degree at most two. At \(R\) the already computed \(\widehat r_{2,R}\) is constant; the correction \(\widehat r_{2,H}Z_H\) introduces the single additional denominator \(\mathcal Q\) and at most one more numerator degree. This gives the bound six.

The fixed splitting field and fifteen Galois orientation representatives are the explicit ones in the [honest-16 proof](../erk12-nineteen-protected-four-four-neutral-complementary-paired-honest-sixteen-remaining/README.md#the-fixed-splitting-field-and-orientation-count). Adjoin a formal \(\tau\) modulo the monic version of (1) to that field. No irreducibility hypothesis on the quadratic is needed: each scalar inverse is calculated from, and requires, its nonzero quadratic norm, so it remains valid at either root. In particular the inverse in (2) is checked this way before the chronology is used. For each orientation and internal order the replay evaluates all five minors at 25 guarded rational values, thereby reconstructing the polynomials of degree at most 24, and verifies two further evaluations independently of interpolation. Strip only affine factors from \(\mathcal C,\mathcal Q,z-v,z-y,z-x,z-t\), each guarded at the actual \(z\). A pair of remaining polynomials has unit gcd by the Euclidean algorithm with checked inverses in the same quadratic algebra. These 90 checks cover all 120 ordered real tuples and both possible slopes for each tuple. Thus no admissible \(z\) can make all the required minors zero.

### Replay

Run from this directory with Python 3 and python-flint (tested with 0.9.0):

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -

This is a written proof with characteristic-zero exact arithmetic, not a Lean formalization or an unrestricted width-19 lower bound.
