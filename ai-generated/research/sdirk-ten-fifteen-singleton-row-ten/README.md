# A unique zero quadratic defect cannot occur at physical row ten at the strict SDIRK10 floor

**Theorem.** Over a characteristic-zero field, a fifteen-stage strict SDIRK tableau of rooted-tree order at least ten with exactly one zero quadratic stage defect cannot have that zero defect at physical stage ten. No assumption on signs, abscissa multiplicities, or the number of distinct abscissae is made. In particular, this excludes stage ten in the nine-distinct-dirty-clock subclass. It does not exclude stage nine or narrow the unrestricted 15–17 interval.

The argument uses only five early rows of the reversed tableau once the local point-rank condition is established. The arithmetic is exact, not a Lean verification.

## 1. A six-stage exact point read forces a cubic relation

Use the [singleton reduction](../sdirk-ten-fifteen-singleton-feasibility/README.md). It supplies the saturated genuine spaces \(E_j,F_j\) (weight vectors of grade at most \(j\) and their zero-profile combinations), the fifteen distinct pairs \((c_i,g_i)\), all nonzero output weights, and the legitimate reversal by weighted transpose. The unique zero defect in the original tableau is at Gauss node \(a\), with common diagonal \(\gamma=\omega_a/2\ne0\). After reversal the unique zero is at row six, with abscissa \(b=1-a\ne0\). Use the reversed physical chronology from now on. Set
\[
       X\coloneqq c/\gamma-1,\qquad Z\coloneqq 2g/\gamma^2,
       \qquad t\coloneqq b/\gamma .
\tag{1}
\]
We use polynomial notation for their evaluated stage columns when applying a matrix.

In the prefix through that row, all genuine grade-through-five columns are exact at the point \(b\). The prefix probes \(\mathbf e_6^\top A^k\), \(0\le k\le5-j\), annihilate the pure columns of grade \(j\), and read monomial inputs \(c^m\) as \(b^{m+k}m!/(m+k)!\). Taking the first \(\min(j+1,6-j)\) rows and columns gives a nonsingular matrix: after rescaling, its rows are polynomials of consecutive degrees evaluated at consecutive integers. The invertible prefix Volterra commutator puts the older grade \(j-2\) inside the pure grade \(j\). Thus the point-prefix rank recurrence gives \(1,2,4,5,6,6\) through grade five. Both parities attain the six-stage width, so all these ranks are equalities. In particular the six-dimensional global \(E_3\) restricts to dimension five.

A nonzero vector in the restriction kernel has nonzero scalar profile: otherwise it lies in the global \(F_3=\operatorname{diag}(\mathbf g)\operatorname{span}\{\mathbf1,\mathbf c\}\), and its vanishing at the first two dirty stages with distinct abscissae forces it to be zero. On the restriction, its scalar profile \(p(c)\) is killed by the point probes of degrees \(0,1,2\); equivalently
\[
 p(b)=0,\qquad \int_0^b p(c)\,dc=0,\qquad
 \int_0^b(b-c)p(c)\,dc=0 .
\]
These independent conditions on cubics give, up to a nonzero scalar, \(p(c)=(c-b)(c^2-4bc/5+b^2/10)\). The pure correction is \(\mathbf g\) times an affine clock polynomial. In the normalized variables, the literal six-stage prefix therefore obeys
\[
 \begin{aligned}
 P(X)&\coloneqq (1+X-t)
      \left((1+X)^2-\tfrac45 t(1+X)+\tfrac1{10}t^2\right),\\
                     P(X)&=Z\,\ell(X)\qquad(\deg\ell\le1).
 \end{aligned}\tag{2}
\]
This need not be an identity on stages after the clean point.

## 2. The first three rows determine the affine factor up to a cubic root

Write \(P(X)=p+d_1X+d_2X^2+X^3\), and use the actual first gap \(u=X_2\). The first pair is \((0,1)\), so \(\ell(0)=p\). Let
\[
 \kappa(X)\coloneqq1+2X-X^2,\qquad
 H(X)\coloneqq-2+X+4X^2-X^3,\qquad
 K(X)\coloneqq d_1-2p+(d_2+p)X+X^2 .
\tag{3}
\]
The second pair is \((u,\kappa(u))\). Here \(u\ne0\) by distinct rooted profiles in the first two stages and \(\kappa(u)\ne0\) since row two is dirty. Equation (2) fixes \(\ell(X)=p+XK(u)/\kappa(u)\).

The genuine first-three-stage tests from the singleton reduction have two alternatives. With zero middle tap the third pair is \((w,\kappa(u))\), \(w=2-u\ne0,u\). But \(P(w)-\kappa(u)p-wK(u)=w(w-u)(d_2+p+2)\), and the replay checks \(d_2+p+2\ne0\) for all five possible \(a\). Thus the opening is arithmetic. Its third pair is
\[
        X_3=2u,\qquad
        Z_3=\kappa(2u)+4u^2(3u-2)/H(u),
\]
with \(H(u)\ne0\) from the actual adjacent-tap equation. Inserting this into (2) and multiplying by \(H(u)\kappa(u)\) gives \(2u^2\kappa(u)T(u)=0\), where
\[
 \begin{aligned}
 T(U)\coloneqq{}&4d_1-2d_2-6p+(-8d_1+5d_2-6+15p)U\\
               &+(3d_1-4d_2+7-10p)U^2+2(d_2+2+p)U^3 .
 \end{aligned}
\tag{4}
\]
Thus \(T(u)=0\); its leading coefficient is already guarded. The proof below uses all roots of this cubic, not just its real roots or a numerical selection.

## 3. A forced fourth pair and incompatible fifth-pair equations

Denote \(N=A/\gamma-I\). As in the singleton reduction, its actions on the genuine \(E_2\) basis are the evaluations of
\[
 N1=X,\quad NX=(Z-\kappa(X))/2,\quad NZ=XZ/\kappa(u),\quad
 NX^2=\bigl((X-1)(Z-\kappa(X))+X(Z/\kappa(u)-1)\bigr)/3 .
\tag{5}
\]
All these polynomials are at most linear in \(Z\). Let \(f_2(X)\) be the quadratic interpolant of the first three \(Z\)-values on \(X=0,u,2u\). Its coefficients are
\[
 f_2(X)=1+\alpha_1 X+\alpha_2 X^2,\qquad
 \alpha_2=\frac{Z_3-2\kappa(u)+1}{2u^2},\quad
 \alpha_1=\frac{\kappa(u)-1}{u}-u\alpha_2 .
\tag{6}
\]
Let \(V_0(X)+Z V_1(X)\) denote the polynomial given by (5) for \(N(Z-f_2(X))\). This vanishes at each of the first four pairs: the strict lower-triangular rows in that prefix see only earlier zero values. Its restriction to (2), after multiplying by \(\ell\), is
\[
                 W(X)\coloneqq V_0(X)\ell(X)+V_1(X)P(X).
\tag{7}
\]
The degree is at most four. The three first clocks are roots, so \(W/[X(X-u)(X-2u)]\) has degree at most one.

There is no projective or denominator escape here. The replay verifies that the slope of \(\ell\) is a unit and \(P\) does not vanish at the root of \(\ell\), over the entire gap cubic. Thus every actual prefix clock has \(\ell(X)\ne0\); its defect is uniquely \(P(X)/\ell(X)\). Repeated prefix clocks would repeat **pairs**, impossible. The quotient in (7) has nonzero linear coefficient and therefore forces the fourth clock \(x_4\), with fourth defect \(z_4=P(x_4)/\ell(x_4)\). The replay guards both these operations, \(x_4\) distinct from the first three, \(z_4\ne0\), and the rank of \(E_2\) on the four pairs. Nothing is assumed about the remaining dirty abscissae or their physical ordering.

It remains to test whether any fifth pair can follow. Use the four-dimensional polynomial space with basis \(1,X,X^2,Z\); its evaluations at the first four are invertible. Let \(h\) in this space interpolate \(XZ\) on the first four. Then rows through five obey \(N(XZ)=Nh\) locally, by strict triangularity. Write \(n_0(X)+Z n_1(X)\) for (5) applied to \(h\).

There are two necessary pure grade-four identities, and their right-hand coefficients are determined by those four rows:
\[
 \begin{aligned}
             XZ+n_0(X)+Z n_1(X)&=Z\,Q(X,Z),\\
                         \widehat J P(X)&=Z\,R(X,Z),
                &\widehat J q(X)&\coloneqq\int_{-1}^Xq(s)\,ds .
 \end{aligned}\tag{8}
\]
Here \(Q,R\) belong to \(\operatorname{span}\{1,X,X^2,Z\}\). For the first identity \((I+N)(XZ)\) is genuinely pure (since \(Z\) is pure), and global \(F_4=\operatorname{diag}(\mathbf Z)E_2\). For the second, the global grade-three vector \(P(X)-Z\ell(X)\) restricts to zero on the six-stage prefix. Applying \(I+N\) gives a vector zero on this prefix with scalar profile \(\widehat J P\). Subtracting that scalar profile as a clock polynomial leaves a pure global grade-four vector. Thus \(\widehat J P\) restricted to the prefix lies in the restriction of \(\operatorname{diag}(\mathbf Z)E_2\). The sign is immaterial and absorbed in \(R\). The first four values of both right-hand coefficients in (8) come by dividing by the four nonzero \(Z\)-values. This is why these are two separate necessary tests, not two labels for the same left-hand side.

Insert \(Z=P/\ell\) into the differences in (8) and multiply by \(\ell^2\). They are polynomials of degree at most six in \(X\), with the four already known clocks as roots. Remove the four linear factors. Any fifth clock, necessarily distinct, would be a common root of the two quotients of degree at most two. The exact arithmetic shows that both quotients have degree two and their Sylvester resultant is nonzero at every possible \(a,u\). No fifth row follows, a contradiction.

## 4. What is exact about the finite test

Run `python3 check.py` (standard library, do not use optimization). Its rational polynomial expansions verify the two identities behind (4) by coefficient-linearity and a univariate grid of sufficient degree. At each split prime 269 and 1997, all five shifted Gauss roots are distinct. For each reduction of \(a\), the replay computes \(\gamma\) by \(\int r_0/(2r_0(a))\), forms \(t=(1-a)/\gamma\), checks the star scalar and the leading coefficient of \(T\), and then works in the **whole quotient ring** \(\mathbb F_p[U]/(T_{\rm monic})\). An element is inverted only after its multiplication matrix is shown invertible. In particular this verifies the denominators in both root interpolations, the affine nondegeneracy of (2), the linear coefficient of (7), the degree-two leading coefficients of both final quotients, and the Sylvester determinant. The arithmetic never requires that \(T\) split over \(\mathbb F_p\) or that a chosen root there be simple.

To lift the contradiction, \(a\) is integral at every place over either split prime, since the monic shifted \(L_5\) has denominators prime to both. The half-weight and all initial coefficients are defined in the corresponding localization by the unit tests. Since \(T\) has unit leading coefficient, any characteristic-zero root \(u\) is integral there after passing to a field containing it. Its reduction evaluates the displayed quotient ring in some residue extension. Every tested unit is therefore nonzero at that reduction and lifts to a unit at that place. In particular neither the linear fourth-clock equation nor the final quadratic degree can drop at the actual \(a,u\). A common fifth root over characteristic zero would give a zero Sylvester resultant in the algebraic coefficient field; its tested nonzero residue forbids that. No reduction of unknown fifth clocks or tableau entries is taken. Both primes give the full check independently.

**Boundary left open.** A row-nine zero in the original chronology gives a reversed seven-stage prefix. If its grade-three restriction had rank at most five, the same kernel argument and the same first-five obstruction would apply. Thus that seven-stage prefix must have the full grade-three rank six. This is only a structural requirement, not an exclusion of row nine. The 15–17 interval is unchanged.

### Pinned dependencies

The earlier singleton feasibility proof and the chronological three-row formulas are bound by `REFERENCE-SHA256SUMS` at `6d4a33a77f5fbc66eeafffc42f9cfc27873de486`. This proof does not require the separate seven-clock \(u=1,2\) exclusion.
