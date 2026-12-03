# Real DIRK14: finitely many actual nonzero fifths before a consecutive proper sixth

**Theorem.** Consider a real 19-stage ordinary lower triangular Runge–Kutta tableau of order 14 with full \(E_{11}\), actual \(M_6(2,2)\), live numerical \(q,bw\) pools, twelve heads, an escaping fourth, a unique proper formal headed mark, and a proper shared headed \(d,e\) carrier with four distinct amplitudes and weighted retained inverse root at physical raw16. Retain literal raw19 and compensate only raw18. Suppose raw12 is the next actual new nonzero weighted exterior, at a normalized clock different from all five earlier weighted clocks. Then there are only finitely many possibilities for the **measured scalar bank through raw13**, namely its six variables \((x,\omega,v,B_v,\epsilon,N)\) below. No restriction on the strict fifth tap \(A_{15,13}\) is imposed; the sixth diagonal may be zero or nonzero. This is a finite reduction, not an exclusion, a numerical enumeration, or a width bound.

The central step is to use both fifth commutators **before** solving any sixth equations. Their eliminated fifth-clock polynomial is exactly a guarded multiple of the *square* of the earlier zero-diagonal quadratic, even when the actual fifth diagonal is nonzero. The nonzero fifths lie on a specific low-degree curve. A true sixth has to satisfy a moment determinant on that curve, and a single exact relative specialization proves the determinant is not identically zero on any component.

## 1. Eliminate the fifth diagonal without assuming it zero

Use the [literal fourth and fifth equations](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth-equations/README.md). In actual inverse order the first five distinct nonzero weighted clocks \(1,x,y,u,v\) are at raws \(17,16,15,14,13\); only \(x\) is on the carrier. Write \(\epsilon=T_{13,13}\), \(\delta=T_{14,14}\), \(H=\ell R\), \(B_s=H_i/\beta_i\) at a genuine exterior row \(i\) with clock \(s\). Put \(B=B_v\). The normalized \(T\) is divided by the actual nonzero first inverse scale \(1-c_{17}\). The prior packet supplies the real first-four bank: \(y,u,\delta,N=B_u\) are rational in \(x,\omega\), \(\delta=\omega(u-y)/(1+\omega)=\mu u+\omega\alpha(u)\), with its original distinct-clock, nonzero-ratio, and nonzero-slope guards. Write \(p_3=X(X-1)(X-x)\), \(p_4=(X-y)p_3\), \(p_5=(X-u)p_4\), \(L=Ip_3\), and \(\alpha=\phi-y\), where \(I\) is integration from zero. Define
\[
 \begin{aligned}
 S_3&\coloneqq L(v)+B,&
 S_4&\coloneqq Ip_4(v)+\alpha(v)B=\alpha(v)S_3+\mu v p_4(v),\\
 D(X)&\coloneqq X-y-(1+\omega)\alpha(X),&
 G(X)&\coloneqq (1+\omega)\mu Xp_4(X),\qquad W(X)\coloneqq G(X)-D(X)L(X).
 \end{aligned}                                                        \tag{1}
\]
The actual fifth primitive is
\[
 \epsilon p_5(v)=I p_5(v)+B\chi(v),                              \tag{2}
\]
where \(\chi\) is the quadratic interpolating \(-I p_5(s)/B_s\) at \(s=1,y,u\). Only the actual fifth diagonal acts on this input at the fifth, since all its predecessors have scalar input zero. The earlier carrier is not used as a calibration for \(\chi\).

To verify the commutators, let \(a,b\) be the contributions of the actual previous \(y,u\) taps to \(T(\beta p_3)/\beta_v\). Thus
\(S_3=a+b+\epsilon p_3(v)\), \(S_4=(u-y)b+\epsilon p_4(v)\).
The true third commutator on \(\beta p_3\) is zero and at \(v\) reads
\((v-y)a+(v-u)b-\omega(u-y)b-\epsilon S_3\). The true fourth commutator on \(\beta p_4\) is a quadratic head multiplier plus a carrier term. Its exterior multiplier has roots \(1,y\) and its literal value at \(u\) is \(-\delta^2\beta_u p_4(u)\); the carrier term is zero at \(v\). Substitution gives the two equations
\[
 \begin{aligned}
 E_3&\coloneqq (v-y-\epsilon)S_3-(1+\omega)S_4+\omega\epsilon p_4(v)=0,\\
 E_4&\coloneqq (v-u-\delta)(S_4-\epsilon p_4(v))-\epsilon S_4+c(v)B=0,\\
 c(X)&\coloneqq \delta^2u(u-x)(X-1)(X-y)/N .
 \end{aligned}                                                        \tag{3}
\]
These are equations for the actual \(y,u\) taps. Setting either strict tap to zero was not used.

The coefficient of \(-\epsilon p_4(v)\) in \(E_4-\alpha(v)E_3\) is
\[
 v-u-\delta+\mu v+\omega\alpha(v)
   =(v-u)\gamma,\qquad \gamma\coloneqq 1+\mu+\omega\phi'.          \tag{4}
\]
Thus (2), rather than division by that coefficient, yields a linear equality
\[
 \begin{aligned}
 f(X)&\coloneqq\alpha(X)\bigl(X-u-\delta-D(X)\bigr),\\
 M(X)&\coloneqq f(X)+c(X)-\gamma\chi(X),\\
 Q(X)&\coloneqq f(X)L(X)+\bigl(X-u-\delta+(1+\omega)\alpha(X)\bigr)
                       \mu Xp_4(X)-\gamma I p_5(X),\\
 M(v)B+Q(v)&=0 .
 \end{aligned}                                                        \tag{5}
\]
Here \(\deg M\le2\), \(Q\) is \(X^3\) times a cubic, and the coefficient at \(X^3\) of \(Q\) is guarded:
\(\omega x^2(x+1)(x-1)^2/[5(x-2)(2x-1)(x^2-4x+1)]\).

Put \(\mathcal H=LM-Q\) and \(\mathcal V=(Ip_5)M-\chi Q\). Multiplying \(E_3\) by \(p_5(v)M(v)^2\) and substituting \(M(v)B=-Q(v)\) therefore proves
\[
  p_5 M(D\mathcal H-GM)-\mathcal V(\mathcal H-\omega p_4 M)=0
                 \qquad\text{at }X=v.                            \tag{6}
\]
This implication remains true when \(M(v)=0\). The [exact identities](checks.py) verify the following three polynomial statements, after clearing only guarded coefficient denominators and removing common guarded factors in \(x,\omega\):
* The left-hand polynomial in (6), divided by \(X^4(X-1)^2(X-y)^2(X-u)^2\), has primitive numerator **\(K_2^2\)**.
* The polynomial \(K_2\) divides the numerator of \(\mathcal V\).
* The polynomial \(K_2\) divides the numerator of \(D I p_5+\chi W\).

Here \(K_2\) is the [already constructed earlier quadratic](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-zero-diagonals-exclusion/README.md#independent-quadratic-reduction), using its normalized primitive numerator as in the replay. Its nonzeroness at every actual earlier real bank follows from the *coefficient* proof there, regardless of the fifth- and sixth-diagonal hypotheses of that packet. The additional clock factors divided in the first identity are nonzero at \(v\).

In particular \(K_2(v)=0\) universally. By (2),(5), \(\mathcal V(v)=\epsilon p_5(v)M(v)\). The actual \(\epsilon\ne0\) by the [joined zero-fifth exclusions](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-diagonal-nonzero/README.md), and \(p_5(v)\ne0\). We conclude \(M(v)=Q(v)=0\). Also \(D B-W=\epsilon(S_3-\omega p_4(v))\) by \(E_3\). Multiplying (2) by \(D(v)\) and using the third polynomial identity gives
\[
                  D(v)p_5(v)=\chi(v)(S_3-\omega p_4(v)).        \tag{7}
\]
Consequently if \(\chi(v)\ne0\) then \(B=\omega p_4(v)-L(v)+D(v)p_5(v)/\chi(v)\). If \(\chi(v)=0\), then \(D(v)=0\), (2) fixes the actual nonzero \(\epsilon\), and \(E_3\) fixes \(B\) by \(-G(v)=\epsilon(S_3-\omega p_4(v))\). Thus each fixed \((x,\omega,v)\) supplies at most one genuine nonzero fifth pair \((B,\epsilon)\), with no inversion of a potentially zero \(\chi(v)\) in the second case.

## 2. The true sixth gives a determinant on the four earlier exterior clocks

Let \(z\) be the actual new nonzero exterior at raw12, with ratio \(B_z\ne0\), normalized diagonal \(\nu\), and \(\tau=T_{12,13}H_{13}/H_{12}\). On \(S=\{1,y,u,v,z\}\), let \(\lambda_s=1/\prod_{t\ne s}(s-t)\). For any anchored \(g\) of degree at most six, choose the quadratic \(q_g\) interpolating \(g(s)/B_s\) at \(1,y,u\). Choose \(\kappa\) so that \(\Delta=\beta g-Hq_g-\kappa U\) is zero at the sole earlier carrier \(x\), since its actual \(U_x\ne0\). The vector \(\Delta\) is then zero on the whole original prefix through raw14, including literal raw19. At \(v\) its advance equals \(\epsilon\Delta_v\), and at \(z\) it equals \(T_{12,13}\Delta_v+\nu\Delta_z\).

The [actual grade-six error and advance budgets](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md#1-genuine-pure-grade-seven-budget-in-both-chronological-orientations) place \(T\Delta-\beta Ig\) in \(H\mathcal P_3+\mathbb R U\). The functional with exterior coefficients \(\lambda_s/H_s\) annihilates this space, since the five barycentric weights annihilate cubics and each exterior row is off \(U\). Therefore
\[
 \sum_{s\in S}\lambda_s \frac{Ig(s)}{B_s}
  =(\lambda_v\epsilon+\lambda_z\tau)
       \left(\frac{g(v)}{B_v}-q_g(v)\right)
   +\lambda_z\nu\left(\frac{g(z)}{B_z}-q_g(z)\right).              \tag{8}
\]
The term \(\lambda_v\epsilon\) is essential in this branch. As a functional on the five data \(g(s)/B_s\), the right side annihilates quadratics. Its weights are thus \(\lambda_s(a+bs)\) (these two vectors independently annihilate quadratics), and \(a+bz=\nu\). Define
\[
 m_n\coloneqq\sum_{s\in S}\lambda_s s^{n+1}/B_s,\qquad
 d_n\coloneqq m_{n+1}-z m_n
     =\sum_{s\in\{1,y,u,v\}}\frac{s^{n+1}}{B_s\prod_{\substack{t\in\{1,y,u,v\}\\t\ne s}}(s-t)} .
                                                                    \tag{9}
\]
Monomials in (8) give \((1/(n+2)-b)m_{n+1}=a m_n\) for \(0\le n\le5\). Undivided differencing of adjacent identities, with \(\xi=\nu/z\) (allowed even when \(\nu=0\)), gives
\[
 (1-\xi k)(1-b(k+1))d_{k-1}=k\,a(1-\xi(k+1))d_{k-2},
                   \qquad k=2,\ldots,6.                         \tag{10}
\]
See the identical [undivided difference algebra](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-zero-fifth-diagonal-exclusion/README.md#1-the-causal-scalar-moment-recurrence). Equation (8), not a zero fifth, gives its premise here. The polynomial multiplying \(d_{k-1}\) is nonzero (both displayed factors are nonzero polynomials). The determinant with rows \((d_{k-1},k d_{k-1},k^2 d_{k-1},-k d_{k-2},-k^2 d_{k-2})\) therefore vanishes. Its data (9) involve only the **actual** earlier \(B_v\), not the zero-diagonal fit \(W(v)/D(v)\).

## 3. The curve and a finite exact projection

Let \(K,m,q\) be the cleared guarded primitive numerators of \(K_2,M,Q/X^3\). Padded \(v\)-resultants of \((K,m),(K,q),(m,q)\), stripped only of earlier guards, have degrees in \((x,\omega)\) equal to \((44,17),(33,13),(40,16)\). Their joint primitive gcd is
\[
                      (x^2-3x+1)J(x,\omega),                    \tag{11}
\]
where \(J\) has bidegree \((23,9)\), with content one as a polynomial in \(\omega\) over \(\mathbb Q[x]\). These are computed exactly. A common finite \(v\) forces (11), even when a leading degree drops.

**The quadratic field.** In the original field \(x^2-3x+1=0\), divide the three polynomials by their guarded factor \(v-y\). The recomputed pairwise projected gcd is proportional to \(\omega(\omega-(5-2x)/3)(\omega-(2-5x)/3)\). The first root is forbidden and the second forces \(v=y\) again. At the last root one obtains \(v=(8x-4)/5,\ B=(232x-88)/1875\) using (7). Its determinant from (9),(10) is \(10386693668160000-3955482642240000x\), nonzero in the original field, so this whole branch is excluded.

**The degree-nine curve.** As a polynomial in \(v\), let \(k_2=[v^2]K\). The normalized guarded pseudo-remainder of \(m\) modulo \(K\) is \(r_0(x,\omega)+r_1(x,\omega)v\). Wherever \(k_2r_1\ne0\), the actual common root is \(v=-r_0/r_1\). Substitute that formula, the actual earlier bank and formula (7) with \(\chi(v)\ne0\) into the determinant (9),(10).

We need only show the rational determinant has nonzero relative norm, not write out the full expanded norm. For clarity, form polynomial numerators by clearing the literal denominators of these substitutions and the nonzero amps and gaps in (9), without assuming any are nonzero outside this generic chart. For the exceptional chart include the resultants of \(J\) with \(k_2,r_1\), with any auxiliary denominator, and with the numerator of \(\chi(v)\) in this same rational substitution. If an exceptional chart occurs, at least one of these finitely many resultants vanishes at its \(x\). If there is no exception, the cleared actual determinant numerator vanishes and its resultant with \(J\) does as well.

Every one of these resultant polynomials in \(x\) is nonzero. This is certified at \(x=3\) modulo \(101\): \(J(3,\omega)\) keeps its full \(\omega\)-degree nine; every denominator above, \(k_2,r_1\), and the evaluated \(\chi(v)\) are units in the exact ring \(\mathbb F_{101}[\omega]/J(3,\omega)\). The determinant computed within that ring is also a unit, verified by its Bézout inverse. Hence the chosen cleared determinant numerator is relatively prime to \(J(3,\omega)\) there. The same unit tests apply to the numerator polynomials of each exceptional guard. Since the first polynomial \(J\) retains full degree, the padded resultants at this specialization are nonzero, even if the second polynomial loses leading degree. Thus none of the original resultants is the zero polynomial. This is a test of polynomial nonvanishing, **not** the replacement of real coefficients by finite-field coefficients.

Therefore \(x\) belongs to a finite set of algebraic values. Since \(J\) has content one in \(\omega\), its specialization is never identically zero, giving finitely many \(\omega\) at each such \(x\). At each actual earlier bank \(K_2\) is a nonzero quadratic or lower-degree polynomial, so it allows at most two \(v\); (2),(7) then determine at most one \((B,\epsilon)\) with \(\epsilon\ne0\). This proves finiteness, without claiming that the finite real points have been exhausted or that any particular one extends to a tableau.

## Replay

Fast and direct independently expand the earlier elimination; direct uses the literal \(S_3,S_4\) form and Newton interpolation for the fifth multiplier. The padded quadratic projections use sparse resultants or exact pseudo-remainders. The finite-place determinant uses expanded moments and the ten-term polynomial, or Newton divided differences and full Leibniz expansion. Both modes check five exact input manifests and the same original golden field. This is a written proof and exact arithmetic certificate, not Lean formalization.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
