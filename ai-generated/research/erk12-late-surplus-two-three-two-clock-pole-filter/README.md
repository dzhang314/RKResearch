# Recover the pole obstruction using only the two new clean clocks

**Theorem.** On the real nineteen-stage ERK12 late-surplus full-spread, one-adjoint-escape chart with head lengths \((2,3)\), fix a possible inlet \(t=c_3,\ z=c_6/t,\ r=c_8/t,\ x=c_{10}/t\). There are explicit necessary polynomial equations in just \(y=c_{11}/t,\ k=c_{12}\): three of bidegree at most \((2,2)\), and one of bidegree at most \((9,9)\). The latter is exactly the scalar condition that permits a backward polynomial of degree at most two in the original Cauchy congruence, allowing the zero polynomial; require a nonzero remainder as well for the original nonzero backward coupling. No late clock, late score, or free backward parameter occurs. A separate univariate necessary determinant has degree at most six in \(y\). This is a reduction on the specified chart, not its complete exclusion or a new unrestricted stage bound.

## 1. The two new clean abscissae give a bilinear interpolant

Write \(F(X)=XD_5(X)\), as in the [coprimality theorem](../erk12-late-surplus-two-three-coprimality/README.md). Normalize the marker to \(Q(X)=X-\xi\). Its affine calibration fixes \(\xi\) from the inlet. All eleven nonterminal clean labels are distinct and \(F(\xi)\ne0\); a clean label cannot equal \(\xi\), since \(Q(c)w=F(c)\). Let \(P\) be the degree-at-most-six interpolant of \(F/Q\) at the seven distinct early clean labels. Put
\[
 \begin{aligned}
 H_y(X)&\coloneqq X(X-2t)(X-zt)(X-rt)(X-xt)(X-ty),\\
 P_y(X)&\coloneqq \frac{F(X)H_y(\xi)-F(\xi)H_y(X)}{X-\xi},\\
 \widehat P(X)&\coloneqq (\xi-k)P_y(X)-F(\xi)H_y(X).
 \end{aligned}                                                        \tag{1}
\]
The second expression is a polynomial of degree at most five. With \(H_7=H_y(X)(X-k)\), multiplication of the last expression by \(X-\xi\) gives \(F(X)H_7(\xi)-F(\xi)H_7(X)\). Hence \(\widehat P=H_7(\xi)P\), a **nonzero** rescaling of the actual interpolant. Its coefficients are bilinear in \(y,k\) over the fixed inlet.

For \(V=\widehat P\) define the reflected moments
\[
 h_0\coloneqq\int_0^1V(X)\,dX-V(1)/42,\qquad
 h_j\coloneqq\int_0^1(1-X)^jV(X)\,dX\quad(1\le j\le5).               \tag{2}
\]
The [primary moment law](../erk12-late-surplus-two-three-primary-clock-recovery/README.md) gives \(h_2\ne0\) and
\((h_2,h_3/3,h_4/8,h_5/20)=h_2(1,d,d^2,d^3)\), where \(d=1-c_{17}\ne0\). Its three minors are the promised biquadratics
\[
 9h_2h_4-8h_3^2=0,\qquad 6h_2h_5-5h_3h_4=0,\qquad
 16h_3h_5-15h_4^2=0.                                                   \tag{3}
\]
In particular the four scaled moments of \(P_y,H_y\) span a vector on the twisted cubic. The [line/cubic determinant](../erk12-late-surplus-two-three-unmarked-shared-complete/README.md#a-sixth-clean-abscissa-would-force-a-line-to-meet-a-cubic) must vanish, also when the two rows are proportional. Its six-entry determinant is cubic in their \(2\times2\) minors, and thus of degree at most six in \(y\), independent of \(k\). In the [generic inlet calculation](../erk12-late-surplus-two-three-finite-inlet/README.md) at the indicated regular place of the inlet component, the two roots \(y=258,555\) of the original stage-eleven quadratic give respectively \(883,349\pmod {1009}\). Neither is zero. This shortens the generic obstruction without choosing any residue for the unknown \(k\); one regular place is not a proof against every specialization of the inlet.

## 2. Reconstruct the four late roots without dividing by unknowns

Write \(Y=1-X\). The four distinct nonzero reflected late clocks are \(\alpha,\beta,d,2d\): these are the reflections of \(c_{13},c_{14},c_{17},c_{15}=c_{16}\), respectively. The six moments (2) are the moments of their four original signed measured amplitudes. In particular the amplitudes at \(\alpha,\beta\) are nonzero by the primary theorem. Set
\[
 U\coloneqq3h_2,\quad V_1\coloneqq h_3,\quad
 D(Y)\coloneqq(UY-V_1)(UY-2V_1),\quad
 n_j\coloneqq U^2 h_{j+2}-3UV_1 h_{j+1}+2V_1^2h_j
 \quad(0\le j\le3).                                                     \tag{4}
\]
This multiplies the four-atom measure by \(D\); the \(d,2d\) atoms disappear. The two surviving weights \(w_\alpha D(\alpha),w_\beta D(\beta)\) are nonzero. If
\[
 (q_0,q_1,q_2)\coloneqq(n_0,n_1,n_2)\mathbin{\times}(n_1,n_2,n_3),
 \qquad J_*(X)\coloneqq D(1-X)\sum_{i=0}^2 q_i(1-X)^i,                 \tag{5}
\]
then \(q_2=n_0n_2-n_1^2=w_\alpha w_\beta D(\alpha)D(\beta)(\alpha-\beta)^2\ne0\).
The two moment equations give \(\sum q_iY^i=q_2(Y-\alpha)(Y-\beta)\). Thus \(J_*\) is a nonzero multiple of the actual monic quartic \(J\) of the four late measured clocks. It is homogeneous of degree eight in the coefficients of the interpolant: degrees two for \(D\), three for each \(n_j\), six for each \(q_i\).

## 3. Six Cauchy remainders collapse to one evaluation

Let \(L/F\) denote the terminal-removed Lobatto Cauchy row, so \(L(\lambda)=\omega_\lambda F'(\lambda)\) at each of the six simple roots \(\lambda\) of \(F\). Here \(\omega_\lambda>0\) are the fixed quadrature weights, with the terminal weight \(1/42\) at \(X=1\) treated separately. For the true \(P,J\), put
\[
 R(X)\coloneqq\operatorname{rem}_F\!\big(L(X)P(X)J(X)\big).             \tag{6}
\]
Partial fraction interpolation gives
\(R(X)=\sum_\lambda\omega_\lambda P(\lambda)J(\lambda)F(X)/(X-\lambda)\).
By the four-atom representation in (2), terminal-removed integration kills \(PJ\) and \(XPJ\); these have degrees at most ten and eleven. Lobatto exactness therefore makes both \(\sum\omega_\lambda P(\lambda)J(\lambda)\) and \(\sum\omega_\lambda\lambda P(\lambda)J(\lambda)\) zero. They kill the two highest possible coefficients in (6), so \(\deg R\le3\). Also \(P(0)=0\), hence \(R(0)=0\).

The [original backward congruence](../erk12-late-surplus-two-layer-u-first-complete/README.md#3-the-compulsory-forwardbackward-grid-is-impossible) requires \(L H_7J+\nu T Q^2=0\bmod F\) for a nonzero scalar \(\nu\), a nonzero \(T\), and \(\deg T\le2\). Replace \(H_7\) by \(H_7(\xi)(F-QP)/F(\xi)\) from (1) and cancel \(Q\) modulo \(F\), now allowed on the entire chart. The result is \(TQ=H_7(\xi)R/[\nu F(\xi)]\) as an **ordinary polynomial identity**: both sides have degree at most three, less than six. Consequently the congruence admits such a \(T\) allowing zero exactly when \(R(\xi)=0\), and a nonzero \(T\) exactly when also \(R\not\equiv0\). In particular the second-clock constraints include
\[
 \left.\operatorname{rem}_F\!\big(L\,\widehat P\,J_*\big)\right|_{X=\xi}=0.
                                                                         \tag{7}
\]
Everything in (7) is polynomial and homogeneous of degree nine in the coefficients of \(\widehat P\). This gives bidegree at most \((9,9)\) directly from (1), without clearing any new moment denominator. The recovered nonzero remainder is \(X(X-\xi)\) times a polynomial of degree at most one.

There is a real restriction visible before any numerical computation. Since \(T(0)=0\), write \(T=X(aX+b)\). At each of the five positive ordered roots of \(D_5\), the sign of \(H_7(\lambda)J(\lambda)D_5'(\lambda)\) is that of \(-\nu(a\lambda+b)\): all omitted factors are positive. Thus at most one such root is a clean label, and away from a shared clean label the product cannot change sign twice. This refers to fixed quadrature roots, not to sharing of \(Q,F\), already excluded.

## 4. The extra equation is independent of the interpolation and moments

For an exact **real interpolation example, not a tableau**, take \(\xi=2,\ d=1/4\) and
\[
 P(X)\coloneqq\tfrac{105}{2}X(30X^3-48X^2+21X-2)+1000F(X).
                                                                         \tag{8}
\]
The seven roots of \(F-(X-2)P\) are simple and real, include zero, and avoid the pole, so they are genuine interpolation knots for \(F/(X-2)\). Their hull is disjoint from the four distinct real roots of the monic recovered polynomial \(J=(X-\tfrac12)(X-\tfrac34)(X^2+2X-1)\). The six moments (2) are \((-5/4,7/8,1,3/4,1/2,5/16)\); in particular (3) holds. But the monic-quartic remainder is \(7X(2X-1)(6X-5)/64\), with \(R(2)=147/32\ne0\). Thus (7) supplies real information not implied by the moment/interpolation subsystem. The example is not asserted to satisfy the original stage-eleven charge or any other tableau equation.

Run: `python3 check.py` with Python, SymPy and python-flint. The replay checks the two-weight determinant, leading coefficients, exact real Sturm counts, symbolic moment and pole residuals, and both finite-field generic evaluations. This is a written proof and exact replay, not a native Lean theorem.
