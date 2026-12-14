# The first doubly occurring nonzero clock cannot be stage 3 or 4 when the last clocks are x, 0

**Scope.** A six-stage scalar homogeneous order-six tableau over an ordered field with clocks \((0,\operatorname{perm}(x,a,b),x,0)\), with \(0,x,a,b\) distinct. By the [symbolic zero-case proof](terminal-double-zero-weight-or-residual.md), \(b_5\ne0\). This proof excludes first \(x\) at stage 3 or stage 4, using the same two scalar coefficient comparisons and no finite-characteristic or numerical case search.

Let \(W_{ab}\) be unordered pair weights and \(m_a\) clock masses, computed by the already established pair Gram formula. Write \(s=x+a+b\) and \(L=6s-11\). The double-\(x\) pole factor is \((u+1)(u+2)(u-L)\). Let \(\lambda\) be the root of the last quadratic-free tail \(b_5+(B_1)_5u/x\), and let \(\eta,\nu\) be the other two roots counted with multiplicity. Use two disjoint equal-clock transformations to set \(b_6=a_{65}=1\) (first normalize \(b_6\) in the origin fiber, then \(a_{65}\) in the \(x\)-fiber). Both quantities are nonzero by the tall path. Thus \(t=b_5=-\lambda/x\ne0\). Write \(V=W_{xx},\,G=a_{32},\,H=a_{43},\,J=a_{42}\), and \(W=W_{xb}\). The exact mixed coefficient to check is \([X_1^3]R=1/48\); origins play no role in it. The other check is the five-vertex tall moment.

For the five-vertex moment, if the early clocks are \(c_2=u,c_3=v,c_4=w\) then the two initial omissions sum to \(v/(Gu)\); omissions 3 and 4 give \(J/(HG)\) and \(a_{53}/(a_{54}H)\); the last two sum to \((B_1)_4/a_{54}\). Their sum is 6 by normalizing by the unique tall path of weight \(1/720\). These formulas apply in both chronologies.

## First x at stage 4

The nonzero order is \((a,b,x,x)\). The singleton edge fixes \(G=W_{ab}/m_b\). The normalized incoming quotient has roots \(\eta,\nu\), both nonzero since its constant is 1. Equating the cubic and linear coefficients of the fourth stage at the \(x\)-pole gives
\[
 H=\frac{x(x-a)(x-b)}{aG\eta\nu},\qquad
 J=\left(-\frac1\eta-\frac1\nu-\frac{H b}{x(x-b)}\right)\frac{x(x-a)}a.
\]
The pair and adjoint weights give \(t a_{54}=V,\ t a_{53}=W-(m_x-t)H,\ (B_1)_4=m_x(1-x)-1\). The two scalar residuals are therefore
\[
\begin{split}
 E &=\frac{b}{Ga}+\frac{J}{HG}+\frac{W}{VH}
       +\frac{t m_x(1-x)-m_x}{V}-6,\\
 F &=abx\,GW+x^2 V(aJ+bH)-1/48 .
\end{split}
\]
The two path weights with first two nonzero clocks \(a,b\) combine into \(GW\), giving the first term of \(F\).

## First x at stage 3

The nonzero order is \((a,x,b,x)\). One of the remaining roots \(\eta\ne0\) belongs to the incoming quotient, so \(G=-x(x-a)/(a\eta)\). The singleton edge now fixes \(J=W_{ab}/m_b\). Put \(C_0=t/(720Ga)\). The tall and \(x,b\) pair identities give \(t a_{54}=C_0/H\) and
\[
 P(H)=m_bH^2-WH+C_0=0.
\]
Using \(t a_{53}=V,\ (B_1)_4=m_b(1-b)\), multiply each scalar residual by the nonzero \(H\). The two expressions that must vanish are
\[
\begin{split}
 E(H)&=720Ga\,m_b(1-b)H^2+\bigl(x/(Ga)+720GaV/t-6\bigr)H+J/G,\\
 F(H)&=abx\,m_bG H^2+\bigl(x^2VaG+x^2 b C_0-1/48\bigr)H+abx\,C_0J.
\end{split}
\]
The three paths with the clock pattern \(a,x,b\), \(a,x,x\), or \(b,x,x\), expanded across the two copies when applicable, give the indicated coefficients.

## Exact elimination and denominators

In the rational quadratic algebra with \(a+b=S=(12x^2-15x+4)/\Delta,\ ab=T=(15x^2-20x+6)/(5\Delta)\), the norm interchanges the singleton clocks \(a,b\) and multiplies the two values. This algebra is used only for computing rational functions; at any actual pair of clocks one norm factor is the stated equation and the conjugate factor is defined. The base denominator \(\Delta=10x^2-12x+3\) is nonzero: at \(\Delta=0\), Cramer's relation gives \(12x^2-15x+4=0\), hence \(x=2/3\) from the difference \(5(12x^2-15x+4)-6\Delta=2-3x\), contrary to \(\Delta=-5/9\). The \(N'\) factors from quadrature and \(a-b,x-a,x-b,a,b,x\) are nonzero by distinct clocks. The masses \(m_a,m_b\) are nonzero because testing \(t\) times the square of a quadratic cardinal polynomial on the three nonzero nodes gives \(a m_a\) or \(b m_b\) as a positive shifted Gram value. In stage 4, \(W_{ab}\ne0\) by the adjacent path, so \(G=W_{ab}/m_b\) and its version with \(a,b\) swapped are nonzero; \(H\) and its conjugate are then nonzero by its formula, and \(V=t a_{54}\ne0\) by the tall path. In stage 3, \(G\) and its conjugate are nonzero by the root formula. In both cases \(t,\lambda\ne0\); no division by a possibly zero remaining transfer root is made.

For stage 4, take the norm of each of \(E,F\). For stage 3, the two quadratic resultants \(\operatorname{Res}_H(P,E)\) and \(\operatorname{Res}_H(P,F)\) must vanish before taking their norms. The [joint exact checker](terminal-origin-double-check.py) computes primitive rational numerators and their monic polynomial gcds:
- Stage 4, \(\lambda=-1,-2,L\): numerator degree pairs \((30,26),(30,26),(30,28)\), gcd 1 in all cases.
- Stage 3, \((\lambda,\eta)=(-1,-2),(-2,-1)\): degree pair \((38,34)\), monic gcd \(\Delta^2/100\), impossible.
- Stage 3, \((\lambda,\eta)=(-1,L),(-2,L)\): degree pair \((38,34)\), gcd 1.
- Stage 3, \((\lambda,\eta)=(L,-1),(L,-2)\): degree pair \((42,42)\), gcd 1.

The root assignments are counted with multiplicity, so collisions cause no missing case. Results are exact rational polynomial gcds, not exclusions inferred from a real-root approximation or a finite-field tableau computation.
