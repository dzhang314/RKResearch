# A fraction-free exit for five dormant clocks without a unit target

**Scope.** The scalar statement below holds over any characteristic-zero field. It excludes the five-dormant, quiet living origin subcase in the original strict width-18 ordinary order-12 minimum-sextic non-eigen, clock-noninvariant common cyclic frame when the last nonorigin dormant abscissa is not \(1\). It uses the actual scalar moments at dormant stages and no physical deletion or positivity. This is a written argument with exact rational and integer replay, not a claim that the full native Lean join has been completed or that a numerical lower bound has changed.

## 1. What the actual tableau supplies

The [original dormant hull](../erk12-native-cyclic-dormant-cubic-hull/README.md) consists of five distinct dormant living abscissae, including the quiet original origin \(0\). Let \(x\) and \(y\) be the abscissae of the first and last nonorigin dormant stages in physical order. There are four such stages, and their abscissae are distinct by the whole-fibre calculation in the actual hull theorem. Thus \(x\) and \(y\) are distinct and nonzero. Let the other two abscissae be \(z,w\). No numerical ordering is imposed. The [actual forward and backward pairings](../erk12-native-cyclic-common-dormant-cubic-ports/README.md) and four hull moments supply a nonzero polynomial \(R\) of degree at most three with
\[
 \begin{aligned}
 \int_0^x X^kR(X)\,dX&=0 &&(k=1,2),\\
 \int_y^1 X^kR(X)\,dX&=0 &&(k=0,1),\\
 \int_0^1 X^k X(X-x)(X-y)(X-z)(X-w)R(X)\,dX&=0 &&(k=0,1,2,3).
 \end{aligned} \tag{1}
\]
Integrals here are evaluations of the formal primitive. The nonzero trace is measured at an original non-core active coordinate, as in the actual cubic profile construction.

Define
\[
 m_k\coloneqq\int_0^1 X^k X(X-x)(X-y)R(X)\,dX,\qquad
 H_j(m)\coloneqq
 \det\begin{pmatrix}
 m_0&m_1&m_2\\
 m_1&m_2&m_3\\
 m_j&m_{j+1}&m_{j+2}
 \end{pmatrix}.
 \tag{2}
\]
The last line of (1) gives \(m_{k+2}-(z+w)m_{k+1}+zwm_k=0\) for \(0\le k\le3\). In particular \(H_2(m)=H_3(m)=0\). No minor, node difference or moment is divided out.

## 2. Use the two backward marks to simplify the remaining variables

The two forward marks at \(x\ne0\) detect polynomials of degree at most one by the [shifted Cauchy determinant](../rk-native-shifted-primitive-mark-kernel/README.md). After dividing out the leading coefficient, direct primitive evaluations and the same degree-one detector therefore give exactly
\[
 \begin{aligned}
 R_2(X)&\coloneqq X^2-\frac65 xX+\frac3{10}x^2,\\
 R_3(X)&\coloneqq X^3-\frac{12}{7}xX^2+\frac67x^2X-\frac4{35}x^3+uR_2(X).
 \end{aligned} \tag{3}
\]
The first is the degree-two case. In degree three, match the top two coefficients and detect the remaining degree-one difference.

Divide each backward integral by \(1-y\), which is nonzero in this chart. The result is polynomial, since \((1-y^{d+1})/(1-y)=\sum_{i=0}^d y^i\). In degree two, multiply these two polynomials by \(30,20\) respectively and call the results \(A_0,A_1\). The identity
\[
 3 A_1-(y+1)A_0=(y-1)^2\bigl(5(y+1)-6x\bigr)
 \tag{4}
\]
forces \(x=5(y+1)/6\); \(A_0=0\) then gives \(y^2-6y+1=0\). At that substitution, reducing the moment determinant \(H_2\) modulo this quadratic gives
\[
 \frac{7645573417490y-1311773014203}{432081216000}.
 \tag{5}
\]
Its numerator is coprime to \(y^2-6y+1\), excluding the degree-two case.

In degree three, multiply the two normalized backward polynomials by \(420,140\) respectively and call them \(B_0,B_1\). The same cancellation gives
\[
 \begin{aligned}
 \lambda&\coloneqq14(5(y+1)-6x),\\
 \nu&\coloneqq-60x^2+120x(y+1)-21(3y^2+4y+3),\\
 6 B_1-(y+1)B_0&=(y-1)^2(\lambda u-\nu).
 \end{aligned}\tag{6}
\]
Hence \(\lambda u=\nu\). The first backward row, homogenized with this relation, also gives
\[
 F(x,y)\coloneqq
 5y^4+(20-24x)y^3+(47x^2-96x+50)y^2+
 (-40x^3+116x^2-96x+20)y+12x^4-40x^3+47x^2-24x+5=0.
 \tag{7}
\]
More precisely, writing \(B_0=a(x,y)u+b(x,y)\), the replay checks \(a\nu+b\lambda=-294F\). Neither (6) nor (7) divides by \(\lambda\).

## 3. Resolve the zero slope before using the quartic norm

If \(\lambda=0\), (6) gives \(x=5(y+1)/6\) and \(y^2-7y+1=0\). The original first row becomes \((35/2)yu+80y-10=0\). Write each moment from (2) as \(m_k=m_{k,0}+u m_{k,1}\); then the scaled moments \((35/2)y\,m_k\) equal \((35/2)y\,m_{k,0}-(80y-10)m_{k,1}\). The determinant of the scaled rows is zero because \(H_2(m)=0\). Modulo \(y^2-7y+1\) it is
\[
 \frac{1788438722037906377-12258141361237087133y}{262766592},
 \tag{8}
\]
which is coprime to the quadratic. This excludes the zero-slope case without assuming any sign or first-row rank.

## 4. Reduce the nonzero slope to two univariate certificates

Put \(v\coloneqq5y\) and \(\widehat F(x,v)\coloneqq125F(x,v/5)\), a monic quartic in \(v\) with integer coefficients. The six expressions
\[
 M_k(x,v)\coloneqq4950000(\lambda m_{k,0}+\nu m_{k,1})\big|_{y=v/5}
 \tag{9}
\]
have integer coefficients. At the putative solution they are the common factor \(4950000\lambda\) times the true moments. Form \(H_2(M)\) and \(H_3(M)\) and reduce each modulo \(\widehat F\); call their degree-three remainders \(G_2,G_3\). They vanish at the true \(v\) and each is cubic in \(v\) with \(x\)-degree \(18\).

For \(j=2,3\), multiply by \(G_j\) in the four-dimensional quotient by \(\widehat F\), and take the determinant \(N_j(x)\). At a common root evaluation gives a nonzero row with first coordinate \(1\) annihilating the multiplication matrix. Thus \(N_j(x)=0\) for both \(j\), even following a specialized degree drop of \(G_j\). The two exact determinants have degree \(72\) and factor as nonzero integer constants times \(E(x)^3 Q_j(x)\), with
\[
 E(x)\coloneqq4x^2-30x+25,\qquad \deg Q_2=\deg Q_3=66.
 \tag{10}
\]
The replay independently computes each determinant by quotient multiplication and by the exact resultant. Over \(\mathbb Z\) it verifies a nonzero integer Bézout combination of the two deflations. Thus \(E(x)\ne0\) is impossible.

Finally if \(E(x)=0\), an exact rational identity modulo \(E\) combines \(\widehat F\) and \(G_2\) to give \(v+5-6x\). The two coefficient polynomials have respective degrees \(1,2\) in \(v\); the replay constructs them in \(\mathbb Q(\sqrt5)\) and verifies the final rational identity modulo \(E\), so the argument applies over the original characteristic-zero field even without choosing a square root there. At the true \(v\) this gives \(\lambda=14(v+5-6x)=0\), contradicting the remaining case.

Run the exact replay with Python and SymPy. The integer combination and quotients are identities rather than agreement at sampled numerical points. This leaves no no-unit five-dormant scalar solution under (1).
