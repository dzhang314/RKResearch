# Two forward marks exclude a quiet living origin with four dormant clocks

**Scope.** This is a written proof with exact rational replay. The tableau is the original strictly explicit eighteen-stage tableau of ordinary order twelve over a characteristic-zero field. Assume its pure sextic rank is six and the first reflected residual is nonzero, not a clock eigenvector, and generates a first backward space which is not clock-invariant. Both original raw masks are included. The proof excludes the quiet living physical origin at measured head length three, and at length four if there are exactly four dormant living clocks. It does not exclude length four with five dormant clocks.

## 1. The paid scalar conditions

For a polynomial \(Q\), \(JQ\) denotes its formal primitive with zero constant coefficient. A unit moment is \((JQ)(1)\); this does not require an ordered field. The [actual common cubic witness](../erk12-native-cyclic-common-cubic-profile/ERK12WidthEighteenCyclicCommonCubic.lean) gives a genuine original pure vector \(\mathbf v\) outside the literal core whose active trace is a nonzero polynomial \(P\) of degree at most three and whose weighted profile has degree at most two. Nonzero follows from the [actual common frame](../erk12-native-cyclic-common-head-frame/ERK12WidthEighteenCyclicCommonFrame.lean): an off-core pure vector must have a nonzero read at an original residual-active stage. The [actual dormant clock theorem](../erk12-native-cyclic-dormant-cubic-hull/ERK12WidthEighteenCyclicDormantCubicHull.lean) gives distinct dormant living clocks, with monic hull \(D\), and pays

\[
 \bigl(J(X^k P D)\bigr)(1)=0\qquad(0\le k,\ k+\deg D\le8).
 \tag{1}
\]

The first physical row is dormant living under the two stated origin conditions, so \(D(0)=0\). The same theorem gives \(3\le\deg D\le r+1\), where \(r\) is the measured head length. If \(\deg D=3\), then \(P D\) has degree at most six and six unit moments vanish. By the [characteristic-zero degree-six moment line](../rk-native-three-dormant-legendre-cubic-primitive/RKLegendreSixCubicPrimitiveGate.lean), \(P D\) is a nonzero multiple of shifted Legendre six. That polynomial evaluates to \(1\) at zero, contrary to \(D(0)=0\).

For \(\deg D=4\), let \(x\) be the abscissa of the first nonorigin dormant living stage in original physical order. The [exact forward primitive theorem](../erk12-native-cyclic-common-dormant-cubic-ports/ERK12WidthEighteenCyclicCommonCubicPorts.lean) gives \(x\ne0\), \(D(x)=0\), and

\[
 \bigl(J(XP)\bigr)(x)=\bigl(J(X^2P)\bigr)(x)=0.
 \tag{2}
\]

No assumption orders the numerical abscissae; no backward identity is needed here.

## 2. Reduce to one fixed Jacobi line or pencil

Since \(D\) has a simple zero at the physical origin, set

\[
 S\coloneqq P(D/X),\qquad
 \begin{aligned}
 J_5(X)&\coloneqq462X^5-1260X^4+1260X^3-560X^2+105X-6,\\
 J_6(X)&\coloneqq1716X^6-5544X^5+6930X^4-4200X^3+1260X^2-168X+7 .
 \end{aligned}
 \tag{3}
\]

The notation \(D/X\) is exact polynomial division. Both fixed polynomials have the five moments of \(S\) in (1) with weight \(X\). If \(\deg S\le4\), the [shifted Cauchy pairing](../rk-native-shifted-primitive-mark-kernel/RKFormalPrimitiveMarkKernel.lean) at \(1\) with marks \(1,\ldots,5\) would imply \(S=0\), impossible. If \(\deg S=5\), subtract a multiple of \(J_5\) to cancel its leading coefficient and use the same test; thus \(S\) is a nonzero multiple of \(J_5\). If \(\deg S=6\), cancel the two highest coefficients with \(J_6,J_5\), respectively; thus \(S\) is a linear combination of these, with nonzero \(J_6\) coefficient. These deductions use no positivity or real root theory. In both cases \(S(x)=0\) because \(x\ne0\) is an actual root of \(D\).

Normalize \(P\) to be monic, which does not change any vanishing. The two conditions (2) give, respectively for degree two and three,

\[
 \begin{aligned}
 K_{2,x}(X)&\coloneqq X^2-\frac65xX+\frac3{10}x^2,\\
 K_{3,x}(X)&\coloneqq X^3-\frac{12}7xX^2+\frac67x^2X-\frac4{35}x^3,\\
 P&=K_{2,x}\quad\hbox{or}\quad P=K_{3,x}+uK_{2,x}\quad(u\in K).
 \end{aligned}
 \tag{4}
\]

Indeed both displayed polynomials satisfy both marks by direct calculation. Cancel the top one or two coefficients, and the remaining polynomial has degree at most one and satisfies both shifted primitive tests at the nonzero \(x\). The same Cauchy test forces the remainder to vanish. A nonzero polynomial of smaller degree has already been excluded by \(\deg S\ge5\).

## 3. The two exact divisibility obstructions

**Quadratic trace.** Since \(S\) is proportional to \(J_5\), one has \(J_5(x)=0\) and \(K_{2,x}\mid J_5\) as polynomials in \(X\). The constant coefficient of the remainder, after multiplication by a nonzero rational scalar, is

\[
 -29106x^5+89775x^4-94500x^3+35000x^2-1250.
 \tag{5}
\]

It is coprime to \(J_5(x)\) over \(\mathbb Q\), so these conditions cannot both hold in any characteristic-zero field.

**Cubic trace.** The fixed \(J_5,J_6\) are coprime over \(\mathbb Q\). Hence \(J_5(x)\ne0\): otherwise \(S(x)=0\) and the nonzero \(J_6\) coefficient would give \(J_6(x)=0\). Up to a nonzero scalar the only pencil member vanishing at \(x\) is \(J_5(x)J_6(X)-J_6(x)J_5(X)\). As \(D/X\) is divisible by \(X-x\), the monic cubic \(P\) must divide

\[
 \frac{J_5(x)J_6(X)-J_6(x)J_5(X)}{X-x}.
 \tag{6}
\]

This quotient is polynomial even in the indeterminate \(x\). Divide it in \(X\) by the monic \(K_{3,x}+uK_{2,x}\). Clear the fixed rational denominators and scalar contents of the three remaining coefficients \(R_0,R_1,R_2\). Each has degree three in \(u\); their degrees in \(x\) are \(10,9,8\). An actual solution would give a common zero of all three. The fixed-size resultants in \(u\) of \((R_0,R_1)\) and \((R_0,R_2)\) must therefore vanish at this \(x\). After exact polynomial division of their rational primitive parts by \(J_5(x)^3\), the two quotient polynomials have degrees \(33,30\) and are coprime over \(\mathbb Q\). Since \(J_5(x)\ne0\), both quotients would vanish, a contradiction.

[The exact replay](check.py) verifies the weighted moments, the monic remainders, the polynomial divisions, both projected quotient degrees, and explicit rational Bézout identities for all three coprimality claims. These identities hold after mapping \(\mathbb Q\) into any characteristic-zero field. The common-root implication uses a fixed-size Sylvester determinant: evaluation at the common \(u\) annihilates every shifted polynomial row, and the evaluation column is nonzero since it contains the evaluation of \(1\). Thus specialization cannot create a false nonvanishing conclusion, even at a degree drop. No approximate roots, signs or assertions about the numerical order of the original clocks are used.

At head length three the dormant bound \(\deg D\le4\) now excludes the quiet living origin. Length four with exactly four dormant clocks is also excluded. The remaining length-four five-dormant case uses a different moment budget and is outside this proof.
