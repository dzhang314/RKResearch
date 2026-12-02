# Exact quartic obstruction for the two original dormant primitives

**Scalar statement.** Let \(K\) be a field of characteristic zero. Let \(x,y\in K\) be distinct and nonzero and \(R\in K[X]\) have degree four. The three conditions
\[
 \int_0^1 X^{k+1}R(X)(X-x)(X-y)\,dX=0\quad(0\le k\le4),\qquad
 \int_0^x X R(X)\,dX=0,\qquad
 \int_y^1 R(X)\,dX=0
\]
are incompatible. Integrals here mean evaluation of the formal polynomial primitive; no order or completeness of \(K\) is required. The same proof includes \(y=1\) without using the tautological backward equation at one.

## The polynomial fixed by its two witnessed roots

The polynomial \(R(X)(X-x)(X-y)\) has degree six. The five weighted moments place it in the [degree-five/six Jacobi plane](../rk-native-weight-x-jacobi-six-plane/RKWeightXJacobiSixPlane.lean). Write the two basis polynomials as \(J_5,J_6\), with the normalization in that file. Its \(J_6\) coefficient is nonzero by degree. Also \(J_5(y)\ne0\): otherwise the root at \(y\) forces \(J_6(y)=0\), contradicting their exact integer Bézout relation. Consequently
\[
 (X-x)(X-y)R(X)
 \text{ is a nonzero scalar multiple of }
 J_6(X)J_5(y)-J_5(X)J_6(y).
\]

Define two polynomial divided differences, using \(Z\) as the polynomial variable:
\[
 F(Z,y)\coloneqq\frac{J_6(Z)J_5(y)-J_5(Z)J_6(y)}{Z-y},\qquad
 P(Z;x,y)\coloneqq\frac{F(Z,y)-F(x,y)}{Z-x}.
 \tag{1}
\]
Each is a polynomial before specializing either parameter: the numerators vanish on the respective diagonals. The witnessed root at \(x\ne y\) gives \(F(x,y)=0\), and \(R(Z)\) is a nonzero scalar multiple of \(P(Z;x,y)\). Define
\[
 f(x,y)\coloneqq F(x,y),\qquad
 p(x,y)\coloneqq\sum_{j=0}^4\frac{[Z^j]P}{j+2}x^j,\qquad
 q(x,y)\coloneqq\sum_{j=0}^4\frac{[Z^j]P}{j+1}\sum_{i=0}^j y^i .
 \tag{2}
\]
The forward primitive is \(x^2p(x,y)\) after removing the same nonzero scale, and the backward primitive is \((1-y)q(x,y)\). Hence \(f=p=0\), and \(q=0\) if \(y\ne1\). Neither inference divides by a possibly zero expression: \(x\ne0\) is a premise, and \(y=1\) is treated separately.

## Integer identities, without specialized degree assumptions

The exact replay replaces \(f,p,q\) by primitive integer polynomials \(f_0,p_0,q_0\) with a documented nonzero rational scaling for each. The resulting bidegrees are \((5,5),(4,5),(4,9)\). The included coefficient tape gives explicit identities
\[
  A f_0+B p_0=N_1(x),\qquad
  D f_0+E q_0=N_2(x),\qquad
  U N_1+V N_2=m\ne0.
\]
The two univariate polynomials \(N_1,N_2\) have degree 40. The first two identities are obtained by a fraction-free coefficient solve over \(\mathbb Z[x]\). The replay multiplies out and checks both polynomial identities after obtaining the candidates; it also checks the final integer Bézout equality. Thus specialization is valid even if any \(y\)-degree drops at the actual \(x\). At \(y=1\), a separate checked integer Bézout identity for \(f_0(x,1)\) and \(p_0(x,1)\) has nonzero constant.

Run the following command to reproduce certificate.json exactly with SymPy:

    python3 check.py

All operations use exact integers or rationals. This is an exact written scalar proof with coefficient receipts, not the native verification of those tapes or a new numerical stage bound. The [physical dormant-port theorem](../erk12-native-cyclic-rank-two-dormant-ports/ERK12WidthEighteenCyclicRankTwoDormantPorts.lean) supplies the separately proved row chronology and two primitives; it is not used to prove the scalar statement here.
