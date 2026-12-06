# Exact reconstruction of Hairer, Ono and Curtis high-order formulas

We use zero-based stage indices, as in the preceding Feagin packet. All coefficient operations below occur in explicit finite-dimensional rational algebras evaluated on the specified real branches. The full exact coefficients are in the three exact-tables JSON files.

## Hairer's order-ten construction and Ono's order-ten variant

Both methods use six Gauss–Lobatto nodes \(0=x_0<x_1<x_2<x_3<x_4<x_5=1\), with interior numbers ordered as \(x_2,x_4,x_3,x_1\) at stages 8–11. Their paired clocks are the same four pairs of values, placed in stages 1 and 15, 2 and 14, 5 or 6 and 12 or 13. Use \(w\coloneqq1-x_1\), \(v\coloneqq1-c_{\rm low}\), \(t\coloneqq1-c_{\rm high}\) for the two matching clocks at stages 5 and 6. The forward and backward relations give

\[
 t=\frac{w(4v-3w)}{6v-4w},\qquad
 c_2=\frac{1+2c_{\rm low}}{3},\qquad c_3=\frac32c_2. \tag{1}
\]

The first of the two clocks occurs at stage 5; the other at 6. With \(c_5\) the first, the forward moment equation for stage 5 determines

\[
 c_4=c_5\frac{4c_3-3c_5}{6c_3-4c_5},\qquad
 c_7=x_2\frac{20c_5c_6-15(c_5+c_6)x_2+12x_2^2}{30c_5c_6-20(c_5+c_6)x_2+15x_2^2}. \tag{2}
\]

Each relation in (1)–(2) is the integral of a polynomial vanishing on the available interpolation nodes. The two matched output weights at each clock are opposite; the other output weights are the Lobatto quadrature weights.

For Hairer, the source high clock \(c_5\) and clock \(c_1\) are not recovered as simple exact rationals from the supplied finite-decimal data. We choose \(c_1=435913944423/832916685847,\ c_5=34303826717/44744861870\), retaining all the mathematical clock relations. Opposite weights on stages 1,2,5,6 are respectively \(-1/26,-1/11,-12/89,-1/9\). The exact linear chart has 206 equations, 85 nonzero entries and rank 84. The remaining free entry is \(a_{10,7}\). The source scalar stability polynomial satisfies the grade-eleven chain condition to its full decimal precision; imposing that condition exactly yields an affine scalar equation in this free entry. Exact polynomial recurrence verifies its degree one and nonzero coefficient of the unknown. This preserves scalar linear order eleven, while the ordinary nonlinear order remains ten. The exact reconstructed family's maximum source coefficient discrepancy is approximately \(7.04\cdot10^{-22}\). It is *not* claimed to be the author's literally identical optimized set of constants.

For Ono10, the source exact rational choices are recovered: \(c_1=13705/40819,\ c_5=c_{\rm low}=2880/9947\). Here stage 6 is the high clock. The weights at stages 1,2,6,5 are respectively \(-13/593,-30/529,107/598,-19/339\). The exact system has 216 equations, 85 variables and full rank 85. No arbitrary free coefficients remain. Every source coefficient matches to approximately \(4.66\cdot10^{-85}\) absolute precision.

## Ono's order-twelve formula

Use the seven-point Lobatto rule with interior clocks in ascending order at stages 12–16. The four rational clock choices are \(c_1=1/4,c_5=1/6,c_8=1/5,c_9=1/3\). The other early rational clocks satisfy

\[
\begin{aligned}
 c_2&=(1+2c_5)/3,& c_3&=3c_2/2,\\
 c_4&=c_5(4c_3-3c_5)/(6c_3-4c_5),&
 1-c_6&=\frac{(1-c_8)\,[4(1-c_5)-3(1-c_8)]}{6(1-c_5)-4(1-c_8)}.
\end{aligned}
\]

The triple forward relation yields \(c_7\). The backward triple relation and forward quadruple relation yield \(c_{10}\) and \(c_{11}\); reconstruct12.py describes the complete algebraic expressions. The matching clocks occur at pairs \((1,23),(2,22),(5,21),(6,20),(8,19),(9,18),(10,17)\). The seven opening weights are respectively \(-.11,-.17,-.19,-.21,-.23,-.27,-.29\), exact rationals. All other nonzero weights come from Lobatto quadrature. The exact system of 485 equations in 160 nonzero entries has rank 160, with no remaining free coefficients. The reconstructed actual source tableau matches to better than \(4.76\cdot10^{-84}\).

The three tableaux above satisfy the exact short rooted-tree sufficient theorem in the preceding [Feagin packet](../erk-accuracy-feagin-exact-reconstruction/SYMMETRY-PROOF.md). Their certificates require only subtree orders through seven, seven and nine, respectively. Nonzero interval-enclosed principal defects prove their orders are exactly ten, ten and twelve. The chain residual of Hairer10-nearby additionally vanishes at grade eleven as an exact equality in its coefficient algebra.

## Curtis's eighteen-stage order-ten formula

This has a different construction: repeated quadrature nodes split their positive weights instead of canceling opposite output weights. Only the stages \(0,11,12,13,14,15,16,17\) have nonzero weights, and each has stage-extension order six. Curtis's first internal clocks are

\[
 c_5=c_7(6+\sqrt6)/10,\quad c_6=c_7(6-\sqrt6)/10,\quad
 c_1=c_2=2c_5/9,\quad c_3=3c_1/2,\quad
 c_4=15c_1/4,\quad c_8=3c_7/4. \tag{3}
\]

Indeed, exact integration of the polynomials \(x(x-c_5)(x-c_6)\) and \(x^2(x-c_5)(x-c_6)\) to \(c_7\), by the stage-7 row supported on \(0,c_5,c_6\), gives the normalized sum and product of these clocks, \(6/5,3/10\).

The first nonzero nonendpoint quadrature stage is 11, with \(c_{11}=x_3\) and support \(0,c_7,c_8,x_1,x_2\) (six-point Lobatto rule). Therefore \(c_7\) satisfies

\[
 \int_0^{x_3} x(x-x_1)(x-x_2)
           (x-c_7)(x-3c_7/4)\,dx=0. \tag{4}
\]

This quadratic has coefficients in the Lobatto algebra. The branch matching the mathematical source is selected by a positive square root and interval comparison. The resulting 32-dimensional quadratic coefficient algebra includes (3). All remaining clocks are simple repetitions of the known Lobatto nodes. Output weights at the two copies of \(x_3\), and at the two copies of \(x_4\), are equal halves of their Lobatto weight; the other quadrature weights are unchanged.

The exact sparse linear chart initially has rank 85 in 88 variables and three free values \(x=a_{16,8},y=a_{16,12},z=a_{16,15}\). These are variables in an algebraic derivation, not three arbitrarily rounded constants. The required backward contractions \( \mathbf d_1^T\! A\boldsymbol{\Phi}_u(A)=0\), \(|u|=7\), give 48 exact equations in the six monomials \((x,y,z,xz,yz,z^2)\). These are computed by expanding \(\mathbf d_1^TA\) in the three free coefficients; the stage weight vectors through this grade may be held fixed because all the varying entries occur at later quadrature sites. The independent final certificate verifies the required identities without relying on this inference. The row \(\mathbf d_1^T\) itself depends affinely only on \(z\). Exact row elimination has rank three. Its equations fix \(z\) exactly, express \(x\) affinely in \(xz\), and express \(yz\) affinely in \(y\) once \(x,z\) are fixed. Substituting the actual monomial definitions gives a fully determined exact solution in the same coefficient algebra; both divisions are verified invertible. No nonlinear numerical optimization is involved. The final full coefficient discrepancy from the 85-digit source is less than \(4.76\cdot10^{-85}\).

### A short sufficient proof for Curtis

Let \(\mathbf E_t\) and \(\mathbf d_a^T\) be the stage-extension defects and backward rows of the earlier symmetry proof. The exact certificate verifies:

1. The quadrature moment conditions through order ten.
2. \((\mathbf E_t)_i=0\) on every nonzero output stage whenever \(|t|\le6\).
3. \(\mathbf d_0=0\). Each of \(\mathbf d_1,\mathbf d_2\) is supported on the repeated-clock pairs \((11,15),(13,16)\), with opposite entries on each pair.
4. Every \(\mathbf d_1^T A\boldsymbol{\Phi}_u(A)=0\) for \(|u|=7\).

For any tree of order at most ten, expanding its elementary weight into stage defects, no product with at least two defects can contribute: on any nonzero output stage, each nonzero defect must have order at least seven, but the children's total order is at most nine. A single-defect contribution has the form \(\mathbf b^T C^a\mathbf E_t\), \(a+|t|\le9\). It is already zero if \(|t|\le6\), so it remains to handle \(a\le2\).

We claim \(\mathbf d_a^T\boldsymbol{\Phi}_t(A)=0\) for these \(a,t\). The claim is immediate for \(a=0\). For \(a=2\), we have \(|t|\le7\), so every child has size at most six; \(\boldsymbol{\Phi}_t\) has equal components within the supported pairs by equal clocks and stage-extension order six. For \(a=1\), \(|t|\le8\). The same argument applies unless a child has size seven; then that child is the sole child, and hypothesis 4 is precisely the desired contraction. This proves the claim.

Now the induction on \(|t|\) of the preceding symmetry proof applies without change: \(\mathbf d_a^T\boldsymbol{\Phi}_t=0\), together with the already proved elementary weights of \(t\) and its rooted sum with \(a+1\) copies of \([\bullet]\), implies \(\mathbf b^TC^a\mathbf E_t=0\). Their root children are strictly smaller than \(t\); the expansion can therefore be used inductively. This proves all 1,205 ordinary order conditions. The exact checks count 296 stage-extension component identities and 48 final backward contractions (plus 74 equal-pair checks). Only trees of order at most seven are needed; rigorous Arb principal residual enclosures separately prove order exactly ten.

This proof is an exact algebraic sufficient theorem specialized to the reconstructed Curtis chart. It does not infer zero ordinary-order residuals from closeness to the source decimals or from interval arithmetic, and it is not a new minimum-stage result.
