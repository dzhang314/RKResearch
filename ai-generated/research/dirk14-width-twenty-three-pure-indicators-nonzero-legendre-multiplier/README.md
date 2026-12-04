# Three true pure indicators force a nonzero exterior Legendre multiplier

**Theorem.** In a real original ordinary lower triangular 20-stage Runge–Kutta tableau of order at least fourteen with genuine numerical ranks \((e_6,e_7,e_{11})=(13,14,20)\), assume \(f_4=4\) and that its maximal clock-invariant pure subspace \(U_f\) has a basis of three disjoint actual indicators, each supported at one numerical clock. Write \(L_7(c)=u+wS(c)\) in its actual seventh pure space, with \(u\in U_f\) and \(w\) a genuine fourth-grade head. Then \(S\ne0\). This is independent of the weighted moving coupling, terminal position, signs, and whether the head has already been cleared on the indicator classes.

The [full-eleven ingress](../dirk14-width-twenty-unmarked-full-eleven-quadratic-support-three/README.md) supplies the true shifted seventh Legendre value \(L_7(c)\in F_7\). By \(z_f=3\), \(f_4=4\), and the [actual one-exit bands and degree cap](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md),
\[
       F_{4+j}=U_f+w\mathcal P_j(C),\qquad 0\le j\le3.
\]
In particular the actual indicator classes are pure at grade four, and every numerical clock has zero ordinary sum within each of those classes. In fact the order pairing with the constant vector already says the whole ordinary weight pool of each pure indicator is zero. Raw weights on it may be nonzero.

## 1. If \(S=0\), the exterior gives a fixed set of seven genuine receiving clocks

Suppose \(S=0\). Outside the three supports the literal shifted Legendre value is then zero, so every exterior numerical clock is one of its seven Gaussian nodes. All seven must occur on the exterior. If at most six occurred, the ordinary moment sum of the square of their hull polynomial would be zero: all exterior inputs vanish and each actual pure class has weight pool zero at its single clock. Its degree is at most twelve and its real integral on \([0,1]\) is positive, contradiction.

For each Gaussian node \(\rho\), subtract the three appropriate mask values from the degree-six Gaussian cardinal evaluated at the actual clocks. The result is a true \(E_6\) vector, with scalar profile equal to that cardinal, and with literal exterior support only at \(\rho\) and zero inside all three indicators. Its unary extension has scalar profile the cardinal's ordinary primitive. This primitive is nonzero at each of the other six Gaussian nodes by the exact 42-role primitive test, reproduced below.

Let \(x_1,x_2,x_3,x_4\) be the first four **distinct** exterior numerical labels in physical order, and let \(w_i\) denote the head at the actual first row witnessing \(x_i\). At each of these four rows there is a later first exterior Gaussian clock \(\rho\). The true lifted cardinal at \(\rho\) is literally zero through the current pivot, including all earlier rows of the indicator classes, so its actual unary output is zero there. Its pure correction is in \(F_7\), whose exterior part at that row is \(w_i Q(x_i)\), \(\deg Q\le3\). The nonzero scalar primitive therefore gives \(w_i\ne0\).

## 2. Four literal first appearances impose an impossible rank-four system

Write \(V_t(x)=\prod_{j\le t}(x-x_j)\) for \(t=3,4\), and \(J P(x)=\int_0^x P\). For both polynomials \(P=V_t,xV_t\), subtract the indicator values from \(P(c)\), using its actual value at each class clock. This results in a true grade \(\max(\deg P,4)\) vector with scalar profile \(P\). It vanishes on all three masks and on every exterior row through the first occurrence of each of the \(t\) labels: every such row uses one of those \(t\) numerical labels. Thus its unary output is also literally zero at all \(t\) witnesses. This uses no pivot diagonal assumption and does not forbid earlier exterior repeats.

For \(t=3\) the pure part of both outputs is in \(F_5\), with exterior \(w\mathcal P_1\). For \(t=4\), the output using \(V_4\) is also in that affine head band, whereas \(xV_4\) has pure output in \(F_6\), with exterior \(w\mathcal P_2\). Write \(d_i=1/w_i\), nonzero by §1. Since \(d_i JP(x_i)\) must equal a polynomial of the corresponding head degree at the required labels, barycentric interpolation gives
\[
\begin{aligned}
 \sum_{i=1}^3 d_i\frac{J[x^qV_3](x_i)}{V_3'(x_i)}&=0  &&(q=0,1),\\
 \sum_{i=1}^4 d_i x_i^q\frac{JV_4(x_i)}{V_4'(x_i)}&=0 &&(q=0,1),\\
 \sum_{i=1}^4 d_i\frac{J[xV_4](x_i)}{V_4'(x_i)}&=0 .
\end{aligned}
\]
These are five homogeneous constraints on the four literal reciprocal head values, not choices of a fitted head denominator. At both splitting primes 643 and 673, the exact matrix has rank four for each of the 140 choices of an unordered three-node set and its separately distinguished fourth node. Ordering the first three nodes only permutes its first three columns. The exact primitive test in §1 and all matrix checks use the actual seven-node split sets.

For the characteristic-zero implication, \(L_7\) has leading coefficient a unit at both primes, so its seven actual real algebraic roots are integral over \(\mathbb Z_{(p)}\). Reduce their full monic factorization at a prime over \(p\); the split polynomial has seven distinct roots, so the real roots reduce bijectively to those seven residue labels. All derivatives \(V_t'(x_i)\), the Gaussian cardinal normalizations and the primitive denominators through seven are units under this reduction. A zero exact primitive or failure of rank four would reduce to one of the forbidden checks. Rank four over the real algebraic number field is also rank four over \(\mathbb R\), where the unknown reciprocals can be arbitrary. Hence the exact system has only the zero vector, contradicting the actual nonzero head values.

This proves the denominator is genuinely nonzero even if the physical terminal lies inside an individually nonzero-weight auxiliary indicator. It supplies only this denominator guard, not a stand-alone proof excluding all three-indicator charts or a new stage bound.

## Replay

The fast path checks modular ranks by elimination and the direct path uses explicit determinant expansions at the other splitting prime. Both paths reconstruct every primitive and check all 42 distinct Gaussian pairs and 140 rank cases. No prior result with a nonzero denominator premise is invoked to prove that premise.
