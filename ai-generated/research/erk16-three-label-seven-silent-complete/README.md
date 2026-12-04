# Exactly seven nonorigin silent stages are impossible in the three-label chart

> **Scope correction:** The grade-three cyclic generator used below must be assumed or proved separately. The historical form of this argument does not handle the tilted grade-three line. See the [erratum](../erk16-seven-silent-grade-three-generator-erratum/README.md).

Let a real, strictly explicit 25-stage Runge–Kutta tableau satisfy ordinary rooted order sixteen, with \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), and three numerical labels on its physical quadratic reverse seed. Suppose \(\mathbf b\odot\mathbf q=0\) for the forward quadratic defect. Then there are **at least eight** individually silent original **nonorigin physical stages**.

The [silent-axis theorem](../erk16-low-seed-silent-axis-saturation/README.md) already gives at least seven. We exclude equality. In its [one-axis and exact-six reduction](../erk16-seven-silent-exact-six-head-pools/README.md), the invariant part \(V\subseteq F_5\) is the literal quadratic-defect axis, \(\mathbf w\) is an actual cyclic generator in \(F_3\), and \(P\) is a genuine quartic, with \(g_j=P(x_j)\ne0\) and \(\lambda_j=1\) on retained head reads. The first nonzero clean read (meaning \(g=0\) and \(\lambda x\ne0\)) has exactly six distinct predecessors that are heads; write their clocks \(x_1,\ldots,x_6\) in physical order and its clock as \(a\). The [collision and next-clock theorem](../erk16-seven-silent-sixth-head-clean-collision/README.md) gives \(a=x_6\) and forces a seventh distinct head clock before the next distinct nonzero clean clock. Such a next clean clock exists by the actual scalar quadrature and the live offseed count in the one-axis proof.

We show that this seventh head cannot exist before the next distinct nonzero clean clock.

## 1. The first seven heads have one extra accumulated scalar input

Assume a seventh head occurs in the indicated position, at \(x_7\). All nonzero clean scalar inputs before this head have numerical clock \(a\). None precedes the sixth head. Reads at clock zero or with \(\lambda=0\) have zero scalar inputs for powers \(m\ge1\).

Put \(\Lambda_n(X)=\prod_{j=1}^n(X-x_j)\). On the first seven head reads, divide the output rows by \(g_j\) and multiply the input columns by \(g_j\). Its top seven-point Newton functional on the head inputs is a scalar \(t\) times the top six-point Newton functional on the first six heads. To check this, strictness eliminates the last input. An input polynomial of degree at most four gives zero in the top output coefficient: the actual cyclic expressions put \(C^\ell\mathbf w\) in \(F_5\) for \(\ell\le3\) and in \(F_6\) for \(\ell=4\), so their unary advances lie in \(F_7\), whose head trace has degree at most five. The causal section corrections lie in the same space because \(AV\subseteq F_3\). Inputs evaluated on the first six distinct heads are represented by polynomials of degree at most five, so vanishing through degree four proves the asserted single functional.

On scalar input of power \(m=1,\ldots,6\), the correction in the original primitive has head degree at most five, since each discrepancy is in \(F_{m+1}\subseteq F_7\) and the section corrections are already in \(F_3\). Thus the top coefficient of the scalar equation reads
\[
 \sum_{j=1}^7\frac{x_j^{m+1}}{(m+1)g_j\Lambda_7'(x_j)}
       =t\sum_{j=1}^6\frac{x_j^m}{g_j\Lambda_6'(x_j)}+s a^m .
\tag{1}
\]
The constant \(s\) is the contribution of preceding clean reads at clock \(a\) to the seventh output row's top coefficient. Their first-six output contributions are zero by chronology. Both \(s\) and \(t\) may be zero.

At the actual first clean read at \(a\), its six nonzero head pools are \(\kappa/\Lambda_6'(x_j)\) with \(\kappa\ne0\). Denote the clean read's nonzero constant coordinate by \(\lambda_a\). Its actual scalar primitives give, for the same six degrees,
\[
              \sum_{j=1}^6\frac{x_j^m}{g_j\Lambda_6'(x_j)}
                      =\frac{\lambda_a a^{m+1}}{\kappa(m+1)} .
\tag{2}
\]
Substituting (2) into (1), multiplying by \(m+1\), and using \(H(X)=X^{m-1}\), yields
\[
 \sum_{j=1}^7\frac{k_j H(x_j)}{\Lambda_7'(x_j)}
       =\frac{t\lambda_a a^2}{\kappa}H(a)+s(X^2H)'(a),
                              \qquad k_j=x_j^2/g_j,\quad\deg H\le5 .
\tag{3}
\]

## 2. The coincident sixth head forces the quartic degree to drop

Because \(a=x_6\), (3) is a relation between eight jet coordinates: the seven head values and the derivative at the sixth head. They are independent through degree seven by Hermite interpolation; their annihilator on polynomials of degree at most five has dimension two. Exactly that annihilator is obtained by taking the sum of simple-pole coefficients of
\[
                  \frac{H(X)N(X)}{\Lambda_7(X)(X-a)},
                                  \qquad\deg N\le1.
\tag{4}
\]
Indeed these functions decay at least quadratically at infinity, so the sum is zero, and the two coefficients of \(N\) give independent functionals by the simple values at the six other heads.

At every simple head \(x_j\ne a\), compare (3) with the corresponding simple-pole coefficient in (4). This gives
\[
                N(x_j)=k_j(x_j-a),\qquad
                N(x_j)P(x_j)=x_j^2(x_j-a).
\tag{5}
\]
The argument does not divide by \(x_j\): if a simple head has clock zero the displayed equality is still exact. The degree-at-most-five polynomial \(NP-X^2(X-a)\) has these six distinct roots, so it is identically zero. This is impossible: \(P\) has degree four, while \(X^2(X-a)\) is a nonzero cubic and \(N\) is a polynomial. Therefore the seventh head cannot occur in the required position. This contradicts the next-clock theorem and excludes exactly seven nonorigin silent stages.

This is a written obstruction in the three-label, zero-weighted-quadratic branch. It is not a full width-25 stage exclusion.
