# A confluent-Vandermonde identity for causal integration

The determinant below is an exact algebraic identity for formal polynomial integrals. It does not require ordered clocks or positive quadrature weights. Over the reals it is the algebraic alternative to the signed-interval proof in the three-row exterior F5 no-go.

Let \(m\ge1\), let the endpoint be \(t_0\), and let \(t_1,\ldots,t_m\) be the other clocks. Set
\[
        g_0(T)\coloneqq\prod_{i=0}^{m-1}(T-t_i).
\]
Define the \(m\times m\) matrix with rows \(k=0,\ldots,m-1\) and columns \(j=1,\ldots,m\), in those orders, by
\[
        M_{k,j}\coloneqq\int_{t_j}^{t_0}g_0(T)T^k\,dT.
\]
Integration here means evaluation of the polynomial antiderivative at the stated upper endpoint minus its value at the lower endpoint. Then
\[
 \det M=
 \frac{(-1)^{m(m+1)/2}}{(2m)!}
 \prod_{0\le i<j<m}(t_j-t_i)^3
 \prod_{0\le i<m}(t_m-t_i)^2 .
\]
In particular its determinant is nonzero for pairwise distinct clocks over a characteristic-zero field. The identity makes sense over any commutative unital ring in which \((2m)!\) is a unit; if every displayed clock difference is also a unit, it makes the matrix invertible there.

## Proof, including orientation and constants

Use the following \(2m+1\) polynomials, in the stated order, as a replacement for \(1,T,\ldots,T^{2m}\):
\[
     1,T,\ldots,T^m,F_0,\ldots,F_{m-1},
       \qquad F_k(z)\coloneqq\int_{t_0}^{z}g_0(T)T^k\,dT .
\]
Since \(F_k\) has degree \(m+k+1\) and leading coefficient \(1/(m+k+1)\), the replacement factor is \(m!/(2m)!\). Treat both sides as polynomial identities over rational indeterminates before specialization.

Evaluate this basis using the confluent row order
\[
 \operatorname{ev}_{t_0},\operatorname{ev}'_{t_0},
 \operatorname{ev}_{t_1},\operatorname{ev}'_{t_1},\dots,
 \operatorname{ev}_{t_{m-1}},\operatorname{ev}'_{t_{m-1}},
 \operatorname{ev}_{t_m}.
\]
On the monomial basis its determinant is
\(\prod_{i<j<m}(t_j-t_i)^4\prod_{i<m}(t_m-t_i)^2\).
Indeed begin with ordinary Vandermonde rows at \(t_i,t_i+\epsilon_i\) interleaved in this same order, subtract the row at \(t_i\) from the row at \(t_i+\epsilon_i\), divide it by \(\epsilon_i\), and specialize \(\epsilon_i=0\). The within-site differences are just the removed \(\epsilon_i\); the four or two other differences give the powers shown. This verifies the sign for the interleaved orientation.

Subtract the first value row from every other value row. Move the derivative rows, preserving their order, immediately after the first value row. Each derivative row at \(t_i\) crosses exactly \(i\) value rows, a total row sign \((-1)^{m(m-1)/2}\). Expand along the constant column. The derivative block on \(T,\ldots,T^m\) has determinant \(m!\prod_{i<j<m}(t_j-t_i)\). Its block on the \(F_k\) is zero, because \(F'_k(t_i)=g_0(t_i)t_i^k=0\) at every anchored clock. The other diagonal block, on the remaining value rows, has entries \(F_k(t_j)-F_k(t_0)\) and is \(-M^{\mathsf T}\). Its determinant is \((-1)^m\det M\). Combining the two determinant evaluations and the replacement factor gives the displayed formula.

For \(m=3\), with \(t_0=u,t_1=b,t_2=x,t_3=y\), the sign is positive, the denominator is \(720\), and the product is
\[
     (b-u)^3(x-u)^3(x-b)^3(y-u)^2(y-b)^2(y-x)^2.
\]
The accompanying SymPy replay `rk-causal-confluent-integral-20261204.py` verifies the full multivariate identity, not only numeric samples, for \(m=1,2,3\), and for \(m=4\) after translating \(t_0\) to zero. Translation changes the monomial row basis by a unit lower-triangular matrix, so the anchored symbolic check is sufficient.

## Causal corollary and its hypotheses

Suppose a bank's first \(m\) honest rows, at \(t_1,\ldots,t_m\), act on polynomial inputs by a literal strictly lower-triangular map \(U\) of their evaluated honest coordinates: the output at \(t_j\) is a linear combination only of \(g(t_i)\) for \(i<j\). Any old origin, rough, mirror, or additional dependency must already have been shown absent from this map or subtracted exactly. Do not replace that condition merely by an ordering of clock values.

Suppose also that for every \(g\) of degree at most \(2m-1\) with \(g(t_0)=0\), the defect
\[
                U(g)-\left(\int_{t_j}^{t_0}g(T)\,dT\right)_{j=1}^{m}
\]
belongs to one fixed subspace of dimension at most \(m-1\). Take \(g=g_0 h\) for \(h\in P_{m-1}\). These inputs have the required degree and vanish at \(t_0,t_1,\ldots,t_{m-1}\), so \(U(g)=0\) at all \(m\) honest rows by actual causality. The \(m\) integrals span the full \(m\)-dimensional space by the identity, a contradiction. This is a reusable rank obstruction only after the stated literal inputs, degree and fixed defect-rank hypotheses are earned. It does not by itself impose any general Runge–Kutta stage bound.
