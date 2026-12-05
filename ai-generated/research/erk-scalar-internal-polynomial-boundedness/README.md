# Scalar internal polynomials characterize coefficient blow-up at fixed full-degree stability polynomial

For an \(s\)-stage explicit RK tableau, the scalar test equation has internal stage and output-perturbation polynomials
\[
 \mathbf P(z)\coloneqq(I-zA)^{-1}\mathbf1,\qquad
 \mathbf W(z)^T\coloneqq\mathbf b^T(I-zA)^{-1},
 \qquad \mathbf Q(z)^T\coloneqq z\mathbf W(z)^T.
\tag{1}
\]
These refer to the direct Butcher implementation: a unit perturbation of the \(i\)-th stage value, immediately before evaluating the right-hand side, produces the output perturbation \(Q_i(z)\) on the scalar test equation. The absolute-stability polynomial is
\[
 R(z)=1+z\mathbf b^T\mathbf P(z)
     =1+\sum_i Q_i(z)=1+\sum_{j=1}^s r_j z^j.
\]
We suppose its degree is exactly \(s\), so \(\kappa\coloneqq r_s\ne0\).

With real coefficients, write \(\|f\|_{\mathrm{coeff}}\) for the maximum absolute polynomial coefficient, and define
\[
\begin{aligned}
 H&\coloneqq\max\left(1,\max_i\|P_i\|_{\mathrm{coeff}},
                             \max_i\|Q_i\|_{\mathrm{coeff}}\right),\\
 M&\coloneqq\max\left(1,\max_{i>j}|a_{ij}|,\max_i|b_i|\right).
\end{aligned}
\tag{2}
\]
Since \(Q_i=zW_i\), either \(W_i\) or \(Q_i\) has the same maximum coefficient magnitude.

**Theorem.**
1. The polynomials \(P_i\) and \(R\) determine the entire tableau uniquely. In fact the polynomials \(Q_i\) alone do so.
2. For fixed \(s\), if \(|r_s|\ge\kappa_0>0\) and all coefficients of \(R\) are bounded by a fixed constant, then
\[
                              \boxed{M\le C H^2 .}               \tag{3}
\]
The constant depends only on those bounds and \(s\). This also holds for any fixed full-degree \(R\). The exponent two is optimal for every \(s\ge3\), even at any fixed \(R\).
3. Without a bound on the lower coefficients of \(R\), but still with \(|r_s|\ge\kappa_0>0\), one has the unconditional bound \(M\le C_{s,\kappa_0}H^{s-1}\) for \(s\ge2\). The sharper exponent in (3) does not hold in general without controlling \(R\).

The proof is a triangular matrix factorization using the forward and backward polynomials. It replaces independent triangular solves, whose bounds compound degree by degree, by one stability-moment matrix.

## 1. Reconstruction and the stability-moment factorization

Let \(J\) denote the \(s\times s\) lower shift, with \(J_{i+1,i}=1\) and all other entries zero. Define the two lower triangular matrices
\[
 U_{ij}\coloneqq (A^{j-1}\mathbf1)_i,\qquad
 V_{ij}\coloneqq (\mathbf b^T A^{s-i})_j.
\tag{4}
\]
The rows of \(U\) are the coefficients of \(P_i\) in ascending degree; the columns of \(V\) are the coefficients of \(W_j\) in descending degree. All their entries have magnitude at most \(H\). At maximum degree, a single strictly triangular path contributes:
\[
\begin{aligned}
 U_{ii}&=a_{i,i-1}\cdots a_{21},\
 V_{ii}&=b_s a_{s,s-1}\cdots a_{i+1,i},\
 U_{ii}V_{ii}&=\kappa .
\end{aligned}
\tag{5}
\]
The empty path is interpreted as one. Hence both matrices are invertible. Directly from (4),
\[
 AU=UJ,\qquad VA=JV,\qquad
 A=UJU^{-1}=V^{-1}JV .
\tag{6}
\]
The vector \(\mathbf b^T\) is the last row of \(V\); alternatively the row \((r_1,\ldots,r_s)\) equals \(\mathbf b^TU\). This proves the reconstruction assertions. The algebraic identities also hold over every commutative unital ring when \(\kappa\) is a unit: (5) makes every diagonal factor a unit, so the triangular inverses exist.

Most importantly,
\[
 (VU)_{ij}=\mathbf b^T A^{s-i+j-1}\mathbf1
   =\begin{cases}r_{s-i+j}&j\le i,\\0&j>i.\end{cases}
\]
Thus the product is the lower triangular Toeplitz matrix
\[
 VU=T,\qquad
 T=\kappa I+\sum_{d=1}^{s-1}r_{s-d}J^d.
\tag{7}
\]
Write \(N=T-\kappa I\); then \(N^s=0\) and
\[
 T^{-1}=\frac1\kappa\sum_{m=0}^{s-1}(-N/\kappa)^m,
 \qquad A=UJT^{-1}V .
\tag{8}
\]
When \(R\)'s coefficients are bounded and \(|\kappa|\) bounded away from zero, every entry of \(T^{-1}\) is bounded uniformly. Equation (8) bounds every entry of \(A\) by a constant times \(H^2\); also \(b_i=W_i(0)\), of magnitude at most \(H\). This proves (3).

For the general case, \(|r_j|\le sH\) since \(R-1=\sum Q_i\). Expand \(JT^{-1}=\sum_{d=1}^{s-1} t_dJ^d\). The coefficient \(t_d\) is a sum of products of at most \(d-1\) of the \(r_j\), with denominators powers of \(\kappa\). Thus \(|t_d|\le C H^{d-1}\) and \(|\kappa t_d|\le C H^{d-1}\). For \(d\le s-2\), each entry of \(t_d UJ^d V\) is consequently \(O(H^{d+1})=O(H^{s-1})\). The apparently larger term at \(d=s-1\) is special: \(UJ^{s-1}V=U_{ss}\kappa\mathbf e_s\mathbf e_1^T\), so it too is \(O(H^{s-1})\). This proves assertion 3.

## 2. The quadratic exponent at fixed R is sharp

Fix any real \(R(z)=1+\sum_{j=1}^s r_j z^j\) with \(r_s\ne0\), and let \(s\ge3\). For a parameter \(L\ge1\) take the explicit matrix with entries
\[
 a_{21}=1/L,\qquad a_{31}=-L^2,\qquad a_{32}=L^2,
 \qquad a_{i,i-1}=1\quad(4\le i\le s),
\]
and all others zero. Its forward polynomials are
\[
 P_1=1,\quad P_2=1+z/L,\qquad
 P_i=\sum_{j=0}^{i-3} z^j+Lz^{i-1}\quad(i\ge3).
\tag{9}
\]
They have nonzero leading coefficients. Choose the unique \(\mathbf b\) satisfying \(\sum_i b_i P_i=(R-1)/z\). The descending coefficients in (9) give \(b_i=O_R(1/L)\) for \(i\ge3\), then \(b_2,b_1=O_R(L)\).

In particular when \(s=3\), \(b_3=r_3/L,\ b_2=Lr_2,\ b_1=r_1-Lr_2-r_3/L\), so the top coefficient is exactly \(r_3\ne0\). Here the backward polynomials are explicitly
\[
 W_3=r_3/L,\quad W_2=Lr_2+Lr_3z,\quad
 W_1=b_1+(r_2-Lr_3)z+r_3z^2.
\]

The backward recurrence \(W_i=b_i+z\sum_{j>i}a_{ji}W_j\) shows first \(W_i=O_R(1/L)\) in coefficient norm for \(i\ge3\). Next \(W_2=b_2+zL^2W_3\), and \(W_1=b_1+z(W_2/L-L^2W_3)\), both are \(O_R(L)\). Therefore \(H\) is bounded above and below by positive constant multiples of \(L\), while \(M\) grows as \(L^2\). No exponent smaller than two can hold uniformly, even for exactly this fixed stability polynomial.

For two stages the exponent is one: \(a_{21}\) is a coefficient of \(P_2\) and \(b\) consists of constant coefficients of \(W_i\). The full-degree fixed-\(R\) family \(a_{21}=L,\ b_2=r_2/L,\ b_1=r_1-b_2\) attains it.

The bounded-\(R\) assumption is essential for (3). For example, at four stages put \(L=n^2\) for \(n\ge1\), and take
\[
 A=\begin{pmatrix}
 0&0&0&0\\
 L^{-1}&0&0&0\\
 \sqrt L-L&L&0&0\\
 L^{5/2}-L&-L^{5/2}&L&0
 \end{pmatrix},\qquad
 \mathbf b^T=(0,0,\sqrt L,L^{-1}) .
\]
Then
\[
\begin{aligned}
 &P_1=1,\quad P_2=1+z/L,\quad
 P_3=1+\sqrt L z+z^2,\quad P_4=1+Lz^3,\\
 &W_1=(L-1)z+(\sqrt L-L)z^2+z^3,\quad
 W_2=Lz^2,\quad W_3=\sqrt L+z,\quad W_4=L^{-1}.
\end{aligned}
\]
Here \(H=L\), \(M=L^{5/2}\), and \(r_4=1\), but \(r_2=L\) is unbounded. Thus the general case cannot be given exponent two. We do not claim that \(s-1\) is the best general exponent.

## 3. Why both directions and full degree matter

The forward and backward bounds individually are insufficient. For the two-stage fixed-\(R\) family \(a_{21}=L\) above, all \(Q_i\) remain bounded although \(P_2\) and \(a_{21}\) diverge. Reversing the scaling to \(a_{21}=1/L\), the \(P_i\) remain bounded but \(b_2=r_2 L\) and the backward polynomials diverge.

If the full-degree condition is omitted, even the joint polynomials can miss arbitrary coefficient growth. For example, take three stages with \(a_{31}=L,\ a_{32}=-L\), all other entries zero, and \(\mathbf b^T=(1,0,0)\). Then \(P_i=1\) for all \(i\), \(\mathbf Q^T=(z,0,0)\), and \(R=1+z\) independently of \(L\). Here the top-degree coefficient vanishes, and the triangular reconstruction is singular.

## 4. Consequence for nearly higher-order minimal-stage methods

The coefficient norm in (2) is convenient for exact algebra, but not necessary. For any fixed real interval \(I\) of nonzero length, the norms of bounded-degree polynomials obtained by evaluating on \(I\) and by taking maximum coefficient are equivalent, with constants depending only on the degree cap and \(I\). For example, evaluate at \(s+1\) distinct fixed points and invert the Vandermonde matrix. Hence (3) also holds with
\[
 H_I\coloneqq\max\left(1,\max_i\sup_{z\in I}|P_i(z)|,
                            \max_i\sup_{z\in I}|Q_i(z)|\right).
\tag{10}
\]

Suppose an \(s\)-stage real explicit tableau approaches order \(s\) for \(s\ge5\), with factorial-normalized maximum residual \(\delta\to0\). The tall conditions imply \(r_j\to1/j!\) for every \(1\le j\le s\). In particular the stability coefficients are bounded and \(r_s\) stays bounded away from zero. The limiting truncated exponential is strictly between zero and one on \([-1/4,-1/8]\), by the alternating-series estimate, so that fixed interval lies in the stability regions of all sufficiently close approximants.

By (3) and (10), bounded internal polynomials there would imply bounded tableaux, hence a subsequence with an exact \(s\)-stage order-\(s\) limit. The ordinary stage barrier forbids it. Thus the joint internal polynomial measure diverges even on a fixed interval of strict absolute stability. More quantitatively, any proved coefficient-residual barrier \(\delta M^{\alpha}\ge K>0\) supplies
\[
                  H_I\ge c\,\delta^{-1/(2\alpha)}.
\tag{11}
\]
For example, the sharp unrestricted exponent \(\alpha=2\) at order five gives divergent internal magnitudes at least of order \(\delta^{-1/4}\); the unrestricted linear obstruction at order six gives at least \(\delta^{-1/2}\). When measuring on the entire absolute-stability region, the same lower bounds follow since it contains this fixed interval.

On a fixed stable interval or a bounded-stability-polynomial family, the first-stage perturbation polynomial need not be measured separately: \(Q_1=R-1-\sum_{i\ge2}Q_i\) bounds it from the other perturbations and \(R\).

These are statements about a mathematically prescribed direct Butcher implementation and the scalar standard test equation, not a universal predictor of nonlinear roundoff or actual ODE errors. The result provides a sharp algebraic explanation of how joint scalar internal polynomials detect large tableau coefficients that the stability polynomial alone cannot see. In practical comparisons of ordinary well-conditioned methods, predictive accuracy remains a separate empirical question.

## Verification

The Toeplitz factorization strengthens the direct triangular-elimination compactness argument and establishes its sharp exponent under bounded stability polynomials. The companion `verify.py` symbolically checks the factorization and unique-path identities at small sizes, the exact fixed-polynomial counterexamples and the unbounded-polynomial example. These serve as independent exact checks of the general proofs; no numerical optimization or Lean-native verification is claimed.
