# The scalar stability function on the sharp residual/principal family

Status: independently audited written supplement to `rk-lstable-residual-principal-pareto`. This addresses the special minimum-stage positive-weight algebraically stable L-stable class, not arbitrary RK tableaux with the same scalar stability function.

## 1. At the minimum stage dimension, the residual objective is fixed by the stability function

Consider an invertible real RK matrix with positive b, algebraic stability, L-stability and ordinary order at least \(2N\). The even-order Gram extension in `rk-implicit-stage-residual-minimax` gives
\[
 \|\ell^\top\|_{B^{-1}}^2\ge
              N^2+\frac{2N+1}{1+C_N^2 r_*},\qquad
 C_N=\binom{2N}{N},
 \quad \ell^\top=b^\top A^{-1},
 \tag{1}
\]
where \(r_*\) is the relative defect of the principal tree with two N-vertex chains. Its orthogonal residual direction is nonzero (the reconstruction value is nonzero), so the N+1 chain weight vectors \(j!A^j\mathbf1,\ 0\le j\le N\), are linearly independent. In particular the stage count is at least \(N+1\), and if it equals \(N+1\), (1) is equality. The denominator is strictly positive. The universal algebraic-stability identity from the Pareto packet gives
\[
     r_{\rm tall}=(-1)^N C_N r_* .
\]
Define the real parameter
\[
       \lambda\coloneqq1+C_N^2r_*
                       =1+(-1)^N C_N r_{\rm tall}>0 .
 \tag{2}
\]
At exactly N+1 stages the negative-real residual minimax value is therefore
\[
                       {\cal R}=\frac12\sqrt{N^2+(2N+1)/\lambda}.
 \tag{3}
\]
In this scoped class, unlike general internal-error measures, this quantity is determined by the scalar stability function: its coefficient of \(z^{2N+1}\) determines \(r_{\rm tall}\). With additional stages only the lower bound (1) follows.

The entire possible scalar function at N+1 stages is also specified explicitly by \(\lambda\). Define the normalized Padé polynomials
\[
 \begin{split}
 P_{m,n}(z)&\coloneqq
    \sum_{j=0}^m\frac{(m+n-j)!m!}{(m+n)!(m-j)!j!}z^j,\\
 Q_{m,n}(z)&\coloneqq P_{n,m}(-z).
 \end{split}\tag{4}
\]
Write the diagonal pair \(P_d=P_{N,N},Q_d=Q_{N,N}\) and the right-Radau pair \(P_r=P_{N,N+1},Q_r=Q_{N,N+1}\). Then
\[
 \boxed{\qquad
   R(z)=\frac{(1-\lambda)P_d(z)+\lambda P_r(z)}
                 {(1-\lambda)Q_d(z)+\lambda Q_r(z)} .
 \qquad}\tag{5}
\]
This is a linear combination of the two *polynomial pairs*, not a convex combination of the two rational functions.

For a self-contained confirmation of the coefficient facts in (4), set \(M=m+n\). The coefficient of \(z^k\) in \(Q_{m,n}e^z\) is
\[
 \frac1{M!}\sum_{j=0}^{\min(n,k)}
                  (-1)^j\binom nj\frac{(M-j)!}{(k-j)!}.
\]
For \(k\le M\), the factorial ratio is a polynomial falling factorial of degree \(M-k\) in \(M-j\). Terms j>k up to n can be added as zeros. The identity
\[
 \sum_{j=0}^n(-1)^j\binom nj\binom{M-j}{M-k}
                         =\binom m{m-k}
\]
follows by taking the coefficient of \(u^{M-k}\) in
\(\sum_j (-1)^j\binom nj (1+u)^{M-j}=u^n(1+u)^m\).
Thus \(Q_{m,n}e^z\) agrees with \(P_{m,n}\) through grade M. At grade M+1 the factorial ratio is \(1/(M+1-j)\); its signed binomial sum is the integral \(\int_0^1 t^m(t-1)^n dt=(-1)^n m!n!/(M+1)!\). Hence the relative defect at grade M+1 of the Padé pair is
\[
        (M+1)![z^{M+1}](P_{m,n}/Q_{m,n}-e^z)
                             =\frac{(-1)^{n+1}}{\binom M m}.
\]
In particular the diagonal pair has relative defect \((-1)^{N+1}/C_N\) at grade \(2N+1\), and the right-Radau pair has zero defect at that grade. Since both denominators are normalized at zero, the combination in (5) matches through grade \(2N\) and has relative grade-\((2N+1)\) defect
\[
              (1-\lambda)(-1)^{N+1}/C_N
                              =(-1)^N(\lambda-1)/C_N .
\]
This is exactly \(r_{\rm tall}\) by (2).

The actual stability function of the N+1-stage tableau is a pair of numerator/denominator degrees at most N,N+1: the denominator is \(\det(I-zA)\), of degree N+1 by invertibility, and L-stability kills the leading numerator of degree N+1. The candidate in (5) has the same degree bounds; both equal 1 at zero. Their Taylor coefficients agree through degree \(2N+1\) by the paid order conditions and the single tall defect. Cross multiplication gives a polynomial of degree at most \(2N+1\) with zero coefficients through that degree. Hence their rational functions coincide, proving (5).

## 2. All positive parameters have positive-weight realizations

The Pareto packet constructs (5) for the \(\lambda>1\) branch. The same construction extends to every \(\lambda>0\) by a particularly simple quotient Gram argument (there is no need to assume the roots of the node polynomial are already real).

Use the same orthogonal polynomials \(P_j\) for the weight \(1-t\) on \([0,1]\), here reserving the two-subscript notation of (4) for Padé. For any \(\lambda>0\), put
\[
 \tau=\frac{\lambda-1}{C_N^2(2N+1)\int_0^1 (1-t)P_{N-1}(t)^2dt},
 \qquad \pi(t)=(t-1)(P_N(t)+\tau P_{N-1}(t)).
 \tag{6}
\]
The monic \(\pi\) has degree N+1. On the polynomial quotient \(\mathbb R[t]/(\pi)\), define the integral functional by integrating the degree-≤N remainder. Its moments through degree \(2N-1\) are exactly the ordinary integral, directly from orthogonality as in the Pareto packet, and its degree-\(2N\) moment excess is \((\lambda-1)/[C_N^2(2N+1)]\). These facts use only polynomial division, not a root location assumption. The resulting Gram in the monomial basis is the Hilbert Gram with that single corner correction. Orthogonal projection to the degree≤N−1 subspace gives the monic degree-N vector \(L_N/C_N\), whose squared norm for this Gram is
\[
             \frac1{(2N+1)C_N^2}
              +\frac{\lambda-1}{(2N+1)C_N^2}
                         =\frac{\lambda}{(2N+1)C_N^2}>0 .
\]
Thus the full Gram on the quotient is positive definite.

Multiplication by t is self-adjoint in this Gram: the pairing of two quotient polynomials is the integral functional of their product, so moving the multiplier to the other side changes nothing. A self-adjoint operator in a positive definite real inner product is diagonalizable with real eigenvalues. Its minimal polynomial is exactly \(\pi\), since the cyclic vector 1 gives the independent basis \(1,t,\ldots,t^N\) and \(\pi\) annihilates multiplication. Consequently \(\pi\) has N+1 distinct real roots. They include 1. For its Lagrange basis \(\lambda_i\), the integral functional of \(\lambda_i^2\) equals its quadrature weight \(b_i\), since \(\lambda_i^2=\lambda_i\) in the quotient. The positive Gram proves \(b_i>0\) for every node. This proves positivity and distinct real clocks for both signs of \(\tau\).

Apply the algebraically stable, stiffly accurate block completion of the Pareto packet to this quadrature. For \(\lambda\ne1\) it has exact order \(2N\), since the next bush moment is nonzero. For \(\lambda=1\) all its principal defects vanish (the same heavy-child recursion now has zero terminal residual), so it has at least order \(2N+1\); the nonzero next tall Padé coefficient from Section 1 proves that its order is exactly \(2N+1\). In every case it has N+1 stages, invertible A, algebraic and L-stability, and the scalar stability function (5). When \(\lambda\ne1\) the maximum principal relative defect is
\[
                         \delta=|\lambda-1|/C_N
\]
by exactly the same heavy-child reduction and tall identity as before. In particular the negative-\(\tau\) branch is not on the Pareto frontier: the opposite parameter \(2-\lambda>1\) for \(0<\lambda<1\) has the same principal maximum and a strictly smaller residual norm.

The negative branch has all clocks in \([0,1]\): at \(\lambda=1\) the roots other than 1 are interior Radau roots. Along \(0<\lambda<1\), the quotient Gram guarantees simplicity and prevents any root from colliding with the prescribed endpoint 1. The sign of \(P_N(0)+\tau P_{N-1}(0)\) cannot vanish for \(\tau<0\), because the two summands have the same sign there. Thus no root crosses zero or one. This is consistent with the nonnegative-clock frontier, but does not improve it.

## 3. Three named Padé limits clarify the frontier

The right-Radau stability pair occurs at \(\lambda=1\) (the limiting higher ordinary order \(2N+1\) case). At
\(\lambda_L=(2N+1)/N\) the numerator's degree-N coefficient cancels because its ratio in the right-Radau and diagonal polynomials is \((N+1)/(2N+1)\); this leaves the unique normalized Padé function of type [N−1/N+1] matching through order \(2N\). Uniqueness follows by the same polynomial cross multiplication: numerator/denominator difference degree≤2N and the first 2N+1 coefficients vanish. This parameter is precisely the Lobatto transition \(d_0=(N+1)/(NC_N)\) in the principal frontier.

As \(\lambda\to0^+\), (5) tends to the diagonal [N/N] function for fixed points where its denominator is nonzero, and (3) diverges. As \(\lambda\to+\infty\), the finite-point rational limit is
\[
                  \frac{P_r-P_d}{Q_r-Q_d}.
\]
Both differences have zero constant and can be divided by z. The new denominator's constant is \(1/2-(N+1)/(2N+1)\neq0\). The numerator/denominator degrees are then at most N−1,N, and matching the exponential through grade \(2N\) before division leaves order at least \(2N-1\) afterwards. The same uniqueness argument identifies the limit as [N−1/N], the lower odd-order right-Radau stability function. At zero all functions equal one, and the lower Radau realizing tableau has no stage-resolvent poles in the closed left half-plane, as shown in the Pareto packet. No uniform convergence or accurate fixed-order small-step approximation is asserted as the parameter diverges: every finite positive branch parameter is still exact order \(2N\), with an increasingly large principal defect.

Thus the sharp intrinsic residual score, the special principal tall defect, and the scalar stability response have a direct one-parameter relationship in the stage-minimal algebraically stable L-stable class. This does not extend to arbitrary stage counts or imply that the stability function determines the entire tableau, all nonlinear principal defects, or actual arithmetic error.

## 4. Exact replay

Run `python -B verify_spectral.py` using SymPy 1.14 or compatible and the sibling `rk-lstable-residual-principal-pareto/verify.py` (SHA-256 `5128eb2a223d81670dd9a7f0d98781ab277174e8ece360bff5a9bd30f80d0c9d`). The replay checks N=1 through 12 with six parameters each: two negative-τ branch values, the higher-order point, a positive interior-clock value, the Lobatto transition, and a large exterior-clock value. All 72 rational coefficient-basis constructions verify self-adjoint cyclic multiplication, positive exact Gram, simple real roots and Sturm clock counts, the stage completion and exact stability series through degree 2N+2. All named Padé pair and limit identities are checked. Smaller cases independently enumerate 741 paid trees and 1,035 principal residuals, including zero principal defects at λ=1. An independent proof reader checked Sections 1–3; all passed. The all-order result is the written proof, and this is exact arithmetic replay rather than Lean.
