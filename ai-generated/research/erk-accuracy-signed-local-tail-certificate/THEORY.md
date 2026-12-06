# Certified signed local error without enumerating rooted trees

The goal is to bound the actual one-step error for a specified analytic vector field, retaining cancellation between the elementary differentials. We first derive certified tails of the stage and exact-flow power series. Combining the signed series before taking norms will then give an enclosure of the local error for a whole step-size interval.

## 1. Coefficient norm and composition

Translate the initial state to zero, writing \(f\) for the resulting vector field. In a finite-dimensional real normed space define, for \(r>0\),
\[
 \|\mathbf{x}\|_r\coloneqq
 \sum_{n\geq0}\|[z^n]\mathbf{x}(z)\|r^n.                 \tag{1}
\]
Assume the vector field is polynomial or is given by its convergent Taylor expansion in the required ball. Using the induced multilinear derivative norms, define
\[
 g(u)\coloneqq \sum_{k\geq0}\frac{\|D^kf(0)\|}{k!}u^k .  \tag{2}
\]
Here \(D^0f(0)=f(0)\).

**Composition inequality.** For power series \(\mathbf{p},\mathbf{d}\) with zero constant terms, whenever the right-hand side is finite,
\[
 \|f(\mathbf{p}+\mathbf{d})-f(\mathbf{p})\|_r
 \le g(\|\mathbf{p}\|_r+\|\mathbf{d}\|_r)-g(\|\mathbf{p}\|_r).
                                                               \tag{3}
\]
Expand each multilinear term of the Taylor series and take the norm of each coefficient. All coefficients of the scalar difference as a series in its two nonnegative arguments are nonnegative. If \(\mathbf{d}\) starts in degree \(m\), the vector difference starts in degree \(m\). The same estimate applies to finite coefficient sums computed from truncated inputs.

## 2. Stage tails for an explicit method

The step variable \(z\) has units of time. For a fixed integer \(N\ge1\), let
\[
 \mathbf{x}_i(z)\coloneqq z\sum_{j<i}a_{ij} f(\mathbf{x}_j(z)),
 \qquad \mathbf{p}_i\coloneqq[\mathbf{x}_i]_{\le N}.        \tag{4}
\]
The retained coefficients are obtained by ordinary truncated vector power-series arithmetic. Define
\[
 \begin{aligned}
 S_i&\coloneqq\|\mathbf{p}_i\|_r,\\
 T_i&\coloneqq\|[f(\mathbf{p}_i)]_{\ge N}\|_r .
 \end{aligned}                                             \tag{5}
\]
For polynomial \(f\), the second expression is the tail of a finite vector polynomial. One may bound it more coarsely by the tail of \(g(\sum_{k=1}^N\|[z^k]\mathbf{p}_i\|z^k)\).

Define nonnegative values recursively in explicit stage order:
\[
 \begin{aligned}
 \delta_i&\coloneqq r\sum_{j<i}|a_{ij}|\epsilon_j,\\
 \epsilon_i&\coloneqq T_i+g(S_i+\delta_i)-g(S_i).
 \end{aligned}                                             \tag{6}
\]
Assume each scalar majorant in (6) is finite. We claim that
\[
 \|\mathbf{x}_i-\mathbf{p}_i\|_r\le\delta_i,\qquad
 \|[f(\mathbf{x}_i)]_{\ge N}\|_r\le\epsilon_i .
\]
The first inequality follows from the slope-tail estimates at earlier stages and multiplication by \(z\), which shifts the tail to degree \(N+1\). The second follows from (3); the difference of slopes starts in degree \(N+1\). This proves both inequalities by induction.

Let \(\mathbf{x}(z)=z\sum_i b_i f(\mathbf{x}_i(z))\) denote the Runge–Kutta increment, and define
\[
 \widehat{\mathbf{x}}(z)\coloneqq
 z\sum_i b_i f(\mathbf{p}_i(z)).                            \tag{7}
\]
This enrichment (a finite polynomial for polynomial \(f\)) agrees with \(\mathbf{x}\) through degree \(N+1\). Its remainder satisfies
\[
 \|\mathbf{x}-\widehat{\mathbf{x}}\|_r
 \le r\sum_i |b_i|\bigl(g(S_i+\delta_i)-g(S_i)\bigr).        \tag{8}
\]
In particular the signed weighted sum in (7) can be taken before computing any norm.

## 3. Exact-flow tail

Let \(\mathbf{y}\) be the formal solution of \(\mathbf{y}'=f(\mathbf{y})\), \(\mathbf{y}(0)=0\). Define
\[
 \begin{aligned}
 \mathbf{p}&\coloneqq[\mathbf{y}]_{\le N},&
 S&\coloneqq\|\mathbf{p}\|_r,\\
 \widehat{\mathbf{y}}(z)&\coloneqq\int_0^z f(\mathbf{p}(u))\,du,&
 V&\coloneqq\|[\widehat{\mathbf{y}}]_{>N}\|_r .
 \end{aligned}                                             \tag{9}
\]
The coefficients of \(\mathbf{p}\) are rational for a rational polynomial vector field and rational initial state. The enrichment \(\widehat{\mathbf{y}}\), polynomial when \(f\) is polynomial, agrees with \(\mathbf{y}\) through degree \(N+1\).

First suppose a total mass bound \(B\ge\|\mathbf{y}\|_r\) is available. Write \(E=\|\mathbf{y}-\mathbf{p}\|_r\), so that \(S+E=\|\mathbf{y}\|_r\). The difference \(f(\mathbf{y})-f(\mathbf{p})\) begins in degree \(N+1\). Integration therefore multiplies its coefficient norm by at most \(r/(N+2)\). By (3),
\[
 \begin{aligned}
 E&\le V+\frac r{N+2}\bigl(g(S+E)-g(S)\bigr),\\
 \|\mathbf{y}-\widehat{\mathbf{y}}\|_r
 &\le\frac r{N+2}\bigl(g(S+E)-g(S)\bigr).
 \end{aligned}                                             \tag{10}
\]
If \(\gamma=r g'(B)/(N+2)<1\), the first inequality gives \(E\le V/(1-\gamma)\).

For example, suppose \(F=\|f(0)\|>0\) and \(L>0\) satisfy \(\|D^kf(0)\|L^k\le F\) for every \(k\ge1\). Scaling displacement by \(L\) and time by \(L/F\) gives a derivative majorant bounded coefficientwise by \(\exp(u)\). The scalar majorant IVP \(a'=\exp(a)\), \(a(0)=0\), has solution \(-\log(1-\rho)\), where \(\rho=rF/L\). Induction on the formal recurrence establishes absolute convergence and the bounds
\[
 \|\mathbf{y}\|_r\le -L\log(1-\rho),\qquad
 E\le\frac{L\rho^{N+1}}{(N+1)(1-\rho)}
 \quad(0<\rho<1). 
\]
These can initialize (10). The next argument removes the need for any such normalization.

### An a posteriori convergence certificate

Suppose a nonnegative \(U\) satisfies
\[
 \boxed{\displaystyle
 V+\frac r{N+2}\bigl(g(S+U)-g(S)\bigr)\le U,}              \tag{11}
\]
and the Taylor majorant converges at \(S+U\). Then the formal flow converges absolutely at radius \(r\) and \(E\le U\).

Indeed, let \(E_M\) be the coefficient mass in grades \(N+1,\ldots,M\). The coefficient of degree \(n\) in the formal solution depends only on coefficients of lower degree. Thus (3), applied to the coefficients through \(M-1\), gives
\[
 E_M\le V+\frac r{N+2}\bigl(g(S+E_{M-1})-g(S)\bigr).
\]
Induction from \(E_N=0\), using (11), gives \(E_M\le U\) for every \(M\). The coefficient mass is consequently finite at \(r\). The integral equation follows by absolute convergence, and its local uniqueness identifies the power series with the exact flow. This validates the endpoint as well by continuity. Notice that a failure to certify (11) does not imply nonexistence of the underlying IVP or its Taylor series.

For a cubic polynomial field (11) is a scalar cubic inequality. Its coefficients can be bounded outwards, and an admissible \(U\) checked in rational arithmetic. There is no need for a chosen normalization length or a prescribed radius cutoff.

## 4. The local-error enclosure

Define the signed enrichment
\[
 \begin{aligned}
 \widehat{\mathbf{e}}(z)
 &\coloneqq\widehat{\mathbf{x}}(z)-\widehat{\mathbf{y}}(z),\\
 J&\coloneqq r\sum_i|b_i|\bigl(g(S_i+\delta_i)-g(S_i)\bigr)
       +\frac r{N+2}\bigl(g(S+U)-g(S)\bigr).
 \end{aligned}                                             \tag{12}
\]
Here \(U\) is any certified exact-flow tail bound. Equations (8) and (10) give
\(\|(\mathbf{x}-\mathbf{y})-\widehat{\mathbf{e}}\|_r\le J\).
The remainder starts in degree \(N+2\). For each real \(|z|\le r\), therefore,
\[
 \begin{split}
 \max\bigl(0,\|\widehat{\mathbf{e}}(z)\|
               -( |z|/r)^{N+2}J\bigr)
 &\le\|\mathbf{x}(z)-\mathbf{y}(z)\|\\
 &\le\|\widehat{\mathbf{e}}(z)\|+( |z|/r)^{N+2}J .
 \end{split}                                               \tag{13}
\]
This is the desired certificate for the whole interval of step sizes. Its exponent is \(N+2\), not \(N+1\), because the enrichment already agrees through degree \(N+1\). For exact order \(p\), the polynomial has zero coefficients through \(p\) whenever \(N\ge p\).

For a **single** specified \(z\), one can instead evaluate \(\mathbf{x}(z)\) directly and use the exact-flow bound of (10) as the only remainder. This often dominates the full signed-series option at one step size. The full polynomial is useful when examining successive grades, or reusing a single certificate at a family of step sizes.

The exact-flow increment itself has an analogous norm enclosure. Whenever its lower endpoint is positive, division of the local-error interval by the increment interval gives a translation-invariant relative error enclosure.

## 5. Generalization to implicit methods

Strict lower triangularity was needed only to compute (6) recursively. For an arbitrary fixed \(A\), the formal stage recurrences remain causal in **degree** because of the factor \(z\). Suppose nonnegative numbers \(\epsilon_i\) satisfy
\[
 \epsilon_i\ge T_i+
 g\!\left(S_i+r\sum_j|a_{ij}|\epsilon_j\right)-g(S_i).
                                                               \tag{14}
\]
As before, require convergence of the scalar Taylor majorants at their arguments. The finite sums of the slope tails through degree \(M\) use stage-state coefficients determined by slope coefficients through \(M-1\). Induction on \(M\) proves absolute convergence within radius \(r\) and bounds all omitted masses. Equations (8) and (13) continue to hold. For DIRK these supersolution inequalities can be solved successively in stage order.

This certifies the analytic branch of the implicit stage equations which begins at \(z=0\) (where the implicit Jacobian in the stage variables is the identity). It does not assert global uniqueness of nonlinear stage solutions or convergence of an arbitrary stage iteration.

## 6. Implementation and scope

For a polynomial vector field of fixed degree and supplied monomial inventory, ordinary series convolution has arithmetic operation count polynomial in the retained degree and stage count; no rooted-tree enumeration is needed. The implementation retains actual signed vector coefficients, uses induced \(\ell^1\) norms in (1)–(12), and bounds the physical Euclidean RMS tail by dividing the \(\ell^1\) bound by \(\sqrt d\), where \(d\) is the physical state dimension. The finite polynomial center norm is taken directly in Euclidean RMS. For a genuinely time-dependent field the added clock enters the coefficient-mass bound but is omitted from the physical RMS error. Certified intervals for algebraic tableaus are handled by outward arithmetic. All scalar polynomial differences in \(g\) are evaluated by a positive factorized expansion, so there is no catastrophic subtraction of nearly equal majorants.

The distinction from the intrinsic worst-case envelope is essential: the present construction uses the actual vector field and initial state, and can retain cancellations between elementary differentials. It certifies mathematical local truncation, not the floating execution or accumulated global error.

Independent theory audit: the signed stage tail, composition estimate, exact-flow absorption, enriched remainder, smaller-step exponent, a posteriori finite-coefficient induction and implicit analytic-germ extension all passed separate review.
