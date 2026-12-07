# Finite local jets cannot certify the intended implicit RK branch

Status: independently peer-audited written theorem and exact replay passed. This is a manufactured mathematical calibration about stage branches, not a new application-census entry or a claim about ordinary Newton starting guesses.

## 1. Same method, native stages, residual and arbitrary finite jets; different intended branch

An implicit stage residual measures closeness to a solution of the algebraic stage equations. It need not measure closeness to the specific branch defining a numerical method. Even a regular Jacobian and arbitrarily many local derivative values cannot repair this lack of information.

Fix an integer \(K\ge1\), \(L>0\). Define the binomial-tail polynomial
\[
S_K(z)=\sum_{j=K+1}^{2K+1}\binom{2K+1}{j}z^j(1-z)^{2K+1-j}.
\]
It is divisible by \(z^{K+1}\). By the binomial theorem \(1-S_K(z)\) is the sum over \(j=0,\ldots,K\), each term divisible by \((1-z)^{K+1}\). Hence
\[
S_K(0)=0,\quad S_K(1)=1,\quad
S_K^{(j)}(0)=S_K^{(j)}(1)=0\quad(1\le j\le K). \tag{1}
\]
Use the implicit midpoint RK method, \(a=1/2,b=1\), scalar initial value \(x=0\), step \(h=1\). Compare two smooth polynomial vector fields
\[
f_g(y)\coloneqq 2L,\qquad f_b(y)\coloneqq2L S_K(y/L).
\]
At the same recorded native stage \(U=L\), both mathematical slopes equal \(2L\), and all their derivatives through degree \(K\) agree. The stage residual \(F(U)=U-\frac12 f(U)\) is exactly zero, and its derivatives through degree \(K\) agree as well: \(F'(L)=1\), all higher paid local derivatives zero. Both weighted and stage-reconstructed outputs equal \(2L\). Any residual/Newton or finite final-stage jet diagnostic sees identical data, including the method, input, native stage, output, and every local derivative through degree \(K\).

Yet the intended implicit-midpoint branch (the stage solution connected analytically to \(h=0\)) is different. For \(f_g\) it is \(U(h)=hL\); at \(h=1\) the recorded stage and output are exactly correct. For \(f_b\) it is \(U(h)=0\) for all \(h\), regular since \(f_b'(0)=0\), so the intended stored-map output is exactly zero. The exact ODE also has the unique equilibrium solution zero (polynomial field locally Lipschitz). The final recorded \(U=L\) is a second regular algebraic root, with erroneous output \(2L\). This discrepancy is arbitrarily large as \(L\) grows, despite exactly zero residual and identical finite local jets. The comparison concerns diagnostics restricted to the final local information, not those with the full vector-field expression, solver history or certified branch continuation.

For \(L\) a power of two these examples can be realized exactly in binary arithmetic without exponent clipping. Evaluate \(S_K\) in its displayed binomial form at \(U/L=0\) or 1; all terms vanish except the single coefficient-1 term at 1, so rounding even the other coefficients causes no endpoint error. A solver taking the supplied \(U=L\) as its initial stage guess would accept the same exact zero residual on both fields without iteration. We do not claim that a standard initialization or Newton branch-selection strategy selects this wrong stage. This is not an arithmetic-error lower bound within a correctly specified branch: it is precisely a **branch-selection error**, even with perfect execution of a non-intended algebraic stage root.

## 2. What a branch certificate must establish

For \(f_b\) the intended zero root can be uniformly certified through the full continuation \(h\in[0,1]\). Its stage fixed-point map is \(Y\mapsto h f_b(Y)/2\). On a sufficiently small ball around zero the derivative norm is bounded by \(1/4\), uniformly in h, because \(f_b'(0)=0\); the center is an exact fixed point. At the remote \(Y=L,h=1\) an analogous small local contraction ball exists because \(f_b'(L)=0\) and \(L\) is a fixed point. Local root certification of the final stage alone therefore remains insufficient.

More generally let a \(C^1\) implicit stage equation \(F(\lambda,U)=0\) use a parameter \(\lambda\in[0,1]\) scaling the step from zero to its requested size, with stage clocks varied accordingly. If an intended continuous branch is regular (its stage Jacobian invertible at every branch point), then a finite chain of uniform contraction certificates anchored at the known \(\lambda=0\) root exists. Indeed at each branch point use its inverse Jacobian as a fixed preconditioner. By continuity, choose a small stage ball where the derivative defect of the preconditioned fixed-point map is below \(1/2\); by further shrinking the parameter interval the residual at that center is below half the stage radius. Each parameter in this interval has a unique root in the ball, on the continuous branch. Compactness of the branch graph over \([0,1]\) gives a finite covering; choose a sufficiently fine finite ordered partition, with boundary root enclosures small enough to lie in both adjacent validating balls. Conversely an actual finite validated chain with anchored first root, uniform stage existence/uniqueness in each parameter box, and verified shared boundary root inclusion certifies the intended continued root. Mere overlap of large stage boxes without shared root inclusion is not enough. If a branch meets a singular Jacobian, this regular-chain existence argument no longer applies, even when a special analytic branch happens to continue.

The global strong-monotonicity Gram guard used in the prior posterior-certificate experiment is a simpler way to remove the ambiguity: at most one root at the final parameter means any local existence certificate identifies it. Without some such global uniqueness or branch-specific continuation, residual norm, tangent conditioning and even exact finite local output correction do not certify the intended map. This distinction is essential when interpreting implicit RK execution errors.

## 3. Exact replay

The companion verify.py constructs the exact integer binomial polynomials for K=1,...,20; verifies 460 endpoint jet identities and the matching residual jets of all 100 scaled problems (L=2^m, m=−40,−9,0,9,40); checks the regular zero branch at test parameters; obtains 200 exact rational contraction radii (minimum relative radius 1/32, uniform h for the zero branch); and tests both exact native endpoints in each of q=2,11,24,53,113 (1,000 MPFR exact checks). The mathematical argument covers arbitrary K and scale; finite replay is a consistency check, not its proof. Python 3.12.16, gmpy2 2.3.2/MPFR4.2.2. No actual ODE benchmark population or new census claim, no Lean.
