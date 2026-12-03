# A real coupled marked crossing, but a failing second cofactor factor

This uses the exact [movable three-bad rank-two head](../erk12-f11-movable-three-bad-two-mode-head),
with fixed \(\Theta=83/40\), \(y=89/100\) before common
dilation, and exact real quadratic \(x\). It concerns the
attachment of eight strict raw rows at distinct clocks
avoiding all five old evaluation sites, with nonzero
individual raw ordinary weights. The three bad sites
\(s=1,\sigma,x\) (before dilation) act through the two
actual modes \(q_x,q_y\), with pairwise independent
physical response vectors \(\mu_s=(I_s h_x,I_s h_y)\).
**One regular real head scale satisfies the coupled marked
scale condition, but the original divisibility at its
second cofactor factor is impossible with all raw weights
live.** This is neither a completed tableau nor a global
stage-count assertion.

## 1. Coupled true marked equations

All clocks here are physical after dilation; write \(y\)
for the one nonzero truthful primitive site,
\(K_2=X(X-y)\), \(L=\prod_s(X-s)\) over the three
bad sites, and \(K_5=K_2L\).
Let \(N\) be the degree-eight raw nodal polynomial, \(\lambda\)
the raw ordinary output, and \(U^\alpha\), \(\alpha=1,2\),
its two actual attachment columns multiplying \(q_x,q_y\).
The original safe size-seven rank is two in \(K_5P_1\),
and the true two contrast amplitudes on original size-six
inputs have rank two. The original output rule thus has
old support on the five literal evaluation sites, and exact
ordinary scalar quadrature through degree eleven. For each
\(\alpha\), the six genuine pure moments are
\[
       \lambda C^m U^\alpha
            =\sum_s b_s s^m\mu_s^\alpha,\qquad 0\le m\le5 .
\]
They are not three independent primitive-response
constraints. The actual paired tests for a primitive
deviation of cost \(k=1,2\) are
\[
       v E(K_5P_{6-k})=0,\qquad
       v(C^mU^\alpha+\sum_s s^m\mu_s^\alpha E\ell_s)=0,
                                    \quad0\le m\le5-k .
\]
A size-six child, the root and its \(m\) leaves, and the
outer cost \(k\) give a genuine total size at most twelve.
Here \(C\) multiplies by the physical primal clock.

The safe equations give
\(v_i=p(c_i)/(K_5(c_i)N'(c_i))\), \(p\in P_k\).
The pure column equations, including their site coefficients,
give a degree-at-most-four polynomial
\[
  P_\alpha(c_i)=L(c_i)\lambda_iN'(c_i)U_i^\alpha,\qquad
  P_\alpha(s)=-b_s\mu_s^\alpha L'(s)N(s).
\]
For example subtract the particular rational cardinal
sum for the three evaluation functionals from
\(\lambda_i N'(c_i)U_i^\alpha\); the remainder is affine,
then multiply by \(L\). Set \(G(c_i)=\lambda_iK_5(c_i)N'(c_i)\ne0\)
and interpolate \(Q_\alpha=pP_\alpha/G\) on the raw nodes.
Testing the paired moments against \(LX^j\)
(\(0\le j\le2-k\)) gives \(\deg Q_\alpha\le4+k\)
and \(\int K_5 Q_\alpha P_{2-k}=0\).
Testing against the degree-two cardinal of the three bad
sites separately gives
\[
      Q_\alpha(s)=-\mu_s^\alpha p(s)/K_2(s),\qquad
      \int \ell_s Q_\alpha
         =b_s Q_\alpha(s)-p(s)P_\alpha(s)/(K'_5(s)N(s))=0 .
\]
The test cardinal cancels \(L/(X-s)\) in the original
actuator column. This is why the individual old-site
orthogonalities follow even though there are only two
physical mode columns. Thus \(Q_\alpha\perp K_2P_{5-k}\).

At cost one the kernel in \(P_5\) is one-dimensional:
the dual functionals have rank five, since for \(f\in
P_4\) the test \((X-y)f\in P_5\) gives the strictly
positive integral of \(X(X-y)^2 f^2\) if \(f\ne0\).
If \(p\ne0\), at least two bad sites have \(p(s)\ne0\)
and independent \(\mu_s\), so \(Q_1,Q_2\) are independent.
This is impossible. Applying this to \(v=\lambda B-\lambda T\),
\(T=1-X\), forces the canonical first row and the live
physical terminal to have clock 1.

At cost two, \(v=\lambda TB-\lambda T^2/2\) has
\(p=(X-1)g\) with nonzero affine \(g\), by the
physical terminal and penultimate donor. The two
\(Q_\alpha=(X-1)R_\alpha\) are independent by the same
two-site argument (one root already lies at the distinct
raw terminal). The \(R_\alpha\) span the dimension-two
space of \(R\in P_5\) orthogonal to \(P_3\) for
\(w_y=X(1-X)(X-y)\). Dimension follows by testing
\((X-y)f\) against each dual \(f\in P_3\) with the
positive base weight. Equivalently \((X-y)R\) lies in
the span of the monic shifted Jacobi \(J_4,J_5,J_6\)
for \(X(1-X)\) and vanishes at \(y\).

## 2. The exact guarded scale crossing

On the regular branch \(J_4(y)\ne0\), take the
explicit basis
\[
 R_j(X)=\frac{J_4(y)J_j(X)-J_j(y)J_4(X)}{X-y},
                                                \quad j=5,6 .
\]
At the three physical bad sites the two mode evaluations
must be \(R_\alpha(s)=-\mu_s^\alpha g(s)/K_2(s)\).
If \(\beta\) is the left dual of this \(3\times2\)
evaluation matrix, the two equations are
\(\sum_s\beta_s\mu_s^\alpha g(s)/K_2(s)=0\).
When the scale determinant vanishes these equations have
rank one in the two coefficients of \(g\); the supplied
nonzero row guard proves it at this crossing.
For efficient exact calculation let \(\widetilde\beta_s\)
be the cofactor from evaluating the **numerators** of the
displayed basis. With subscript 0 for the unscaled old data
and scale \(\rho\), the two columns to test are
\(\sum_s\widetilde\beta_s\mu_{s,0}/s_0\) and
\(\sum_s\widetilde\beta_s\mu_{s,0}\), up to nonzero scalar
factors. Their determinant is an exact polynomial in \(\rho\).
For a nonzero row of the first column, the recovered
second root is \(\rho\) times the ratio of the second
column to the first.

The outward replay checks opposite signs at the exact
rational endpoints 0.21102687793001010534259397568449
and 0.21102687793001010534259397568451,
and nonzero derivative throughout the bracket.
All three cofactors, active row, and \(J_4(y)\) are
nonzero there. Rational bisection gives an outward
interval of width less than \(10^{-155}\).
The second cofactor root \(z\) is in
\((0.09059,0.09061)\), distinct from all five old sites
and 1. The literal truthful physical \(y\) is **not**
a zero of \(J_5\) on this scale.

## 3. Divisibility independently forbids this crossing

On thirteen distinct old-plus-raw potential scalar sites
the exact degree-eleven scalar weights equal their degree-twelve
cardinal weights plus a single common barycentric mass
parameter \(\xi\). This follows by interpolation:
the nullspace of all tests through degree eleven is the
line of leading coefficients. Thus on the eight raw
nodes \(G(c_i)=\int K_5(X)N(X)/(X-c_i)\,dX+\xi\).
For each \(Q_\alpha\), polynomial interpolation implies
\[
  \Phi_\alpha(Y)=
       \int K_5(X)\frac{Q_\alpha(Y)N(X)-Q_\alpha(X)N(Y)}
                             {X-Y}\,dX+\xi Q_\alpha(Y)
                  =p(Y)P_\alpha(Y).
\]
Both sides have degree at most seven and match at all
eight raw nodes. The genuine cofactor root \(z\ne1\) must
therefore be a root of both \(\Phi_\alpha\).

Suppose first \(z\) is not raw, so \(N(z)\ne0\).
A nonzero linear combination \(Q_*=(X-1)R_*\) of the
two independent columns has \(Q_*(z)=0\).
Evaluating its exact divisibility identity at \(z\)
now gives
\(\int K_5 (X-1)R_*/(X-z)=0\).
Writing \(R_*=(X-z)S_*\), \(\deg S_*\le4\), this is
\(\int w_y L S_*=0\) up to sign.
Subtract \(L(z)\) from \(L(X)\): its quotient by \(X-z\)
has degree two, so it gives zero by \(R_*\perp w_yP_3\).
Since \(L(z)\ne0\), we get \(\int w_y S_*=0\).
The other four moments of \(S_*\) follow recursively
from \(\int w_y (X-z)S_*P_3=0\).
Therefore \((X-y)S_*\) is proportional to the monic
\(J_5\) for the positive base weight, and \(J_5(y)=0\).
This contradicts the exact guard at the selected crossing.

If \(z\) were a **live raw** node, \(p(z)=0\) would force
both \(Q_\alpha(z)=0\) directly from their interpolation,
since \(G(z)\ne0\). Thus the entire two-dimensional space
of \(R\)'s vanishes at \(z\). Since \(z\ne y\) at this
crossing, the evaluation vectors of \(J_4,J_5,J_6\) at
\(y\) and \(z\) would be proportional. But the exact
monic recurrence
\[
 J_6=(X-\tfrac12)J_5-\beta_5J_4,\qquad \beta_5>0
\]
would then give \((z-y)J_5(y)=0\), also impossible.
The evaluation at \(z\) cannot be identically zero on
the three consecutive Jacobi polynomials; their positive
three-term recurrence, or the explicit polynomials,
gives that standard noncommon-root fact.
This distinction is not a numerical ill-conditioned solve.
A direct attempt to use only this crossing can collapse
a raw ordinary mass; such a candidate is outside the
stated all-live chart. The general second-factor argument
here is conditional on the regular \(g\) having a finite
root distinct from the old sites and 1; it does not claim
all scales and all movable heads are closed.

## Replay

Use Python 3, SymPy and python-flint with RK_RESEARCH_DIR
for an out-of-tree replay. The head is pinned. Exact
rational arithmetic verifies the Jacobi moments and
recurrence; outward arithmetic verifies the real scale
crossing, every evaluation guard used there, its second
cofactor root, and the nonvanishing \(J_5(y)\).

    sha256sum -c MANIFEST.sha256
    python3 -B scale.py | cmp - scale.log
