# Exact linear error envelopes over a norm ball

Let R be the real stability polynomial of an explicit RK method. For any real center a and positive radius ρ, define the two scalar disk envelopes

\[
E_{\rm abs}(a,\rho)\coloneqq
  \max_{|z-a|\le \rho}|R(z)-e^z|,\qquad
E_{\rm rel}(a,\rho)\coloneqq
  \max_{|z-a|\le \rho}|R(z)e^{-z}-1|.
\tag{1}
\]

Both have exact operator-norm meanings, not just scalar-spectrum interpretations.

**Theorem.** Over every finite-dimensional real linear equation y'=Ly, with dimensionless Z=hL and \(\|Z-aI\|_2\le\rho\) (Euclidean induced matrix norm), the exact supremum of
\[
\frac{\|(R(Z)-e^Z)\mathbf y\|_2}{\|\mathbf y\|_2}
\quad\hbox{or}\quad
\frac{\|(R(Z)-e^Z)\mathbf y\|_2}{\|e^Z\mathbf y\|_2}
\tag{2}
\]
over all nonzero states and such matrices is, respectively, \(E_{\rm abs}(a,\rho)\) and \(E_{\rm rel}(a,\rho)\). The maximum is attained in real dimension at most two. Thus the relative envelope compares directly against the true flow even for nonnormal generators. It is an exact worst case, not an expected application error or a universal empirical ranking.

**Proof.** First establish the disk functional calculus explicitly. If T is a contraction, choose \(D=(I-T^*T)^{1/2}\), \(D_*=(I-TT^*)^{1/2}\). The identity \(TD=D_*T\) follows from a singular-value decomposition. For any polynomial degree m≥1, define an operator on m+1 copies of the space by
\[
U(\mathbf x_0,\ldots,\mathbf x_m)=
(T\mathbf x_0+D_*\mathbf x_m,\;
 D\mathbf x_0-T^*\mathbf x_m,\;
 \mathbf x_1,\ldots,\mathbf x_{m-1}).
\tag{3}
\]
The first two components preserve the norm of the first and last inputs, by the displayed identity and the definitions of the two defect operators; the remaining components merely shift. Hence U is unitary (orthogonal over the reals). Starting in the first copy, the last copy cannot feed back into the first until after m steps. Consequently the compression of U^k to the first copy equals T^k for k≤m. For a polynomial P of degree at most m, compression and the spectral theorem for U give
\[
\|P(T)\|_2\le\|P(U)\|_2
\le\max_{|w|=1}|P(w)|.
\tag{4}
\]
This is the von Neumann inequality. It extends to entire functions by uniform polynomial approximation on the unit disk and convergence of their matrix power series in operator norm.

Put \(T=(Z-aI)/\rho\). Then \(\|T\|_2\le1\). Applying (4) to the entire function \(w\mapsto F(a+\rho w)\) yields \(\|F(Z)\|_2\le\max_{|z-a|\le\rho}|F(z)|\). The supremum of the first quotient in (2) for fixed Z is the induced norm of \(F(Z)=R(Z)-e^Z\). For the second quotient, the invertible \(e^Z\) permits the substitution \(\mathbf v=e^Z\mathbf y\); then the numerator becomes \(\|(R(Z)e^{-Z}-I)\mathbf v\|\). Take \(F(z)=R(z)e^{-z}-1\).

For sharpness take any maximizing complex number z=x+iy in the disk and the real matrix
\[
Z=\begin{pmatrix}x&-y\\y&x\end{pmatrix}.
\tag{5}
\]
Its action is multiplication by z in the complex plane; \(\|Z-aI\|_2=|z-a|\) and \(\|F(Z)\|_2=|F(z)|\). Every nonzero state attains the quotient. A real scalar suffices if the maximum is real. This establishes both exact suprema. □

The same proof applies to N repeated equal steps by replacing R by R^N and exp(z) by exp(Nz); the relative function is \(R(z)^N e^{-Nz}-1\). More generally a fixed scalar sequence of step ratios has a product of stability polynomials and exponential of their sum. This applies to a constant linear generator, not to noncommuting time-varying matrices or general nonlinear dynamics.

For centered disks these envelopes are continuous strictly increasing functions of positive radius (nonconstant entire function and maximum modulus principle). If l is the linear order and \(\alpha=[z^{l+1}](R(z)-e^z)\ne0\), both \(E_{\rm abs}(0,\rho)/\rho^{l+1}\) and \(E_{\rm rel}(0,\rho)/\rho^{l+1}\) tend to \(|\alpha|\) as ρ→0: multiplication by exp(-z) does not change the first nonzero coefficient. Thus the full envelope extends the leading chain defect without selecting a workload distribution. The radius remains a dimensionless reference scale (or problem-dependent norm h||L||), not a parameter-free single score. A prescribed error tolerance defines a corresponding largest guaranteed norm-ball radius, analogous to a stability reach; the tolerance is another explicit choice. Identical stability polynomials give identical linear envelopes and cannot distinguish nonlinear accuracy.

For the tangent disk centered at -r, radius r, the matrix class is \(\|Z+rI\|_2\le r\), equivalently \(Z^*Z+r(Z+Z^*)\preceq0\). This is stronger than spectral containment or dissipativity alone. The same disk calculus provides an exact interpretation of a tangent-disk stability radius: the condition \(\max_{|z+r|\le r}|R(z)|\le1\) is equivalent to \(\|R(Z)\|_2\le1\) for every real matrix in this shifted operator-norm ball. The relative envelope on the same disk compares the discrete and exact flow; the absolute envelope instead measures error relative to the initial magnitude. On nearly vanished exact states, the two notions can differ sharply. Do not claim a bound for every nonnormal matrix merely with its eigenvalues in a stable scalar region.

## Certificate computation
The archived raw stability coefficients are exact rationals or certified algebraic intervals. Replace coefficients through the independently proven linear order by exact 1/k!; the sole previous ambiguous Hairer10-nearby grade 11 is checked by exact algebraic-field calculation (linear order 11). For z=a+ρw, expand F(a+ρw) through finite degree M≥deg(R)+56. The remaining exponential tail is bounded uniformly on |w|≤1 by the exact geometric majorant \(\sum_{j>m}\rho^j/j!\le\rho^{m+1}/((m+1)!(1-\rho/(m+2)))\), multiplying by shifted polynomial coefficient magnitudes for the relative product. On the unit circle, squared modulus of a real-coefficient finite polynomial \(\sum_j c_jw^j\) equals \(\sum_j c_j^2+2\sum_{j<k}c_jc_kT_{k-j}(\operatorname{Re} w)\), a real polynomial. Convert to Bernstein basis on [-1,1], use convex-hull upper bounds and dyadic de Casteljau subdivision, exact rational comparisons of outward Arb interval endpoints, and evaluated point lower bounds. Recover square-root envelope intervals, add/subtract analytic tail bound, and check a scalar complex maximizing witness using the original entire function, independently of truncation. All computed interval widths requested ≤10^-8 relative. The exact theorem is independent of numerical certificate tolerance. Replay code in /agent_notes/rk_accuracy_factors/linear-relative-envelope-replay.py; design in corresponding -design.md. No filesystem writes while agent sandbox read-only; parent owns eventual repo publication.
