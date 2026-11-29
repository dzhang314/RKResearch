# Linear carrier profile: a guarded two-polynomial width model

**Scope.** In the maximal all-live nonhalf \(N=10\) chart, take seven
distinct active clean scalar labels and the true linear profile \(t=2\).
This packet gives a new exact scalar model and two necessary
width polynomials. It does not exclude the linear profile or assert
tableau existence at roots of the projections. The overall real
ERK11 interval remains 17–18.

## 1. The carrier quotient includes a leading coefficient

Use the [physical carrier trace](../erk11-nonhalf-five-clean-carrier-quotient/README.md).
The earliest clean primitive at \(t=2\) gives \(r=3/2-y\);
hence \(\theta=r-1/2\). Rescale the grade-two selector \(U\)
by the live scale of its linear model, using monic
\(Q(X)=X-\alpha,\ \alpha=2r/3\).
The chronological clean clocks are \(0,r,s,u,v,\theta,1\).
Each \(Q(x_i)\ne0\), and the ten physical carrier clocks are
distinct.

The barycentric carrier row is \(b_iQ(c_i)=\kappa/H_{10}'(c_i)\).
For each scalar polynomial \(F\) of degree at most ten, dividing by
monic \(Q\) and taking the degree-nine barycentric read gives
\[
 \sum_{i\ {\rm carrier}} b_i F(c_i)
    = \eta[X^{10}]F + \omega F(\alpha),\qquad
 \eta=\kappa,\quad \omega=-\kappa/H_{10}(\alpha).
\]
Both effective weights are live. In bilinear reads of degree-at-most-five
carrier traces this means evaluation at \(\alpha\) and an independent
leading-coefficient coordinate \([X^5]\), not two ordinary sites.
The common kernel of these functionals on the degree-five traces is
exactly \(Q K[X]_{\le3}\), corresponding to \(W=\delta K[X]_{\le3}\).
Thus the same real nine-dimensional quotient and negative-count
argument apply, but the finite scalar quadrature now has eight
nodes and is ordinarily exact only through degree nine.
The degree-ten correction is carried by \(\eta\).

## 2. Live hull reconstruction

The eight finite nodes are the seven clean clocks and \(\alpha\).
Use \(B=X(X-1)(X-\theta)(X-r)(X-s)\), and
\(m_j=\int_0^1 Q(X)B(X)X^j\,dX\) for \(j=0,\ldots,3\).
These moment reads are paid by \(U B(C) C^j\) of grades seven
through ten. Their actual support is only \(u,v\), because
\(U\) kills carriers and \(B\) kills the other five clean rows.
For the two live charges \(\lambda=d_u B(u)\), \(\mu=d_v B(v)\),
where \(d_i=b_iQ(x_i)\), one has
\[
 m_j=\lambda u^j+\mu v^j,\qquad
 D=m_0m_2-m_1^2=\lambda\mu(u-v)^2\ne0 .
\]
This resolves the apparent singular reconstruction **exactly**
on the actual distinct chart; no division by a generic minor is
assumed. The same proof works in the quadratic profile too.

Thus \(\sigma=u+v=(m_0m_3-m_1m_2)/D\) and
\(\tau=uv=(m_1m_3-m_2^2)/D\).
The monic finite hull is \(F_8=QB(X)(X^2-\sigma X+\tau)\),
whose first two integral moments vanish.
Let \(K(X)=\int_0^1 (F_8(z)-F_8(X))/(z-X)\,dz\).
The eight finite weights satisfy \(w_xF_8'(x)=K(x)\) by Lagrange
exactness. All are live, so \(K\) is invertible modulo the
monic \(F_8\). The missing scalar degree-ten moment gives
\(\eta=\int_0^1 X^2F_8(X)\,dX\): divide \(X^{10}\) by \(F_8\),
and use the first two zero integrals of \(F_8\).
This is a separate guarded division, since the physical
carrier barycentric scale \(\eta=\kappa\) is nonzero.

## 3. Paid square and chronological mixed gate with the infinity term

The same actual residuals apply:
\[
 f=A(C^2U)-I_2(C),\qquad g=A^*(C^2U)-J_2(C),\qquad
 I_j(x)=\int_0^x z^jQ(z)\,dz,\quad J_j=I_j(1)-I_j.
\]
The forward vector belongs to \(F_5\), so its square is paid at
grades five plus five. The backward vector annihilates \(E_5\)
via the six-plus-four paired forward read after transposition,
so the mixed pairing \(\langle f,g\rangle_b=0\) is paid.
Neither reverse order nor a paid \(g\)-square is asserted.

The four clean zero moments of either residual, paid against
\(U C^j\) for \(j=0,\ldots,3\), give its clean barycentric polynomial
\(R\) of degree at most two. In the eight finite coordinates
one has \(w_x h_x=R(x)/F_8'(x)\) for \(h=f\) or \(g\).
At clean nodes this is the prior formula; the virtual value at
\(\alpha\) is uniquely fixed by the constant pure moment, which
does not see the leading-coefficient coordinate.
The fifth scalar pure moment fixes that coordinate:
\[
 h_\infty=-[X^2]R/\eta .
\]
Indeed \(\sum_x w_x h_x x^5=\sum_x R(x)x^5/F_8'(x)\)
equals \([X^2]R\) by the degree-seven barycentric identity for
monic \(F_8\).
Thus the exact effective pairing of two residual numerators
\(R,S\) is
\[
 [X^7]\big((RS/K)\bmod F_8\big)
       +\frac{[X^2]R\, [X^2]S}{\eta}.
\]
Ignoring the second term, or treating the leading coefficient as
a physical scalar node, changes both constraints.

The actual forward three values \(f(0),f(r),f(s)\)
give \(R_f\) by \(R_f(x)=K(x)f(x)\) there.
For this linear model \(f(r)=-r^4/36<0\) and
\(f(s)=-s^2(9s^2-20rs+12r^2)/36<0\);
\(9(9s^2-20rs+12r^2)=(9s-10r)^2+8r^2\).
In particular \(f\) is nonzero. If precisely the infinity weight
is negative, \(R_f\) must have live quadratic coefficient; with
only the finite virtual weight negative, \(R_f(\alpha)\ne0\).
These are genuine ordered necessary conditions, not a full sign
classification.

The actual backward values at \(v,\theta,1\) give \(R_g\) in
the same way, from
\(g(v)=(1+\theta)J_1(v)-\theta J_0(v)-J_2(v)\),
\(g(\theta)=J_0(\theta)-J_2(\theta)\), and \(g(1)=0\).
The backward formulas use only the actual future active clean
donor clocks and the inherited grade-four adjoint bridge.

## 4. Exact projection and what remains

The script constructs the forward square over \(\mathbb Q(r,s)\)
and the mixed gate over its quadratic extension with
\(v^2-\sigma v+\tau=0\). The reduced numerator of the square has
irreducible bidegree (34,12). The reduced numerator of the
quadratic norm of the mixed gate has irreducible bidegree (38,12).
Their padded \(r\)-projection has degree 828, with irreducible
factor degrees \(1,1,8,8,21,30,480\) and multiplicities
\(36,18,6,18,2,2,1\). The degree-one roots are \(0,3/4\).
Only \(r=0\) is removed here. The other small factors are retained
pending guarded real fibre checks; so is the degree-480 factor.

Every actual specialization uses distinct labels, nonzero \(D\),
live \(\eta\) and finite weights, and the ordinary chronological
interpolation denominators. The final modular inverse of \(K\)
is regular whenever the multiplication matrix of \(K\) in the
monic quotient remains invertible, by Cramer's rule, so
specialized Euclidean intermediate pivots do not invalidate this
necessity. The quadratic norms of the interpolation denominators
in \(v\) are products at the two physical labels \(u,v\) and
remain nonzero by distinctness. No leading coefficient in the
mixed numerator needs to be nonzero: common finite roots satisfy
the padded norm/coordinate resultant even after degree drops.
The remaining task is an actual real fibre census and a
stage-level check, not just counting projected roots.

Run `python replay.py` with `python-flint==0.9.0` and assertions
enabled; add `--project` for the full degree-828 resultant and
exact factorization. Stock Lean checks cleared scalar cores for
the two-site pivot and the first-residual sign.
