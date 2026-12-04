# An actual tenth primitive stage on a spectral inlet

For a real twenty-stage DIRK tableau of ordinary order twelve, this packet realizes the three previously prescribed anchored primitives in the **tenth** physical row. At the five-site spectral example they could not extend beyond the original six marked sites. We change the two early controls, not the definition of the order conditions. This is an intermediate construction toward order thirteen, not an order-thirteen or order-fourteen method.

## Obtain a chronological inlet throughout a spectral family

We use the five-site moment functional \(\nu\), polynomial operator \(K_s\), normalization \(\nu(1)=1\), and scale \(s=.923664805205\) from the [five-site construction](../dirk14-five-site-spectral-inlet-real-order-twelve/README.md). Its equation is \(\nu K_s=\alpha\nu+\beta\nu X\) on \(P_4\). Recover the prescribed two Lobatto marks and three added marks with the same monic cubic as before, but now require its ninth-stage root to be
\[
                      r_9\coloneqq -\alpha/\beta .                     \tag{1}
\]
The cubic coefficients are determined by its two original moment equations and (1). Its other two roots give stages seven and eight in the indicated order. The following observation explains why the original eighth-stage determinant vanishes on this family, rather than requiring another equation. All divisions below are on the regular chart; in particular \(\beta\ne0,1\).

Put \(\eta(V)\coloneqq\nu((X-r_9)V)\). This is the four-site inverse-mark cardinal functional on the first two and seventh/eighth marked clocks, up to a common nonzero scalar. Thus \(\nu K_s=\beta\eta\). Take a linear combination of the three prefix-six null inputs whose values at both stages seven and eight are zero. Its polynomial part has the form \(P=X(X-s)V\), its marked part is a constant multiple of \(f(X-s)\), and \(JP(s)=0\). For the last assertion, in the dimensionless variable \(x=X/s\) the three polynomials are \(N,xN,-x(x-1)(2x-1)/180\), where \(N=x(x-1)(x^2-x+1/5)\); their integrals on \([0,1]\) are zero. Since \(rV(r)/f(r)\) is constant at the four sites, the leading two coefficients of its four-node interpolant are zero: \(\eta(V)=\eta(XV)=0\). Put \(Q=JP/[X(X-s)]=K_s V\). Differentiating \(XJP\) and using its zero values at 0 and \(s\) gives \(K_s(XV+Q)=XQ\). Consequently \(\nu(Q)=0\) and
\[
       \eta(Q)=\nu(XQ)=\beta\eta(XV+Q)=\beta\eta(Q),\qquad \eta(Q)=0 . \tag{2}
\]
The interpolant to \(-rQ(r)/f(r)\) on four sites therefore has degree at most two. After multiplication by \(X-s\) it agrees with the cubic correction already fixed at the first two sites, \(s\), and stage seven, and so gives the required zero at eight. The first two physical rows of input values on stages seven and eight are independent, hence this proves the causal compatibility. Independently, the replay verifies its determinant as an identity in a quadratic extension of \(\mathbb Q(\alpha)\) at the chosen fixed \(\beta=-.0493\).

## Impose the tenth-stage primitive and its actual mark simultaneously

Write \(m_j=\nu(X^j)\). For a tentative tenth clock \(a\), consider the six-site cardinal functional \(\widetilde\nu\) with moments \(n_j\) satisfying
\[
        n_0\coloneqq t,\qquad n_{j+1}\coloneqq a n_j+m_j\quad(0\le j<5).
                                                                    \tag{3}
\]
The scale is common to both functionals. Indeed \(\widetilde\nu((X-a)V)=\nu(V)\); interpolating on the six sites proves that it agrees with the old inverse-mark cardinal data, and the tenth mark is
\[
        z\coloneqq \frac{\sigma a}{\widetilde\nu(\pi)},\qquad
        \sigma\coloneqq s^4\nu(D)/1800,\qquad \pi\coloneqq\prod_{r\ {\rm old}}(X-r).
                                                                    \tag{4}
\]
Here the five old sites exclude \(s\), which is an additional known mark; \(D\) is the spectral cubic. The three independent inputs from the frozen predecessor have scalar part \(X(X-s)V\), with \(\nu(V)=\nu(XV)=0\). Given their vanishing values on the first nine physical rows, their required stage-ten images must be a common multiple of their stage-ten values. Evaluating the interpolating corrections at the sixth node gives these two rows, up to common nonzero factors, as \(\widetilde\nu K_s,\widetilde\nu\) on the three-dimensional kernel above (use \(\nu K_s=\alpha\nu+\beta\nu X\)). Thus it suffices that the rows
\[
              (\nu,\nu X,\widetilde\nu,\widetilde\nu K_s)|_{P_4}
                          \quad\text{have rank at most three}.         \tag{5}
\]
Eliminate the first two coordinates using the nonsingular two-by-two moment minor. Two minors of the remaining two-by-three matrix, with nonzero common pivot, impose (5). The third equation is the physical mark relation \(z^2+S(a)z-\kappa T(a)=0\), where \(\kappa,S\) are determined at the six original sites including \(s\). The fit for the actual physical row is also repeated directly without the moment-coordinate transform.

With fixed \(\beta\), these are three equations in \((\alpha,a,t)\). The interval contraction in a radius-\(10^{-250}\) box has center displacement \(<1.37\cdot10^{-408}\), derivative infinity norm \(<7.21\cdot10^{-230}\), and invertible center Jacobian (absolute determinant \(>9.588\cdot10^{-9}\)). The exact real zero has \(a\) between .28844236 and .28844237, \(z\) between -.000476809 and -.000476807. The eight interpolation conditions at the six earlier marks, terminal site and added tenth site determine \(F,L\); the third measured clock is the first of the six interior candidates. The eight remaining real roots of \(G=F^2+SFL-\kappa TL^2\) are isolated separately. This gives sixteen distinct nonzero marked masses with pairwise clock separation \(>.03314\).

## Preserve ordinary order; test the next site

Use the genuine tenth row supplied by (5), the physical through-six block elsewhere, and the three terminal adjoint repairs of the predecessor. The tenth row satisfies all nine old constraints as well as the three prescribed new ones; none of the terminal repairs changes that row. The predecessor's low-action, exact partial-fractions quadrature, and product/extension proof of order twelve apply without modification. The program exports the full tableau and checks all the degree and minor hypotheses. As an independent check, all 7,813 original tree defects through twelve enclose zero with absolute bound \(2.42\cdot10^{-185}\). A size-thirteen defect is in (.00000196854,.00000196856).

At fixed scalar completion, a further site at eleven requires the three-by-three determinant of the input triples at ten and eleven and the required output triple at eleven to vanish. For each of the nine possible new preterminal sites its absolute value exceeds \(2.23\cdot10^{-16}\). This is a fixed-geometry exclusion, not a claim about varying \(\beta\), or all twenty-stage methods.

Run `python -B replay.py` with python-flint, alongside the hash-pinned predecessors (or set `RK_RESEARCH_DIR` to their common parent). The certificate uses exact rational identities and directed interval arithmetic, not Lean.
