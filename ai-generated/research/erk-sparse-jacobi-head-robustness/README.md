# Quantitative robustness of sparse positive quadrature obstructions

Status: independently peer-audited mathematical proof and exact arithmetic replay; not a Lean formalization. All sections were independently reviewed. This supplements the already established approximate-order closure theorem; it does not repeat its compactness proof. The purpose here is an explicit (conservative) numerical gap and a stable local descriptor in an orthogonal-polynomial basis.

For a positive real ERK of row cap \(k\), let
\[
          \delta_p\coloneqq
           \max_{|t|\le p}|t!\,\mathbf b^\top\boldsymbol\Phi_t(A)-1|.
\tag{1}
\]
We prove an explicit positive rational lower bound for \(\delta_{4k-1}\) for every \(k\ge3\), and explicit lower bounds at the stronger finite-cap exclusions \(p=4k-2\) for \(4\le k\le7\) and \(p=4k-4\) for \(8\le k\le12\). The constants are independent of the number of stages and coefficient magnitudes. They are far from numerically optimized; in particular they should not be mistaken for useful empirical thresholds of RK accuracy.

For exact signed tableaux, the same lower bounds apply to the excess absolute monomial conditioning factor \(\max_{|t|\le p}(t!|\mathbf b|^\top\boldsymbol\Phi_t(|A|)-1)\), by applying the result to the absolute tableau. No uniform bound on actual signed chain Jacobians alone is asserted; the separate height-isolation counterexample rules that out.

## 1. Moment error estimates in a natural orthogonal basis

Use the local positive probability quadratures and their normalized mixture from the closure theorem. Write \(I(f)=\int_0^1 f(X)\,dX\), \(u_j=1/(j+1)\), and let \(\mathbb E\) mean the finite average over local quadrature rules \(Q\). For \(\delta=\delta_p\le1/2\), that theorem proves
\[
 \begin{aligned}
 |\mathbb E Q(X^j)-u_j|&\le4\delta u_j
                  &&(0\le j\le p-2),\\
 \mathbb E\bigl(Q(X^j)-u_j\bigr)^2&\le8\delta u_j^2
                  &&(0\le j\le l),
 \qquad l=\lfloor(p-1)/2\rfloor-1 .
 \end{aligned}
\tag{2}
\]
The mixture weights are proportional to \(b_i c_i^{p-1}\); zero-clock rows of nonnegative \(A\) vanish.

For a polynomial \(P(X)=\sum_j P_jX^j\), define the weighted coefficient sum, omitting the constant,
\[
                      W(P)\coloneqq
                          \sum_{j\ge1}\frac{|P_j|}{j+1}.
\tag{3}
\]
Then for degree at most \(l\), Cauchy–Schwarz applied to the products of the individual moment errors in (2) gives
\[
                  \mathbb E(Q(P)-I(P))^2\le8\delta W(P)^2.
\tag{4}
\]
For a polynomial \(F\) of degree at most \(p-2\) with \(I(F)=0\), the first line of (2) gives \(\mathbb E Q(F)\le4\delta W(F)\).

Let \(L_j(X)=\sqrt{2j+1}\,P_j(2X-1)\), where \(P_j\) denotes the ordinary Legendre polynomial. Thus the \(L_j\) are orthonormal for \(I\). In the centered variable \(Y=X-1/2\) their multiplication recurrence is
\[
              YL_j=\sqrt{\beta_{j+1}}L_{j+1}
                       +\sqrt{\beta_j}L_{j-1},\qquad
              \beta_j=\frac{j^2}{4(4j^2-1)}
\tag{5}
\]
with the second term omitted at zero. The shifted polynomial coefficients are explicitly
\[
 P_j(2X-1)=\sum_{i=0}^j(-1)^{j-i}
                         \binom ji\binom{j+i}{i}X^i .
\tag{6}
\]
Thus every squared weighted coefficient sum below is rational, even when a product includes square-root normalization factors.

## 2. Direct quantitative quasi-Gaussian obstruction, every \(k\ge3\)

Take \(p=4k-1\), so \(l=2k-2\). For each positive at-most-\(k\)-node local rule define its Gram defect
\[
 q(Q)^2\coloneqq
       \sum_{i,j=0}^{k-1}\bigl(Q(L_iL_j)-\delta_{ij}\bigr)^2
          +\sum_{i=0}^{k-2}Q(L_kL_i)^2 ,
\tag{7}
\]
where \(\delta_{ij}\) is the Kronecker delta. All polynomials in (7) have degree at most \(l\), and their reference errors vanish. Define the rational coefficient constant
\[
 A_k\coloneqq
       \sum_{i,j=0}^{k-1}W(L_iL_j)^2
                          +\sum_{i=0}^{k-2}W(L_kL_i)^2 .
\tag{8}
\]
Equation (4) gives \(\mathbb E q^2\le8\delta A_k\).

Put
\[
 \alpha=\frac{\beta_{k-1}}{\beta_{k+1}},\quad
 \gamma=\alpha-1=\frac{4k}{(k+1)^2(4(k-1)^2-1)},\quad
 \lambda=1+\gamma/2,\quad
 F=L_{k+1}^2-\lambda L_k^2+\lambda-1 .
\tag{9}
\]
Here \(0<\gamma\le1/3\), the uniform integral of \(F\) is zero, and \(\deg F=2k+2\le p-2\).

We first show the robust local inequality
\[
                q(Q)\le\gamma/16
             \quad\Longrightarrow\quad Q(F)\ge\gamma/4 .
\tag{10}
\]
Let \(G\) be the \(k\)-by-\(k\) Gram matrix of \(L_0,\ldots,L_{k-1}\) for \(Q\), and abbreviate \(q=q(Q)\). Its Euclidean operator norm difference from the identity is at most \(q\). Thus \(G\) is positive definite under the hypothesis of (10). The \(k\) functions form a basis of the functions on the at-most-\(k\)-point support. Write
\[
 r_j=Q(L_j^2),\quad
 v=Q(L_kL_{k-1}),\quad w=Q(L_{k+1}L_{k-2}).
\]
The coordinates of the inner products of \(L_k\) with that basis have squared norm at most \(v^2+q^2\), so the Gram inverse gives
\[
             r_k\le\frac{v^2+q^2}{1-q},
                    \qquad v^2\ge(1-q)r_k-q^2 .
\tag{11}
\]
Self-adjointness of multiplication by \(Y\), and (5), give
\[
 \sqrt{\beta_{k+1}}w
  =\sqrt{\beta_{k-1}}v
      +\sqrt{\beta_{k-2}}\,Q(L_kL_{k-3})
      -\sqrt{\beta_k}\,Q(L_{k-1}L_{k-2}).
\tag{12}
\]
The last two errors are among the components of (7). Since \(1/16<\beta_j\le1/12\), (12) has the form \(w=\sqrt\alpha v+e\), with \(e^2\le3q^2\) by Cauchy–Schwarz. Also \(r_{k+1}\ge w^2/(1+q)\). For \(\tau=\gamma/16\), the elementary inequality
\((x+e)^2\ge(1-\tau)x^2-e^2/\tau\) gives
\[
 r_{k+1}\ge
 \frac{\alpha(1-\tau)(1-q)}{1+q}r_k
       -\frac{\alpha(1-\tau)q^2+3q^2/\tau}{1+q}.
\tag{13}
\]
Since \(\alpha\le4/3\), the first coefficient is at least
\(\alpha-\alpha(\tau+2q)\ge1+3\gamma/4\ge\lambda\).
The subtracted error is at most
\((4/3)\gamma^2/256+3\gamma/16<\gamma/4\).
This proves (10) even for arbitrarily large terminal Jacobi coefficients; no bound on \(r_k\) was needed.

For arbitrary \(Q\) we have \(Q(F)\ge-B_k\), with \(B_k=2(2k+1)\). Indeed on \(0\le X\le1\), \(|P_k(2X-1)|\le1\). On \(X\ge1\), \(P_{k+1}(2X-1)\ge P_k(2X-1)\ge0\) by the positive and increasing coefficients of the Legendre polynomial expanded at argument one. Also \(\lambda\le(2k+3)/(2k+1)\), directly from the formula for \(\gamma\). Hence \(F\ge0\) there. (The usual Legendre bound on \([-1,1]\) also follows from the Legendre differential equation: \((1-t^2)P_j'(t)^2+j(j+1)P_j(t)^2\) is increasing for \(0\le t\le1\), and reflection covers negative \(t\).)

Consequently there is the explicit local penalty inequality
\[
              Q(F)+K_k q(Q)^2\ge\gamma/4,\qquad
 K_k\coloneqq\frac{B_k+\gamma/4}{(\gamma/16)^2},
\tag{14}
\]
using (10) for the small-defect case and the pointwise lower bound otherwise. Averaging, then using (2),(4),(8), proves the explicit gap
\[
 \boxed{\displaystyle
   \delta_{4k-1}\ge
    \min\left(\frac12,\,
       \frac{\gamma/4}{4W(F)+8K_k A_k}\right).}
\tag{15}
\]
This formula is rational, finite and applies to every \(k\ge3\). At \(k=3\) its second term is exactly
\[
                         \frac1{113135626441424}.
\tag{16}
\]
The bounds decay rapidly with \(k\), primarily from converting back to monomial relative order defects. They are certificates of a strictly positive gap, not estimates of the optimal gap.

## 3. Stable replacement of a paid Jacobi head

There is a general perturbation theorem useful for the sharper positive order exclusions as well. Let \(l\) be the low exactness degree in (2), and put \(r=\lfloor l/2\rfloor,\ s=\lfloor(l-1)/2\rfloor\). Define instead the head defect
\[
 q(Q)^2\coloneqq
   \sum_{i,j=0}^{r}(Q(L_iL_j)-\delta_{ij})^2
   +\sum_{i,j=0}^{s}(Q(YL_iL_j)-I(YL_iL_j))^2.
\tag{17}
\]
This is precisely the deviation of the low orthogonal Gram matrix and the paid block for multiplication by \(Y\). Its moment degrees are all at most \(l\). Thus
\[
 \mathbb E q^2\le8\delta A_l^{\rm head},\qquad
 A_l^{\rm head}=
   \sum_{i,j=0}^{r}W(L_iL_j)^2
       +\sum_{i,j=0}^{s}W(YL_iL_j)^2 .
\tag{18}
\]

For an individual local rule with \(q\le1/2\), its Gram matrix through degree \(r\) is positive definite, so it has at least \(r+1\) support nodes. Write the monic local orthogonal-polynomial recurrence for multiplication by \(X\) in terms of diagonal coefficients \(a_j^Q\) and squared offdiagonal coefficients \(\beta_j^Q\). These are nonnegative (positive for existing offdiagonal edges), because \(Q\) is supported on nonnegative nodes and the corresponding symmetric Jacobi matrix is the compression of multiplication by \(X\).

The local norm of every monic orthogonal polynomial of degree \(j\le r\) lies between \(1-q\) and \(1+q\) times its uniform norm squared. This follows by minimizing \(Q(P^2)\) over monic degree-\(j\) polynomials, using the Gram bound on all lower-degree coefficients. Taking ratios gives
\[
 \frac{1-q}{1+q}\le\frac{\beta_j^Q}{\beta_j}
                          \le\frac{1+q}{1-q}
                     \qquad(1\le j\le r).
\tag{19}
\]

For the paid diagonal \(j\le s\), write its local monic polynomial with the uniform leading normalization as \(L_j+\sum_{i<j}c_iL_i\). Orthogonality solves its lower coefficients by a Gram block inverse, giving \(\|\mathbf c\|_2\le q/(1-q)\le2q\). The uniform matrix for multiplication by \(Y\) on these coordinates has norm at most \(1/2\) and diagonal value zero at \(L_j\). Therefore its value on the perturbed polynomial differs from zero by at most \(2q+2q^2\le3q\). The difference of the local multiplication block from uniform, by (17), adds at most \(q(1+4q^2)\le2q\). Dividing by the local norm squared, at least \(1-q\), gives
\[
                            |a_j^Q-1/2|\le10q
                                   \qquad(0\le j\le s).
\tag{20}
\]

Now replace the coefficients paid in (19),(20) by the exact uniform coefficients \(\beta_j,1/2\), keeping all free later coefficients unchanged. Call the new spectral probability quadrature \(Q^*\). The replacement symmetric Jacobi matrix need not be positive semidefinite; its spectral nodes may be negative. But all its diagonal entries and squared adjacent entries are still **nonnegative**, and exactness through degree \(l\) follows from the return-path formula for the moments: the first free diagonal at index \(s+1\) costs \(2(s+1)+1>l\) return steps, and the first free edge costs \(2(r+1)>l\). Padding a shorter support by zero connecting edges has no effect on these moments.

This observation gives a useful **relative moment comparison** even when the free coefficients are unbounded. In the uncentered \(X\)-Jacobi matrix, each return path for the \(n\)-th moment has a nonnegative product weight. Every adjacent edge is traversed equally often in each direction on a return path, so its weight can be expressed using squared offdiagonal coefficients rather than their square roots. From (19),(20), if \(q\le1/80\), the ratio of each replaced positive coefficient to its old value lies between \(1-40q\) and \(1+40q\); unchanged zero factors stay zero. There are at most \(n\) factors in a return path. Summing nonnegative path weights therefore gives
\[
      (1-40q)^n Q(X^n)\le Q^*(X^n)
                       \le(1+40q)^n Q(X^n).
\tag{21}
\]
In particular, for \(q\le1/(80N)\) and \(1\le n\le N\),
\[
             |Q^*(X^n)-Q(X^n)|\le80nq\,Q(X^n).
\tag{22}
\]
Here \((1+x)^n\le1/(1-nx)\) when \(nx<1\) proves the upper error and Bernoulli's inequality the lower. The nonnegative uncentered path weights are essential; one cannot apply this relative summation argument to arbitrary signed path contributions.

## 4. Explicit robustness of an existing strict local dual

Suppose an exact-head dual polynomial \(F\) has degree \(N\le p-2\), \(I(F)=0\), and a certified margin \(Q^*(F)\ge\mu>0\) on the entire replacement-head parameter domain. Suppose also the scalar polynomial satisfies \(F(X)\ge-B\) for all \(X\ge0\). Besides \(W(F)\) set \(W_1(F)=\sum_{n\ge1}n|F_n|/(n+1)\). These quantities are rational for the polynomial norm duals.

Choose a good-head threshold
\[
              q_0\coloneqq
                   \min\left(\frac1{80N},\frac{\mu}{960W_1(F)}\right).
\tag{23}
\]
For a local rule with \(q\le q_0\), (22) shows
\[
                   Q(F)\ge\mu
                     -80q_0\sum_{n\ge1}n|F_n|Q(X^n).
\]
For \(\delta\le1/2\) all averaged moments in this sum are at most \(3u_n\) by (2); thus the total correction averaged over the good rules is at most \(240q_0 W_1(F)\le\mu/4\). The mass of the bad rules is at most \(8\delta A_l^{\rm head}/q_0^2\), by (18). Consequently
\[
        \mathbb E Q(F)\ge
             3\mu/4-(\mu+B)\,8\delta A_l^{\rm head}/q_0^2 .
\]
Combining with \(\mathbb E Q(F)\le4\delta W(F)\) yields
\[
 \boxed{\displaystyle
  \delta_p\ge
   \min\left(\frac12,\,
     \frac{3\mu/4}{4W(F)+8(\mu+B)A_l^{\rm head}/q_0^2}\right).}
\tag{24}
\]
This is an explicit rational quantitative gap from a strict exact-head certificate. It does not use arbitrary compactness of high moments or a bound on the later Jacobi parameters.

## 5. Applying the bound to the sharper finite-cap exclusions

Use the already verified Legendre norm duals \(F=L_H^2-\sum_j w_jL_j^2+c\) from the sharp positive ERK proofs. In all cases \(w_j\ge0,c\ge0\) and \(\sum w_j(2j+1)\le2H+1\). Thus \(F(X)\ge0\) for \(X\ge1\) by the increasing Legendre values outside the interval, and \(F(X)\ge-\sum w_j(2j+1)\) on \([0,1]\). Take \(B=\sum w_j(2j+1)\).

For \(4\le k\le7\), the low degree is \(2k-3\). After head replacement the only free parameters are the final squared adjacent entry \(z\ge0\) and the final centered diagonal \(s\). The earlier two-parameter duals are strictly positive for every such \(z,s\), without a restriction on the spectrum. For \(8\le k\le12\), the low degree is \(2k-4\); the free parameters are the penultimate and final centered diagonals \(a,s\ge-1/2\), and \(z\ge0\). The earlier three-parameter dual certificates cover this entire half-space. This is why possible negative spectral nodes of \(Q^*\) cause no problem: the certified replacement domains concern the free coefficients, not positivity of those nodes.

For the two-parameter cases, take the exact smallest compact Bernstein coefficient from the earlier certificate; both shifted unbounded-tail constant terms exceed it. The companion computation checks these tails by evaluating the direct Jacobi moments at \(z=1/8,s=0\) and at \(z=0\) (the latter decouples the final diagonal). The margins are
\[
\begin{array}{c|l}
 k&\mu\\\hline
4&34135789/58982400000\\
5&205768802657592743/10105972148142080000\\
6&23903520722740074347/733973388900433920000\\
7&24828868542785521811867989/745878349409065886841569280
\end{array}
\]
For the three-parameter cases we use a simpler but much weaker margin, obtained directly from the denominator and maximum-depth bounds in the already positive Bernstein certificate. If the initial mixed-basis coefficients on a region have a common positive denominator of bit length \(b\), every midpoint subdivision at coordinate degree \(d\) multiplies that denominator by \(2^d\). Thus at maximum depth \(m\), each strictly positive coefficient is greater than \(2^{-(b+d_{\max}m)}\), because its integer numerator is at least one. The strict constant-power slice establishes that lower bound uniformly throughout the region. The exact initial coefficient-denominator bit lengths, in the five regions of that proof, are
\[
\begin{array}{c|rrrrr|r}
 k&1&2&3&4&5&\text{margin exponent}\\\hline
8&83&89&89&93&95&445\\
9&88&91&98&102&107&555\\
10&105&109&120&127&129&633\\
11&124&134&141&147&151&711\\
12&156&158&170&173&175&791
\end{array}
\]
The last column uses depths \(0,0,3,0,25\) for \(k=8\) and \(0,0,3,0,28\) otherwise, with coordinate degree at most \(2k-2\). Taking \(\mu=2^{-\text{margin exponent}}\) is therefore sufficient. The companion script independently reconstructs the polynomial recurrence and the initial mixed-basis denominators; it relies on the previously certified subdivision depths and sign checks, not on a new unverified sign assumption.

Substituting these margins in (24) gives explicit gaps at the excluded orders \(14,18,22,26,28,32,36,40,44\). The replay reports their approximate base-ten logarithms only for legibility; the defining fractions are computed exactly. These denominator-based bounds become extremely small and are not useful numerical approximations to the optimal residual gap. Their virtue is a uniform, fully quantitative implication of the earlier exact positivity proofs without rerunning nonlinear optimization or bounding the tableau.

All constants in the gap statements are rational. Their real proofs are finite polynomial inequalities on local node positions, weights and moments (the square identities can be used to eliminate norm roots). For each finite number of local rules the final inequality is a finite polynomial implication with these same rational constants; by real-closed-field transfer it applies to every ordered field. This assertion does not use a sequential argument in non-Archimedean fields.

## 6. Exact perturbation and falsification checks

The accompanying script uses exact rational arithmetic for the coefficients, moment recurrences, denominator margins and gap formulas. Its small synthetic validation generates positive-support tridiagonal Jacobi rules with rationally perturbed paid heads and large free terminal parameters; positive LDL pivots certify the original nodes nonnegative. It calculates the moments directly by the monic multiplication recurrence, then replaces the head and checks the paid low moments and comparison (22) (by squaring with the exact value of \(q^2\)). The six primary rules cover the quasi, two-free-parameter and three-free-parameter regimes at \(k=3,4,8\). All 92 tested moment inequalities pass. Five additional good quasi components pass (10). The largest observed squared comparison ratio \(|\Delta M_n|^2/(n^2q^2M_n^2)\) is about \(0.146\), against the certified bound \(6400\). This confirms that the proof constants are very conservative even locally.

As a falsification control, rational one-node rules that do not match the low moments give a genuinely negative value of the unpenalized quasi dual \(F\) for every tested \(k=3,\ldots,12\). The low Gram defect cannot simply be discarded. These are exact theoretical probes, not new ODE application counts and not evidence of a universal empirical ranking. The separate signed-chain falsification theorem shows a stronger practical limitation: optimal linear coefficient sensitivities can coexist with diverging actual nonlinear sensitivities.

The local Gram defects in (7),(17) are natural orthogonal-moment diagnostics for these particular positivity constraints. They are not proposed as additional default problem-independent RK accuracy scores.
