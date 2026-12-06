# Positive mixtures improve the sparse RK lower orders

This is a constructive supplement to [the nonnegative-coefficient sparse bounds](../rk-positive-sparse-bounds). Instead of requiring every output-supported stage to have the complete exact-flow profile, it uses a positive average of several such profiles. The distinction permits one more order while retaining the same bound on strict row support.

**Theorem.** Let \(k\ge1\). Over every ordered field there are ordinary Runge–Kutta tableaux of each exact order
\[
                         1\le p\le 2k+2
\tag{1}
\]
in each of ERK, DIRK, and strict SDIRK, with at most \(k\) nonzero strict predecessors per row and with all physical coefficients \(a_{ij},b_i\ge0\). The coefficients may be chosen rational. In the strict SDIRK case the common diagonal is strictly positive.

This improves the previously guaranteed range \(p\le2k+1\) for ERK and strict SDIRK, and also extends the coefficient-domain statement from real closed fields to all ordered fields. It agrees with the sharp positive one-predecessor ceiling four. For general \(k\) it is a lower bound, not an assertion of the sharp positive ceiling. For \(k=0\) the sharp respective ceilings remain one, two, two.

## 1. A positive mixture of sparse local quadratures

The first step is a finite moment argument. Let \(g\ge1\), let \(k\ge\max(1,\lfloor g/2\rfloor)\), and put
\[
                         m\coloneqq\max(1,\lfloor g/2\rfloor).
\tag{2}
\]
Let \(Q\) be any positive finite quadrature on fixed real nodes, with positive total mass, and write its moments as \(u_j=Q(X^j)\), \(0\le j<g\).

There is a finite convex combination of quadratures \(Q_\nu\) on subsets of those same nodes, with each using at most \(m\le k\) positive weights, such that
\[
 Q=\sum_\nu\theta_\nu Q_\nu,\qquad
 \sum_\nu\theta_\nu=1,\quad \theta_\nu\ge0,\qquad
 Q_\nu(X^j)=u_j\quad(0\le j<m).
\tag{3}
\]
Here all moments of \(Q\), not just the low ones, are preserved by the average.

To prove this directly, let \(\mathbf w\) be the positive weights of \(Q\). If its support has size greater than \(m\), the first \(m\) moment equations have a nonzero null vector \(\mathbf d\) supported within that support. Because the constant moment is included, \(\mathbf d\) has entries of both signs. Increase and decrease the vector \(\mathbf w\) in that direction until the first weight becomes zero, using the two positive maximal step lengths
\[
 t_+=\min_{d_i<0}\frac{w_i}{-d_i},\qquad
 t_-=\min_{d_i>0}\frac{w_i}{d_i}.
\]
Then
\[
 \mathbf w=
   \frac{t_-}{t_++t_-}(\mathbf w+t_+\mathbf d)
  +\frac{t_+}{t_++t_-}(\mathbf w-t_-\mathbf d).
\]
Both new weight vectors are nonnegative, satisfy the same low moment equations, and have strictly smaller support. Repeat until their supports have size at most \(m\). This gives (3) in finitely many steps. With rational nodes, weights and moments, null vectors can be chosen rational, so every number in this decomposition is rational.

Give a moment variable \(U_j\) weight \(j+1\). Every monomial of weighted degree at most \(g\) has at most one factor from the indices \(j\ge m\), counting multiplicities: two such factors would have weight at least \(2m+2>g\). All factors with \(j<m\) are fixed by (3). Accordingly,
\[
 \sum_\nu\theta_\nu G\bigl((Q_\nu(X^j))_j\bigr)
                       =G((u_j)_j)
\tag{4}
\]
for every scalar polynomial \(G\) of weighted degree at most \(g\). Constant factors cause no difficulty. If \(g=1\), the choice \(m=1\) preserves the mass and the assertion is immediate.

Thus a dense positive quadrature can be replaced by a positive mixture of \(k\)-node local quadratures while preserving every required product of moments in this weighted budget. It is not necessary for each sparse quadrature to integrate all the high moments separately.

## 2. Rational positive quadratures and a uniform small-diagonal choice

We will need a positive finite quadrature exact for uniform moments \(I(X^j)=1/(j+1)\) through degree \(N-1\), on \(N\) distinct rational nodes strictly in \((0,1)\). Such a rule always exists: start from the \(N\)-node Gaussian rule, whose nodes are simple and interior and whose weights are positive, and approximate its nodes by distinct rational numbers. Solve the \(N\) moment equations by the square Vandermonde matrix. The solution depends continuously on the distinct nodes, so a sufficiently close approximation still gives positive weights. They are rational, because the nodes and target moments are rational.

We also require a rational positive **output** quadrature exact through degree \(p-1\) but not degree \(p\). Take \(N=p\) in the same argument, but first perturb one Gaussian node by a small nonzero displacement. If \(P(X)\) is the original monic node polynomial and \(\xi_i\) the perturbed node, the integral of the new node polynomial changes by a nonzero multiple of \(I(P(X)/(X-\xi_i))\). This latter number is nonzero: the original Gaussian quadrature is exact on that degree-\((p-1)\) polynomial, which is zero at the other nodes and nonzero at \(\xi_i\), with positive weight there. Thus the perturbed node polynomial has nonzero integral. Approximate all perturbed nodes by distinct rational interior nodes sufficiently closely, and solve the first \(p\) moment equations. Positivity and the nonzero integral persist. Since the rational node polynomial is monic of degree \(p\) and vanishes at all nodes, the quadrature fails exactly at the next moment. This also works for \(p=1\).

For the common-diagonal construction, fix one rational interior node set and positive rational weights exact for \(I\) through degree \(2k\), taking \(N=2k+1\). For a small nonnegative rational \(\lambda\), use the same nodes to integrate
\[
                      I_\lambda(f)\coloneqq I(f)-\lambda f(1).
\tag{5}
\]
The first \(N\) target moments are the original moments minus \(\lambda\) in each component. The new weights are affine rational functions of \(\lambda\), obtained using the same inverse Vandermonde matrix. Consequently they remain strictly positive for \(0\le\lambda\le\lambda_0\) for some \(\lambda_0>0\). We may take \(\lambda_0\) rational and smaller than one. All nodes are fixed, and in particular are bounded below by a fixed rational \(a\) with \(0<a<1\). This avoids varying orthogonal polynomials at the recursive stages.

All these statements were established over \(\mathbb R\) to choose the rational data. The resulting identities and strict inequalities involve only rational numbers, and hence hold over every ordered field.

## 3. Positive averages of the exact-flow stage profile

Use tree grade \(|t|-1\), and let \(F_t=t!/|t|\) be the forest factorial. We show by induction on \(g\), for \(0\le g\le2k+1\), that at any positive target clock \(x\) there is a finite **positive average of actual stage profiles** satisfying
\[
               \sum_\ell\mu_\ell\boldsymbol\Phi_t(A_\ell)_{i_\ell}
                         =\frac{x^{|t|-1}}{F_t},
                  \qquad |t|-1\le g,
           \qquad \mu_\ell\ge0,\quad\sum_\ell\mu_\ell=1 .
\tag{6}
\]
The \(A_\ell\) are actual finite row-sparse tableaux, and \(i_\ell\) are their designated root stages. When \(g\ge1\), every one of these root stages has actual clock \(x\). All physical coefficients are nonnegative. We prove this for explicit tableaux, and for tableaux with one prescribed sufficiently small common positive diagonal. The variable-diagonal class then inherits both constructions.

It is important to justify how mixtures pass through products of child-tree weights. Take \(k\) predecessor mixtures satisfying (6) at budget \(g-1\). For fixed strict row coefficients, choose one actual predecessor block independently from each mixture, append a new row using those designated predecessor stages, and average over all tuples with their product probabilities. To compute a root tree weight, expand the product of its extension factors. All the factors assigned to one predecessor slot in any term are weights of trees whose rooted sum has total grade at most \(g-1\). The rooted-sum identity for Butcher weight vectors makes their product exactly the weight of that single rooted sum. Thus averaging the chosen predecessor in that slot gives its prescribed exact-flow product, by (6). Independence of the choices across slots permits the successive averages. This reasoning remains valid with a self diagonal: recursively expand its smaller child-tree weights as well; for a child of grade \(h\) the predecessor products used by its expansion have total grade at most \(h\), so across the original root children the grade in any slot is at most the original grade minus the number of root children, and hence at most \(g-1\) for a nonleaf tree. Empty products are the leaf weight one. There is no unjustified averaging of correlated stage-weight factors.

### 3.1. Explicit tableaux

At budget zero take one origin stage; only the leaf value is needed, regardless of the target clock. At positive budget choose the rational positive quadrature of §2 exact for uniform moments through degree \(2k\), and decompose it as in §1 at budget \(g\). Each local rule \(Q_\nu\) has at most \(k\) positive weights, total mass one, and nodes \(\xi_\alpha\in(0,1)\).

For that rule, put coefficients \(xw_\alpha\) in the appended row, with predecessor mixtures at target clocks \(x\xi_\alpha\), budget \(g-1\). The row sum is \(x\). After averaging over these predecessor choices, as justified above, a root child \(u\) contributes the factor
\[
                \frac{x^{|u|}}{F_u}\,Q_\nu(X^{|u|-1}) .
\]
The product over the root children is a constant times a weighted monomial in the local moments of degree \(|t|-1\le g\). Now average over \(\nu\). By (4) the local moments can all be replaced by \(I(X^j)\) in that product. This gives the exact value \(x^{|t|-1}/F_t\), proving (6). Each component uses only nonnegative coefficients and at most \(k\) predecessors. All operations use rational data when \(x\) is rational.

### 3.2. Strict common-diagonal tableaux

Suppose a finite list of positive rational output target clocks is prescribed, with smallest value \(x_{\min}\), and the desired maximum budget is \(g_*\le2k+1\). Use the fixed rational nodes and the positive weights for \(I_\lambda\) from §2. Choose one rational diagonal \(\gamma>0\) sufficiently small that
\[
                        \gamma\le\lambda_0 x_{\min} a^{g_*}.
\tag{7}
\]
At every recursive positive-budget node of target clock \(x\), set \(\lambda=\gamma/x\). Every strict child clock is obtained by multiplying by a node at least \(a\), and every recursion depth is at most \(g_*\). Thus \(0<\lambda\le\lambda_0\) at every such node.

At budget zero use a one-stage block with diagonal \(\gamma\). At positive budget decompose the positive strict quadrature for \(I_\lambda\) according to §1. Its local rules \(Q_\nu\) all have mass \(1-\lambda>0\), and preserve their first \(m\) moments. Give the new row its diagonal \(\gamma\), strict coefficients \(xw_\alpha\), and predecessor mixtures at clocks \(x\xi_\alpha\), budget \(g-1\), with this same \(\gamma\). Its row sum is
\[
                         \gamma+x(1-\lambda)=x .
\]

After averaging the actual predecessor choices, the root tree profile for rule \(Q_\nu\) is the following recursively defined polynomial in the strict moment variables \(U_j=Q_\nu(X^j)\):
\[
 S_\bullet=1,\qquad
 S_t(U)=\prod_{u\text{ child of root}}
       \left(\gamma S_u(U)+\frac{x^{|u|}}{F_u}U_{|u|-1}\right).
\tag{8}
\]
The self recurrence is on smaller trees, so it is finite. Equation (8) follows from the rooted-sum averaging argument, not by replacing an arbitrary nonlinear function of a random stage by the function of its mean. Its weighted degree in \(U_j\) is at most \(|t|-1\), because each child factor has weight at most \(|u|\). Equation (4) therefore makes the average over \(\nu\) equal to (8) evaluated at the strict moments \(U_j=1/(j+1)-\lambda\).

At those moments, induction over the children gives the exact-flow profile. If \(S_u=x^{|u|-1}/F_u\), its extension factor in (8) is
\[
 \gamma\,\frac{x^{|u|-1}}{F_u}
 +\frac{x^{|u|}}{F_u}\left(\frac1{|u|}-\lambda\right)
 =\frac{x^{|u|}}{u!}.
\]
Thus (6) holds. Every component tableau has the same strictly positive common diagonal \(\gamma\), and nonnegative coefficients, with at most \(k\) strict predecessors. All mixtures and predecessor blocks are finite. When the target clocks and \(\gamma\) are rational, every recursive clock, strict weight, and mixture probability is rational, including the support-reduction coefficients in (3).

## 4. Realize the positive mixtures as one ordinary tableau

For a desired \(2\le p\le2k+2\), select the positive rational output quadrature of §2 with nodes \(x_i\) and weights \(\beta_i\), exact through degree \(p-1\) but not \(p\). For each \(x_i\) use the positive profile mixture (6) with \(g=p-1\). In the common-diagonal case select \(\gamma\) once for all output roots as in (7).

Take disjoint copies of the finite component blocks in all these mixtures. On the designated root of each component at output node \(x_i\) put output weight \(\beta_i\mu_\ell\), and use zero output weights elsewhere. This is one finite ordinary RK tableau with the stipulated structural and nonnegativity restrictions. The elementary weights through order \(p\) are those of the output quadrature on the exact profile (6), hence are \(1/t!\).

For the next bush, each output root has actual clock \(x_i\), and its mixture weights sum to one. Its output moment is consequently exactly the output quadrature's moment of degree \(p\). That moment is not exact, so the order-\((p+1)\) condition fails. This gives exact ordinary order \(p\), not merely order at least \(p\).

For \(p=1\), the explicit origin with output weight one, or one implicit stage of positive diagonal different from \(1/2\), suffices. This completes the theorem.

The constructions deliberately allow many zero output weights and many stages. They are ordinary RK methods, not SSP certificates, and no minimum-stage, bandwidth-\(k\) (for \(k>1\)), or numerical-conditioning claim is made.

## Exact replay

The standalone `verify.js` first checks the weighted-monomial support-reduction identities over rational numbers through grade nine. It then constructs actual finite nonnegative order-six tableaux with at most two strict predecessors per row, both explicit and with strictly positive common diagonal \(10^{-12}\). To keep these particular witnesses smaller, the script uses exact rational one- and two-node local rules at budgets one through three, and the positive mixtures at budgets four and five. The path/tree blocks are evaluated recursively with their actual diagonal and strict coefficients, not merely by assuming their predicted profile means.

All 37 rooted-tree order conditions are exact in each case. The explicit witness consists of 180 disjoint output blocks and 5,310 stages, and the strict SDIRK witness consists of 216 blocks and 6,696 stages. Their respective 2,586 and 2,656 intermediate profile averages are checked exactly. In both cases the next-bush residual is \(1669/31104000\ne0\). These are concrete examples of the improved order guarantee, not small-stage or numerically recommended tableaux.
