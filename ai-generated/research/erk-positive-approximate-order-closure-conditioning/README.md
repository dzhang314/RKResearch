# Positive sparse ERK approximate-order closure and a uniform absolute-conditioning obstruction

Status: independently peer-audited mathematical proof and exact rational replay; not a Lean formalization. This is a statement over the reals about tableaux of arbitrarily many stages and arbitrarily large coefficients. It does not rely on compactness of a fixed-stage tableau set. The uniform obstruction also transfers to arbitrary ordered fields, with one explicit rational gap computed for the two-predecessor case.

## The theorem

Fix a row cap \(k\ge1\) and an integer \(p\ge3\). For a real ERK tableau, let \(w_t=\mathbf b^\top\boldsymbol\Phi_t(A)\) denote its elementary weight, and define
\[
 \delta_p(A,\mathbf b)\coloneqq
      \max_{1\le |t|\le p}|t!\,w_t-1|,\qquad
 g\coloneqq p-1,\quad d\coloneqq p-2,\quad m\coloneqq\lfloor g/2\rfloor .
\tag{1}
\]
The following conditions are equivalent.

1. There exists a sequence of ERK tableaux with \(A,\mathbf b\ge0\), at most \(k\) nonzero entries in each row, and \(\delta_p\to0\). The stage count and coefficient sizes need not be bounded.

2. There exists a finite positive probability mixture of local probability quadratures, each supported on at most \(k\) nonnegative real nodes and exact for the uniform moments through degree \(m-1\), whose average moments are exactly uniform through degree \(d-1\), and whose average moment of degree \(d\) is *at most* the uniform moment \(1/(d+1)\).

The corresponding exact order-condition feasibility criterion uses equality in the last moment (and the output quadrature can be chosen to fail the next bush condition). The weak inequality above is the only additional possibility introduced by taking limits. We prove both directions, including the constructive sufficiency when that last moment is strictly deficient.

## 1. Approximate orders give approximate local moment constraints

Write \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\). Powers of vectors are entrywise. For a nonnegative tableau with \(\delta=\delta_p<1\), the bush condition gives
\[
 Z\coloneqq p\,\mathbf b^\top\mathbf c^g,\qquad
                  |Z-1|\le\delta,\quad Z>0.
\tag{2}
\]
At each stage with \(b_i,c_i>0\), define the local rule and its mixture weight by
\[
 Q_i(f)\coloneqq\sum_{\ell<i}\frac{a_{i\ell}}{c_i}f(c_\ell/c_i),
          \qquad
 \alpha_i\coloneqq \frac{p\,b_i c_i^g}{Z}.
\tag{3}
\]
These are probability quadratures on nonnegative nodes, of support size at most \(k\), and \(\alpha_i\ge0,\ \sum_i\alpha_i=1\). A zero-clock row of a nonnegative \(A\) is identically zero and contributes nothing to the following identities.

Write \(u_j=1/(j+1)\) for the uniform moments, and \(M_j(Q)=Q(X^j)\). For \(0\le j\le d\),
\[
 Z\sum_i\alpha_i M_j(Q_i)
        =p\,\mathbf b^\top\! C^{g-1-j}A\mathbf c^j .
\tag{4}
\]
The right side is \(p\) times an elementary weight of order \(p\), with reference value \(u_j\). Its error from that value is at most \(\delta u_j\). Hence for \(\delta\le1/2\),
\[
       \left|\sum_i\alpha_i M_j(Q_i)-u_j\right|
                        \le 4\delta u_j .
\tag{5}
\]

For \(0\le j\le m-1\), the analogous order-\(p\) squared-defect identity is
\[
 \begin{split}
 Z\sum_i\alpha_i\bigl(M_j(Q_i)-u_j\bigr)^2
   &=p\,\mathbf b^\top\!
        C^{g-2j-2}
          \left(A\mathbf c^j-u_j\mathbf c^{j+1}\right)^{\odot2}.
 \end{split}
\tag{6}
\]
The exponent is nonnegative since \(2j+2\le2m\le g\). Expanding gives three order-\(p\) elementary weights, with their reference values cancelling. After the displayed scalar multipliers their absolute error bounds sum to \(4\delta u_j^2\). The left side is nonnegative. Thus, for \(\delta\le1/2\),
\[
       \sum_i\alpha_i\bigl(M_j(Q_i)-u_j\bigr)^2
                            \le8\delta u_j^2 .
\tag{7}
\]
The case \(j=0\) holds identically. The three grade budgets in (6) are exactly \(g\) because the outer power of \(\mathbf c\) fills them; this is why the same mixture weighting works for both (5) and (7).

## 2. Necessity: a finite limiting mixture, even with escaping nodes

Suppose \(\delta_p\to0\) along the nonnegative tableaux. In each mixture (3), retain the vector of coordinates
\[
       \bigl(M_1(Q),\ldots,M_d(Q),
                    (M_1(Q)-u_1)^2,\ldots,(M_{m-1}(Q)-u_{m-1})^2\bigr).
\tag{8}
\]
There are \(d+m-1\) coordinates (the squared list is empty for \(m=1\)). The mixture can be reduced to at most \(d+m\) of its actual rules, preserving the averages of every coordinate. Indeed, any larger positively weighted set has an affine dependence; move its weights along that dependence until the first becomes zero, never changing the average or mass, and repeat. Pad with zero-weight rules to a fixed number of components.

Along a subsequence all these component weights converge, say \(\alpha_{n,\ell}\to\alpha_\ell\). Their sum is one. Write each local rule using exactly \(k\) node slots, padding with zero node weights. Extract another subsequence so that all node weights converge in \([0,1]\), and all node coordinates converge in the extended interval \([0,\infty]\) (compactify by \(x/(1+x)\)). There are only finitely many slots and components. By (5) the averaged highest moment is bounded, so there is a common finite \(B\) with
\[
       \alpha_{n,\ell}M_d(Q_{n,\ell})\le B
                                 \quad\text{for every }n,\ell .
\tag{9}
\]

**Components with \(\alpha_\ell>0\).** Their local \(d\)th moments are bounded independently, by (9). A node escaping to infinity must have node weight tending to zero. Its contribution to each moment of degree \(j<d\) tends to zero as well: if its node is \(x_n\to\infty\) and weight \(\omega_n\), then \(\omega_n x_n^j=(\omega_n x_n^d)/x_n^{d-j}\to0\). The limiting finite nodes therefore carry total mass one and form a probability rule \(Q_\ell\) with support size at most \(k\). All its moments of degree \(j<d\) are the limits of the corresponding moments of \(Q_{n,\ell}\). The \(d\)th moment may lose a nonnegative amount at infinity. Since every summand in (7) is nonnegative and \(\alpha_\ell>0\), its low moment defects tend to zero. The low indices \(j\le m-1\) are strictly less than \(d\), so each surviving rule is uniform-exact through degree \(m-1\).

**Components with \(\alpha_\ell=0\).** Their contributions to every moment \(j<d\) vanish, even if their nodes are unbounded. For any \(L>0\), split the nodes at \(L\); (9) gives
\[
 0\le\alpha_{n,\ell}M_j(Q_{n,\ell})
       \le\alpha_{n,\ell} L^j+B/L^{d-j}.
\tag{10}
\]
Let \(n\to\infty\), then \(L\to\infty\). Their \(d\)th contributions are merely nonnegative, which is sufficient.

Thus the finite mixture of the surviving \(Q_\ell\) with weights \(\alpha_\ell>0\) has exactly the limiting uniform moments through degree \(d-1\), by (5), and a \(d\)th moment at most \(u_d\), by nonnegativity and (9). The low square constraints show that each component is exactly low-degree uniform. This proves necessity without assuming that the coefficients, node positions or number of stages remain bounded.

## 3. Sufficiency in the local polynomial model

Conversely let a finite mixture as in condition 2 be given. Write its averaged moments as \(\mu_j\). For \(L\) sufficiently large, \(L^d>\max(u_d,\mu_d)\), add the single-node probability rule at \(X=L\) with mixture probability
\[
           \theta_L\coloneqq
                     \frac{u_d-\mu_d}{L^d-\mu_d}.
\tag{11}
\]
Multiply all original mixture probabilities by \(1-\theta_L\). The result is again a finite positive mixture of at-most-\(k\)-node rules, since \(k\ge1\). It matches the top moment exactly, and \(\theta_L=O(L^{-d})\). We now check every required product of moments, not just the separate moment equations.

Consider a monomial
\[
              \prod_{\nu=1}^r M_{j_\nu}(Q),\qquad
                     \sum_{\nu=1}^r(j_\nu+1)\le g=d+1 .
\tag{12}
\]
Its target value is the corresponding product of \(u_{j_\nu}\). The empty product is harmless. If some \(j_\nu=d\), (12) forces \(r=1\), so (11) repairs precisely that monomial. Otherwise all indices are \(<d\). Among them at most one can be \(\ge m\), since two such factors would have total grade at least \(2m+2>g\). In the original mixture every low factor is individually exact, and the one possible high factor is exact in average. Thus the original mixture has the correct expected value of this product. The added rule contributes
\[
                         \theta_L L^{\sum_\nu j_\nu}.
\]
For one factor with \(j<d\) this tends to zero. For \(r\ge2\), the exponent sum is at most \(d+1-r\le d-1\), so it also tends to zero. Multiplication of the original mixture by \(1-\theta_L\) has vanishing effect. Therefore every product in (12) has the exact reference value in the limit. There is no assumption that the added rule is low-exact; its rare weight is what makes its lower-grade products harmless.

## 4. Realizing the local mixtures by actual stages

It is essential to separate the approximate local mixture at the final grade from the predecessor construction. The latter can be carried out **exactly**, using only the original mixture.

For a prescribed clock \(x\ge0\), the reference stage profile of a tree \(t\) is
\[
                  \phi_t(x)=\frac{|t|}{t!}x^{|t|-1}.
\tag{13}
\]
For every lower grade budget \(0\le h\le g-1\), the original mixture is individually exact in the low degrees required for \(h\), and its average is exact through degree \(h-1\le g-2=d-1\). We claim that for every such \(h,x\), there is a finite positive mixture of actual stages of clock exactly \(x\) whose averaged stage-profile vectors through grade \(h\) equal (13).

At grade zero a stage of clock \(x>0\) needs only one prior origin stage, with coefficient \(x\), and for \(x=0\) the origin suffices. Induct on \(h\). For a local rule \(Q\) with weights \(\omega_\ell\) and nodes \(\xi_\ell\), choose strict predecessor clocks \(x\xi_\ell\) and the coefficients \(x\omega_\ell\). At each predecessor slot, use its independently selected finite mixture of exact profiles through grade \(h-1\). Concatenate the required smaller tableaux before appending the new stage. Its clock is exactly \(x\) because the local rule has mass one. Each choice uses at most \(k\) predecessors.

For a tree of grade at most \(h\), expand its product of extensions at the appended row. If a summand uses the same predecessor slot repeatedly, combine its factors by rooted sum before applying the inductive expectation; the combined grade is at most \(h-1\), since at least one edge was used to reach that slot. Consequently averaging the predecessor selections for a fixed local rule makes each child profile evaluate to its exact polynomial at the specified predecessor clock. If \(u\) runs over the root's children, the remaining product is
\[
         \prod_u \frac{|u|}{u!}\, x^{|u|}
                             M_{|u|-1}(Q).
\tag{14}
\]
The total weighted grade of the moment product is the tree grade. The low-exact/high-average argument of §3, now with indices at most \(h-1<d\) and the original mixture, makes (14) exactly equal to (13) in average. The rooted-sum step is what justifies replacing repeated nonlinear uses of a predecessor by its mixture; this is not substitution of a mean into a nonlinear expression. This proves the exact predecessor claim, including arbitrarily large but finite clocks.

Finally, for grade \(h=g\) use the modified local mixture (11) at the new row, but use the just-constructed **exact** grade-\((g-1)\) predecessor mixtures at its specified clocks. In particular the rare node at \(L\) is implemented by an ordinary earlier-stage mixture at clock \(Lx\), with no limiting or approximation assumption at that predecessor. The stage clock remains exactly \(x\) and its averaged profile is precisely (14) for the modified local mixture. By §3 it converges to (13) for every tree through grade \(g\).

Choose a positive output quadrature on \([0,1]\) exact through degree \(p-1\), for instance a Gaussian rule. At each of its nodes use the preceding finite approximate grade-\(g\) stage mixture, concatenate the tableaux, and give its components the corresponding product output weights. All coefficients are nonnegative, every row has at most \(k\) nonzero predecessors, and for every tree of order at most \(p\) its resulting elementary weight converges to the output integral of (13), namely \(1/t!\). This proves sufficiency.

For illustration, take \(p=4,k=1\). The original mixture consisting only of the one-node rule at \(1/2\) matches the mean, but has \(\mu_2=1/4<1/3\). The added rule at \(L\) has weight \(1/[3(4L^2-1)]\). For each desired output clock \(x>0\), its two stage-profile components can be implemented by a row-one chain with predecessor clock \(\xi x\), predecessor's predecessor clock \(\xi x/2\), and an origin; use \(\xi=1/2\) or \(L\). Simpson output nodes and weights are enough to integrate degree three. Exactly two of the eight order-at-most-four residuals are nonzero, both involving the first local moment. Their common value is
\[
        2\theta_L(L-1/2)=\frac1{3(2L+1)} .
\tag{15}
\]
All other weights are exact. This simple finite family exhibits the escape mechanism (without claiming exact-order-four impossibility at this cap).

## 5. Strict local dual inequalities give a uniform conditioning gap

Suppose a polynomial \(F(X)\) of degree at most \(d\) has uniform integral zero, has nonnegative coefficient of \(X^d\), and satisfies
\[
                       Q(F)>0
\tag{16}
\]
for every positive \(k\)-node-or-fewer probability quadrature on nonnegative nodes, exact through degree \(m-1\). Then there is a constant \(\varepsilon_{k,p}>0\) such that \(\delta_p\ge\varepsilon_{k,p}\) for **all** positive ERK tableaux with that cap, regardless of their stage count or coefficient size. Otherwise the theorem would yield a finite limiting mixture of these local rules. Its expectation of \(F\) is strictly positive by (16) but at most zero because the lower moments are exact and the only potentially deficient highest moment has a nonnegative coefficient.

The previously established strict relative Legendre norm inequalities have exactly this form: each \(r_j=Q(G_j^2)/h_j\) is the expectation of a fixed polynomial in \(X\), with positive leading coefficient. For completeness there is a simple dual for the general quasi-Gaussian upper bound as well. If a positive at-most-\(k\)-node rule (\(k\ge2\)) is exact through degree \(2k-2\), its terminal Jacobi variance is fixed at \(B=\beta_{k-1}\). On its support,
\[
 G_k=sG_{k-1},\qquad
 G_{k+1}=(s^2-\beta_k)G_{k-1}+sB G_{k-2}.
\]
Taking squared norms gives \(r_{k+1}\ge (B/\beta_{k+1})r_k\). Since the uniform Legendre ratios strictly decrease, the local expectation
\[
       r_{k+1}-\frac{B}{\beta_{k+1}}r_k
                            +\frac{B}{\beta_{k+1}}-1
\]
is strictly positive and has uniform reference value zero. Its polynomial degree is \(2k+2\) and its leading coefficient is positive. This is paid at \(p=8\) when \(k=2\), and at \(p=4k-1\) for every \(k\ge3\). For \(k=1,p=5\), a one-node rule exact through degree one must be at \(1/2\), so \(F(X)=1/3-X^2\) supplies the strict dual, with degree below \(d=3\).

Thus the already established positive exact-order exclusions also exclude arbitrarily close positive approximate orders. The following are the strongest caps from these duals:
\[
\begin{array}{c|l}
k&\text{order with a uniform positive residual gap}\\\hline
1&5\\
2&8\\
3&11\\
4&14\\
5,6,7&4k-2\\
8,9,10,11,12&4k-4\\
k\ge13&4k-1.
\end{array}
\tag{17}
\]
Higher orders include these lower order conditions, so the same obstruction applies there.

There is a useful consequence for intrinsically signed coefficients. For an exact real ERK tableau of order at least \(p\), define its absolute elementary-weight factor
\[
       \chi_t\coloneqq
                  t!\,|\mathbf b|^\top\boldsymbol\Phi_t(|A|),
       \qquad 1\le|t|\le p .
\tag{18}
\]
Absolute values are entrywise. This is the sum of the magnitudes of the original elementary-weight monomial contributions, normalized by the exact weight, so \(\chi_t\ge1\). The nonnegative tableau \((|A|,|\mathbf b|)\) has the same row cap and order residual \(\max_{|t|\le p}(\chi_t-1)\). At each excluded positive order in (17), every exact (possibly signed) ERK of that row cap therefore satisfies
\[
                     \max_{|t|\le p}\chi_t\ge1+\varepsilon_{k,p}.
\tag{19}
\]
Equivalently, the full absolute monomial first-order relative coefficient-perturbation majorant, \(|t|\chi_t\), cannot approach its ideal value \(|t|\) simultaneously on all the order conditions. This is an absolute-monomial majorant statement, **not** a claim about a signed Jacobian or realized roundoff error. It is uniform even when the number of stages and tableau entries diverge.

The obstruction in (19) also holds over any ordered field, with a sufficiently small positive *rational* constant. Indeed the contradiction in §2 and (16) rules out sequences of finite reduced mixtures satisfying just (5),(7) as \(\delta\to0\), so some positive rational tolerance rules them out over the reals. The conditions with at most \(d+m\) mixture components and \(k\) node slots each are a fixed finite system of rational polynomial inequalities in weights and nodes. Its unsatisfiability transfers to every real closed field by the real-closed-field transfer principle, and hence to every ordered field by passing to a real closure. The finite affine-dependence mixture reduction and the derivation of (5),(7) use only ordered-field operations. This transfers the uniform obstruction, without a sequential compactness claim in a non-Archimedean field.

## 6. A route to explicit gap certificates

The existence of the uniform gap also has a local penalty formulation. Suppose a dual \(F(X)=\sum_j f_j X^j\) as in (16) has positive leading coefficient and degree strictly greater than \(m-1\), as do the Legendre norm duals. Then there exist constants \(K,\eta>0\) such that every positive at-most-\(k\)-node probability rule on nonnegative nodes, without assuming any exact lower moments, satisfies
\[
       Q(F)+K\sum_{j=1}^{m-1}(M_j(Q)-u_j)^2\ge\eta .
\tag{20}
\]
Indeed, if no such constants exist, choose \(K=n\) and a rule making the left side \(<1/n\). Positive leading coefficient implies \(F(X)\ge cX^{\deg F}-C\) for constants \(c>0,C\), so the local highest moment is bounded and all squared low defects tend to zero. The same finite-node subsequence argument as in §2 gives an exact-low limiting rule. Lower-degree moments converge and the positive leading term can only lose mass, so its \(Q(F)\) is at most the limit inferior of the sequence. That limit inferior is \(\le0\), contradicting (16). Thus (20) holds for some positive constants, and they can be chosen rational.

Any explicit verified \(K,\eta\) in (20) gives a numerical lower bound on the order defect, by averaging (20) and using (5),(7):
\[
 \delta_p\ge
 \min\left(\frac12,\ 
   \frac{\eta}{4\sum_{j=1}^{\deg F}|f_j|/(j+1)
                  +8K\sum_{j=1}^{m-1}1/(j+1)^2}\right).
\tag{21}
\]
This provides a finite polynomial-certificate route to numerical conditioning gaps; the present theorem asserts their positivity, not computed optimal constants.

### One explicit numerical gap: \(k=2,\ p=8\)

The general existence result above does not specify the best possible constant. Here is a conservative exact lower bound in the first nontrivial signed-row case:
\[
             \delta_8\ \ge\ \frac{27}{271330250}
                      \ >\ 9.95\cdot10^{-8}
\tag{22}
\]
for every nonnegative ERK with row cap two. Hence the same bound holds for the excess absolute monomial factor of any exact signed order-eight method of this cap.

Use the quasi-Gaussian dual for \(k=2\), written out with \(Y=X-1/2\):
\[
 F(Y)=2800Y^6-\frac{3220}{3}Y^4+\frac{917}{9}Y^2-\frac{143}{108}.
\tag{23}
\]
Its uniform integral is zero. The polynomial \(F+2\), in the variable \(Y^2\ge0\), has positive power coefficients after shifting by \(1/4\) and positive cubic Bernstein coefficients on each of \([0,1/8]\), \([1/8,3/16]\), \([3/16,1/4]\). The companion exact script checks these elementary rational signs; thus \(F\ge-2\) on the entire real line.

Call a local rule good if both defects \(e_j=M_j-u_j\), \(j=1,2\), have magnitude at most \(1/400\). For such a rule put
\[
 \mu=e_1,\qquad w=e_2-e_1,\qquad
 v=Q((Y-\mu)^2)=1/12+w-\mu^2 .
\tag{24}
\]
Then \(v>0\), \(v<1/11\), \(|\mu|\le1/400\), \(|w|\le1/200\). On its at-most-two-node support the orthogonal functions \(1,P_1=Y-\mu\) form a basis, with \(\|P_1\|_Q^2=v\). Multiplication by \(Y\) gives \(YP_1=sP_1+v\) for a scalar \(s\). Setting \(r=\mu+s\) yields
\[
 \begin{aligned}
 G_2&=rP_1+w,\\
 G_3&=(r^2-\mu r+w-1/15)P_1
                         +vr+(w-1/15)\mu .
 \end{aligned}
\]
The norm expression for (23) is
\(2800Q(G_3^2)-(700/3)Q(G_2^2)+8/27\). In its expansion retain the first squared term and the constants/cross terms to obtain
\[
\begin{split}
 Q(F)\ \ge{}&
 2800v(r^2-\mu r+w-1/15)^2
 +2800v(v-1/12)r^2\\
 &+5600vr(w-1/15)\mu-\frac{700}{3}w^2+\frac8{27}.
\end{split}
\tag{25}
\]
If \(|r|\le1/3\), simply discard the first square and use
\(|v-1/12|\le801/160000\) and \(|w-1/15|\le43/600\).
The lower bound in (25) minus \(1/10\) is at least
\[
 \frac8{27}-\frac1{10}
 -\frac{2800}{99}\frac{801}{160000}
 -\frac{5600}{33}\frac{43}{600}\frac1{400}
 -\frac{700}{120000}
 =\frac{1097}{59400}>0.
\]
If \(|r|\ge1/3\), the first parenthesis in (25) is at least \(r^2/3\), since
\(1-3/400-9(43/600)>1/3\). Thus its squared term is at least \(2800vr^2/81\), which dominates both potentially negative \(r\)-dependent terms: their absolute coefficients of \(vr^2\) sum to at most
\(2800(801/160000)+16800(43/600)/400<2800/81\).
The remaining constant is greater than \(1/10\). Consequently every good rule has \(Q(F)\ge1/10\), uniformly even for unbounded nodes.

By (7), the total probability of the other rules is at most
\(400^2\cdot8\delta(1/4+1/9)=(4160000/9)\delta\).
With the pointwise bound \(F\ge-2\), the mixture expectation is therefore at least
\(1/10-(21/10)(4160000/9)\delta\).
On the other hand (5), centered to \(Y\), bounds its expectation above by
\[
 4\delta\left(2800\int_0^1(X+1/2)^6\,dX
       +\frac{3220}{3}\int_0^1(X+1/2)^4\,dX
       +\frac{917}{9}\int_0^1(X+1/2)^2\,dX\right)
       =4\delta\frac{925025}{108}.
\]
Combining gives (22) for \(\delta\le1/2\); larger defects already satisfy it. All inequalities are rational and valid over any ordered field. This is one explicit bound, not an optimization of the gap.

## 7. A simpler exact observation about chain cancellation

There is also an elementary qualitative statement, which does not need a local polynomial dual. For an exact real ERK of order at least \(p\), suppose the absolute factors (18) equal one on every chain tree through order \(p\). Then a nonnegative tableau with the same order conditions and no larger row cap can be obtained just by deleting some entries.

To see this, draw the directed predecessor edges \(i\to j\) for nonzero \(a_{ij}\) and mark the output stages with nonzero \(b_i\). Let the distance of a stage be the least number of edges from a marked output stage to it, or infinity if there is no path. The order-one chain implies \(b_i\ge0\). Equality of the absolute and ordinary elementary weights of every chain means that each nonzero path product of length at most \(p-1\), including its output factor, is positive. For any nonzero edge whose parent stage has distance at most \(p-2\), a shortest path to the parent and that path extended by the edge are both such positive products. Their quotient shows that the edge coefficient is positive. Delete all edges whose parent has distance \(p-1\) or larger. No monomial contribution to a tree of order at most \(p\) can use such an edge, because its root-to-edge path would already require at least \(p\) edges. Thus all these tree weights remain unchanged and every remaining entry is nonnegative. Conversely, if the observable edges through this depth and the output weights are nonnegative, all tree monomials through order \(p\) are nonnegative.

The same qualitative conclusion holds even for the actual signed first derivative of the chain weights, not just their absolute monomial factors. For the chain elementary weight \(f_n=\mathbf b^\top\! A^{n-1}\mathbf1\), define its componentwise relative first-order condition number
\[
 \kappa_n\coloneqq n!\left(\sum_i|b_i\,\partial_{b_i}f_n|
                        +\sum_{i>j}|a_{ij}\,\partial_{a_{ij}}f_n|\right)
                       \qquad(1\le n\le p).
\tag{26}
\]
Homogeneity and the exact chain equation give \(\kappa_n\ge n\); equality is equivalent to every signed summand inside its absolute values being nonnegative. Suppose equality holds for all \(n\le p\). For \(n=1\) this forces \(b_i\ge0\). Induct on the shortest output distance of an edge's parent stage \(i\). At distance \(d\le p-2\), take \(n=d+2\). Differentiating the chain polynomial gives
\[
 a_{ij}\,\partial_{a_{ij}} f_{d+2}
   =a_{ij}\sum_{\ell=0}^{d}
                (\mathbf b^\top\! A^\ell)_i
                      (A^{d-\ell}\mathbf1)_j
   =a_{ij}(\mathbf b^\top\! A^d)_i .
\tag{27}
\]
All terms with \(\ell<d\) vanish structurally because no shorter path reaches \(i\). The last prefix sum is strictly positive: every length-\(d\) path uses only edges whose parents have smaller distance, already nonnegative by induction, and there is at least one nonzero shortest path. Equality in (26) forces \(a_{ij}>0\) whenever that edge is nonzero. The same deletion of deeper edges therefore yields a nonnegative tableau with the original order conditions.

Thus above a positive exact-order ceiling, some chain monomial cancellation is already necessary and some actual signed chain condition number satisfies \(\kappa_n>n\). The stronger *uniform* gap (19) uses all rooted-tree absolute monomial factors and the approximate-order closure theorem; it does not assert a uniform gap for chains or for the signed Jacobian condition numbers alone.

## 8. Quantitative comparison with the signed chain Jacobian

There is also a useful relation when the absolute row-sum norm of \(A\) is bounded. Define
\[
 S\coloneqq\max(1,\max_i\sum_j|a_{ij}|),\qquad
 \eta\coloneqq\max_{1\le n\le p}(\kappa_n-n).
\tag{28}
\]
For any exact real ERK tableau (without a row cap assumption in this comparison),
\[
      \max_{|t|\le p}(\chi_t-1)
                  \le 2p!\,p\,(4S)^{p-1}\eta .
\tag{29}
\]
This relates signed relative first derivatives of just the chains to the absolute monomial factors of every tree of the paid orders.

Here is a direct path-counting proof. Call a path bad if any of its coefficients, including its output weight, is negative; paths with a zero coefficient contribute no mass. Let \(E_\ell\) be the sum of absolute products of all bad length-\(\ell\) paths from output stages, and let \(P_\ell(i)\) be the total weight of the remaining (positive) length-\(\ell\) paths ending at stage \(i\). Let \(B_\ell(i)\) denote the absolute bad mass ending there, so \(\sum_iB_\ell(i)=E_\ell\). Define
\[
 C_\ell\coloneqq\sum_{i,j:\ a_{ij}<0}|a_{ij}|\,P_\ell(i).
\tag{30}
\]
This is the bad mass first acquired by a negative edge after a positive prefix. Path decomposition gives \(C_\ell\le E_{\ell+1}\) and \(E_{\ell+1}\le S E_\ell+C_\ell\). At length zero, \(\kappa_1-1=2E_0\), hence \(E_0\le\eta/2\).

By homogeneity and exactness, the sum of the negative parts of all signed relative derivative contributions to \(f_n\) is \((\kappa_n-n)/(2n!)\le\eta/2\). For \(0\le\ell\le p-2\), differentiate \(f_{\ell+2}\). For a negative edge, the term with prefix length \(\ell\) is \(-|a_{ij}|P_\ell(i)\) plus a remainder of magnitude at most \(|a_{ij}|B_\ell(i)\). Every term with shorter prefix length \(r<\ell\) has magnitude at most
\[
         |a_{ij}|(P_r(i)+B_r(i))\,S^{\ell-r},
\]
because \(|(A^{\ell-r}\mathbf1)_j|\le S^{\ell-r}\). Summing over negative edges and using the bound on the negative derivative parts gives
\[
 C_\ell\le\frac{\eta}{2}+S E_\ell
          +\sum_{r<\ell}S^{\ell-r}(C_r+S E_r).
\tag{31}
\]
No cancellation of prefixes has been presumed absent; it is absorbed in \(B_r(i)\).

Put \(D_\ell=E_\ell/S^\ell\). Combining the two path inequalities with (31) and \(C_r\le E_{r+1}\) yields
\[
 D_{\ell+1}\le\frac{\eta}{2}+2D_\ell+
                           \sum_{r<\ell}(D_{r+1}+D_r).
\]
Induction gives \(D_\ell\le4^\ell\eta\): the right side under the previous bounds is at most \(\eta[\,1/2+2\cdot4^\ell+5(4^\ell-1)/3\,]\le4^{\ell+1}\eta\). Thus \(E_\ell\le(4S)^\ell\eta\) for all \(\ell\le p-1\).

For a tree of order \(n\le p\), each negative monomial contribution to its elementary weight has some bad root-to-vertex path, possibly the length-zero root path when its output coefficient is negative. Fix a vertex of depth \(\ell\). Summing absolute contributions with a bad path to this vertex gives at most \(E_\ell S^{n-1-\ell}\): after fixing the stage labels on that path, sum all remaining branch edges, with each row's absolute sum at most \(S\). Taking the union bound over the \(n\) vertices gives total negative monomial mass at most \(n(4S)^{n-1}\eta\). The difference between absolute and ordinary elementary weights is twice this negative mass, and \(t!\le n!\). This proves (29).

Consequently, at any positive-order exclusion from (17), every exact signed ERK of that row cap satisfies the quantitative tradeoff
\[
                    \eta S^{p-1}
                       \ge\frac{\varepsilon_{k,p}}{2p!\,p\,4^{p-1}}.
\tag{32}
\]
For fixed \(S\) this is a uniform gap in the actual signed chain Jacobian; as \(S\to\infty\) it is only a tradeoff, not a uniform gap in \(\eta\) alone. The exponent and constants are not asserted optimal.

The companion exact replay `verify.js` constructs the thirteen-stage illustrative family of §4 and verifies all eight tree weights for five rational values of \(L\). It also verifies the rational polynomial and inequality certificate in §6 for (22), without any numerical solver.
