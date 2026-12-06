# Canonical nonlinear relative coefficient sensitivity

Principal local-error coefficients describe the error of a tableau with exact coefficients. A different question is how sensitive its order conditions are to small relative changes in the stored coefficients. The earlier stability-polynomial sensitivities measure this on chains only. The following extension includes all rooted trees and retains the same sharp growth rates near an impossible \(p\)-stage order-\(p\) tableau.

For an ordinary ERK tableau multiply each entry of \(A,\mathbf b\) by \(1+u_e\), with independent formal variables indexed by the tableau entries, and write
\[
 r_t(\mathbf u)\coloneqq t!\,\mathbf b(\mathbf u)^T
                   \boldsymbol\Phi_t(A(\mathbf u))-1 .
\]
For a positive integer tree budget \(q\), define the aggregate first relative coefficient sensitivity
\[
 \mathcal C_q\coloneqq\max\left(1,\ 
       \max_{|t|\le q}\sum_e |[u_e]\,r_t(\mathbf u)|\right).
 \tag{1}
\]
Unlike the scalar stability-polynomial coefficient sensitivity \(H_1\), this sees the nonlinear order conditions. The factorial normalization is exactly that of the order residuals already used in the research; no relative division by a possibly zero residual is required.

**Results.**
1. The canonical minimum-stage realization of an entire elementary-weight series minimizes \(\mathcal C_q\), indeed all aggregate relative perturbation coefficient sums of every rooted-tree weight. Sign-coherent stage duplication leaves (1) unchanged.
2. Formula (1), apart from its clamp, is exactly the induced maximum-norm Jacobian norm of the vector of factorial-relative order residuals through \(q\). It is at least \(p\) on any exact order-\(p\) tableau with \(q\ge p\).
3. For \(p\)-stage ordinary ERK approaching order \(p\), and every fixed \(q\ge p\), the sharp growth exponent of (1) is the same as that of \(H_1\): \(p-5\) for \(p\ge6\), and one for \(p=5\). The same sharp simultaneous coefficient-cap envelopes and odd-order trade-off previously proved for \(M,H_1\) hold for \(M,\mathcal C_q\).
4. There are minimal exact order-four tableaux with the same entire stability polynomial, the same first relative scalar derivative profile, and the same principal grade-five coefficients, but unbounded \(\mathcal C_4\). Thus (1) captures a genuine additional source of coefficient sensitivity, even on a fixed exact order class.

5. With no stage cap, the infimum of this condition number over exact order-\(p\) methods is \(p\), attained asymptotically by exact rational Euler extrapolation. A spine-only variant has the same sharp growth results with a much smaller tree inventory.

This is a worst-case coefficient perturbation measure, not a probability model for binary rounding or a universal finite-step actual-error bound.

## 1. Every tree perturbation profile has a canonical minimum

For a tree of order \(n\), define
\[
 D_{t,k}\coloneqq\sum_{|\alpha|=k}
       \left|[\mathbf u^\alpha]\,t!\,\mathbf b(\mathbf u)^T
                    \boldsymbol\Phi_t(A(\mathbf u))\right|,
 \qquad 0\le k\le n .
 \tag{2}
\]
The multi-index \(\alpha\) allows repeated variables: the same tableau entry may appear on multiple tree edges. This is an important difference from the scalar chain polynomial, which is multiaffine in the perturbation variables.

Let \(P\) be a stage-membership matrix in the canonical merging operation, with \(AP=P\bar A,\ \bar{\mathbf b}^T=\mathbf b^TP,\ P\mathbf1=\mathbf1\). Give every original edge and output weight the common relative perturbation variable of its quotient coefficient (including zero aggregate coefficients). As in the [canonical scalar conditioning theorem](../erk-canonical-conditioning-polynomials), the quotient identities remain exact after grouping variables. Moreover \(P(v\odot w)=(Pv)\odot(Pw)\) because each row contains exactly one 1. The tree recursion therefore gives
\[
 \boldsymbol\Phi_t(A(\mathbf u_{\rm grouped}))
    =P\boldsymbol\Phi_t(\bar A(\mathbf v))
\]
for every tree and the grouped output polynomials coincide. Substitution groups monomials of the same total perturbation degree, including repeated variables. By the triangle inequality in each grouped coefficient,
\(\bar D_{t,k}\le D_{t,k}\).
Deleting a stage with no nonzero dependency path to a nonzero output weight leaves every polynomial exactly unchanged: any nonzero tree-assignment term using that stage would contain such a path along the unique ancestors from the corresponding tree vertex to the root. The same canonical reduction and uniqueness theorem as before thus proves the simultaneous componentwise minimum for every \(t,k\). In particular it proves the minimum of (1).

The highest-degree coefficient sum has a direct interpretation:
\[
 D_{t,n}=t!\,|\mathbf b|^T\boldsymbol\Phi_t(|A|),\qquad
 D_{t,k}\le\binom nk D_{t,n}.
 \tag{3}
\]
Indeed a stage assignment to the tree vertices contributes a product of exactly \(n\) tableau coefficients (one output weight, \(n-1\) edges). Selecting every perturbation factor gives a monomial whose coefficient multiplicities specify that same product. Different assignments contributing the same monomial have identical signs, so no cancellation is lost on taking absolute values of the full-degree coefficients. Selecting only \(k\) factors gives \(\binom nk\) choices by occurrences; the triangle inequality proves the partial-degree bound. Thus (3) is the nonlinear counterpart of the absolute output path polynomial.

## 2. Duplication invariance at first and full degree, but not all degrees

Duplicate every stage \(m\) times, assigning each original coefficient and output weight divided by \(m\) to every appropriate clone entry, as in the scalar duplication construction. A nonzero stage assignment to a tree of order \(n\) has \(m^n\) lifts, each with coefficient product divided by \(m^n\). In the first derivative, select a single coefficient **occurrence**: an output weight fixes one tree vertex's clone, and an edge fixes its two endpoint vertices' clones. (The selected tree vertices are distinct even when other tree vertices repeat their stage indices.) There are respectively \(m^{n-1}\) or \(m^{n-2}\) free clone assignments. Signed summation over all original assignments and selected occurrences therefore divides every corresponding individual relative output-weight derivative by \(m\), or edge derivative by \(m^2\). There are \(m\) or \(m^2\) such clone entries, respectively. Thus \(D_{t,1}\) is exactly invariant. Equation (3) is invariant as well by counting all \(m^n\) lifts. This proves invariance of (1).

One must not extend the scalar intermediate-degree invariance automatically. Here different selected occurrences of a repeated edge may share tree vertices in different ways. A direct example is
\[
 A=\begin{pmatrix}0&0&0\\2&0&0\\-2&1&0\end{pmatrix},
 \qquad\mathbf b^T=(1,-1,1).
\]
For the order-four tree with Butcher weight vector \(\mathbf c\odot A\mathbf c\), the unnormalized elementary-weight perturbation coefficient sums across degrees \(0,1,2,3,4\) are
\[
                (2,8,16,16,6).
\]
After sign-coherent two-fold duplication they become
\((2,8,18,18,6)\).
Both are multiplied by the same tree factorial 8 to obtain (2). The direct polynomial replay verifies these values and the grouped identity. The duplication can reveal cancellation previously hidden by repeated variables at intermediate degrees, even though the unperturbed method, first relative aggregate and absolute full-degree tree weights are unchanged.

## 3. Exact infinitesimal interpretation and basic scale

On real tableaux, the first-order variation of the vector \((r_t)_{|t|\le q}\) under \(|u_e|\le\varepsilon\) has largest maximum norm exactly
\[
                       \varepsilon\max_{|t|\le q}D_{t,1}.
\]
This follows by the triangle inequality for each row of the Jacobian and choosing all variable signs to align the derivatives in a maximal row. In particular the maximum is attained in that linearized problem; it is not only a perturbation upper bound. For finite perturbations its coordinate \(r_t\) changes by at most \(\sum_{k=1}^{|t|}\varepsilon^k D_{t,k}\), a rigorous polynomial bound with no claim of generic sign attainability.

Setting every relative perturbation equal to \(u\) multiplies the unperturbed elementary weight by \((1+u)^n\), from the \(n\) coefficient factors. Hence
\[
 \sum_e [u_e]r_t(\mathbf u)=n(1+r_t(\mathbf0)),
 \qquad D_{t,1}\ge n|1+r_t(\mathbf0)|.
 \tag{4}
\]
On an exact order-\(p\) tableau, this gives \(\mathcal C_q\ge p\) for \(q\ge p\). When the tableau is entrywise nonnegative every perturbation coefficient has nonnegative sign, and all \(D_{t,k}=\binom nk(1+r_t(\mathbf0))\). No existence of a nonnegative order-\(p\) method for every order is asserted.

The quantity measures worst-case coefficient storage perturbations in the relative model; finite precision may have correlated or smaller errors, and stage-operation rounding is a separate problem. The clamp at one is retained for degenerate zero tableaux and consistency with the earlier cap definitions.

## 4. Sharp near-order rates, including simultaneous coefficient bounds

Fix \(p\ge5\) and a tree budget \(q\ge p\), both finite and fixed. For a \(p\)-stage ordinary ERK tableau the stability polynomial's degree is at most \(p\). Every first relative coefficient of this polynomial is a first derivative of a chain elementary weight, multiplied by its corresponding power of \(z\). The chain's factorial is at least one and its derivative absolute value is bounded by its aggregate sum. Thus
\[
                               H_1\le\mathcal C_q .
 \tag{5}
\]
The all-order sharp first-derivative theorem supplies
\[
 \mathcal C_q\,\delta_{\rm sp}^{p-5}\ge K_p>0\quad(p\ge6),
 \qquad \mathcal C_q\,\delta_{\rm sp}\ge K_5>0\quad(p=5).
 \tag{6}
\]
The same inequalities hold over ordered fields by the prior theorem, since (5) is algebraic. We now prove that the lower exponents in (6) are attained also for these *nonlinear* sensitivities, on the existing rational near-order families.

### 4.1. The derivative factorization through tree weights and stumps

For an edge occurrence in a rooted tree, regard the extension \(A\boldsymbol\Phi_u\) of its child subtree \(u\) as one input to the remaining tree, a linear stump with row \(\ell\) after taking the output. Relative perturbation of the entry \(a_{ij}\) at this one occurrence contributes
\[
                       a_{ij}\,\ell_i\,(\boldsymbol\Phi_u)_j
 \tag{7}
\]
to the derivative of the elementary weight. All edge occurrences contribute, and those involving the same tableau entry are added with their signs before taking an absolute value. This is just the product rule for the recursion; in particular repeated child subtrees have their correct occurrence multiplicities. The relative derivative of weight \(b_i\) is \(b_i(\boldsymbol\Phi_t)_i\).

Consider the ordinary tableaux obtained from the previously constructed lifted Newton algebra by
\[
 A=T\widehat A T^{-1},\qquad \mathbf b^T=\widehat{\mathbf b}^T T^{-1},
\]
where \(T\) evaluates the local Newton polynomials at the distinct physical nodes. Its entries, the lifted coefficients \(\widehat A,\widehat{\mathbf b}\), and all lifted multiplication structure constants stay bounded along each family. For every fixed tree budget \(q\), all lifted forward weights are consequently bounded by recursion, and multiplying by \(T\) gives bounded physical \(\boldsymbol\Phi_t\). The linear operators of any stump are extensions and multiplications by fixed tree weights. Transporting each of these to the lifted algebra gives bounded operators; the physical output row on that stump is a bounded lifted row followed by \(T^{-1}\). This applies to the unperturbed factors in (7); no assumption that relative coefficient perturbations preserve the lifted algebra or its simplifying equations is made.

Write \(\nu_i=\max_j|(T^{-1})_{ji}|\). Thus every backward row component in (7) is \(O_{p,q}(\nu_i)\), while the forward factor is bounded. Including the output-weight derivatives and summing the finitely many occurrences and entries gives
\[
             \mathcal C_q=O_{p,q}\left(
                  \max(1,\max_i\nu_i,\max_{i>j}|a_{ij}|\nu_i)
                              \right).
 \tag{8}
\]
This elementary factorization explains why branching does not add another inverse pole to a *first* relative perturbation.

### 4.2. Apply the existing uniform and slow-split constructions

The all-order [two-singleton cross-cancellation family](../erk-near-order-first-derivative-sharp) has regular head and tail lengths \(h,N\ge2\) with \(h+N=p-2\), separated uniformly at scale \(t>0\). The inverse column poles \(\nu_i\) are at most \(h-1,N-1\) respectively for those endpoint blocks and zero for singletons. Within either endpoint block the entries of \(A\) remain bounded (strict lower triangularity under the scaled Newton basis). Head-to-singleton entries have poles at most \(h-1\), singleton-to-tail entries bounded, and head-to-tail entries have pole at most \(h-2\) by the exact cancellation of the highest cross entry. Equation (8) therefore gives the pole
\[
      \mathcal C_q=O_{p,q}(t^{-\max(h-1,N-1,h+N-3)})
                  =O_{p,q}(t^{-(p-5)}).
\]
Its full order residual through \(p\) is \(\Theta(t)\). This proves the sharp cap envelope \(\inf_{\mathcal C_q\le B}\delta_{\rm full}=\Theta_{p,q}(B^{-1/(p-5)})\) for \(p\ge6\), and the same for the spine residual. It also attains both individual best coefficient and nonlinear sensitivity exponents for even \(p\), since the blocks can be equally sized.

For the previously constructed balanced odd-order family \(p=2r+1\), take its parameter \(t\), with full residual \(\Theta(t^2)\) and coefficient cap \(M=O(t^{-(p-4)})\). Its inverse Newton matrix columns have the same worst pole \(p-4\), including both slow-node blocks. Equation (8) immediately gives \(\mathcal C_q=O_{p,q}(t^{-2(p-4)})=O_{p,q}(\delta_{\rm full}^{-(p-4)})\). At \(p=5\) this matches (6) and the optimal coefficient exponent. For odd \(p\ge7\), it attains the \(M\)-optimal endpoint of the simultaneous trade-off.

The [joint coefficient/first-sensitivity theorem](../erk-near-order-joint-coefficient-first-sensitivity) gives
\(\max(M\delta_{\rm full}^{(p-3)/2},H_1\delta_{\rm full}^{p-4})\ge K_p\) for every odd \(p\ge7\). By (5) it remains true with \(\mathcal C_q\). The uniform-split family with head length \(r\) and tail \(r-1\) attains \(M=O(\delta_{\rm full}^{-(p-3)/2})\) and \(\mathcal C_q=O(\delta_{\rm full}^{-(p-5)})\). Thus the two exact minimal coefficient/sensitivity growth pairs, and all two-cap residual envelope formulas of that theorem, carry over unchanged after replacing \(H_1\) by \(\mathcal C_q\), now at every order. Constants may depend on the fixed budget \(q\), including the choice \(q=p+1\) if one wishes to include sensitivities of the principal elementary weights.

### A computationally smaller spine variant

One can keep exactly the two spine families already used in the sharp near-order proofs, namely weight vectors \(A^r C^j A^k\mathbf1\) and \(C^r A^k C^j\mathbf1\) through order \(q\). Define \(\mathcal C_{{\rm sp},q}\) by taking the maximum in (1) only over these tree labels. This gives at most \(2\binom{q+2}{3}\) candidates, rather than the rapidly growing full rooted-tree count. Its exact Jacobian interpretation is for these spine residuals, not the entire order system.

For \(p\)-stage tableaux and \(q\ge p\), chains are included, so
\[
                       H_1\le\mathcal C_{{\rm sp},q}\le\mathcal C_q.
\]
Consequently all sharp individual and joint fixed-stage exponents just proved hold equally for the spine variant, as do its canonical minimum and first-order duplication invariance. This is a possible practical score for high orders; its smaller tree set must not be conflated with the full Jacobian or assumed a better empirical rounding predictor. The separating example below is already detected by the spine variant.

## 5. A fixed scalar first-sensitivity profile can hide unbounded nonlinear conditioning

Take a minimal explicit base method of order four or five, with its first stage the origin row. Append five new stages \(u,v,w,r,s\). Pick distinct nonzero real \(x,y\) not equal to any clock of the base method, and a parameter \(M_0\ne0\). The only new row entries are specified by their actions on a stage input vector:
\[
\begin{array}{c|l}
\text{row}&\text{linear combination of previously available entries}\\\hline
u&x\,(\text{origin})\\
v&y\,(\text{origin})\\
w&M_0[(y-x)(\text{origin})-y\,u+x\,v]\\
r&(x-1)(\text{origin})+w\\
s&(y-1)(\text{origin})+w .
\end{array}
\]
The corresponding new output weights are \((-1,1,0,1,-1)\); all original rows and weights remain unchanged.

On the scalar linear test equation the new forward stage polynomials are
\[
 P_u=P_r=1+xz,\quad P_v=P_s=1+yz,\quad P_w=1 .
\]
The new backward polynomial \(Q_w\) is identically zero because the two output paths from \(w\) have opposite weights and the same edge coefficients. The other new backward polynomials, and the old ones, are independent of \(M_0\). Thus both the entire stability polynomial (unchanged from the base) and every first relative scalar derivative coefficient are independent of \(M_0\): the only entries diverging with this parameter occur in row \(w\), where the scalar backward factor vanishes. This asserts constancy of the first scalar profile only, not of higher mixed derivatives.

The order conditions and principal weights of the base through order five remain unchanged. In row \(w\) the constant and first-clock moments of the three predecessor stages cancel, so every tree weight through order three equals that at the origin. For a child subtree of any root, the extended child weight at \(r\) differs from that at \(u\) by the child's weight at \(w\) minus its weight at the origin; the same holds for \(s,v\). Thus the pairs \(r,u\) and \(s,v\) give identical tree weights through order four. At order five a nonzero difference can occur only if a child has order four, hence is the sole child. The corresponding difference is identical for the two pairs and cancels in the signed new output. The base's elementary weights through five are therefore preserved, not merely its linear order.

Nevertheless for the order-four tree with weight vector \(\mathbf c\odot A\mathbf c\), the relative derivative of its elementary weight with respect to \(a_{wu}=-M_0 y\) is
\[
                     (x-y)(-M_0 y)=M_0 y(y-x).
\]
Indeed the perturbation changes \(c_w\) by \(-M_0 y\) to first order, changes the two corresponding entries of \(A\mathbf c\) at \(r,s\) by that same quantity, and leaves their clocks \(x,y\) unchanged. The new output weights \(+1,-1\) give the displayed difference; the base and other new stages give none. Since this tree factorial is 8,
\(\mathcal C_q\ge8|M_0y(y-x)|\) for every \(q\ge4\).

These augmented tableaux need not have redundant stages. The new clock pairs \(x,y\) avoid the old clocks, and within each pair \(r,u\) or \(s,v\) their order-five extended-bush weight differs by \(M_0 xy(y-x)\ne0\). The hidden row \(w\), with clock zero, is distinguished by its order-four extended-bush weight \(M_0 xy(y-x)\); choose \(M_0\) avoiding finitely many coincidences with old stages of clock zero. Every new stage has a path to a nonzero output weight, and the unchanged minimal base remains observable. The canonical reduction therefore leaves all stages. In particular the diverging sensitivity is intrinsic to their respective entire elementary-weight series. With a fourth-order base their principal grade-five coefficient vectors are identical as well as the four stability-region measures and the scalar first sensitivity. This is a strict mathematical distinction, not a claim about average real application errors.

## 6. Unrestricted-stage exact methods approach the ideal homogeneity value

Despite the severe near-minimum-stage conditioning obstruction, the universal lower scale \(p\) of (4) is globally sharp when arbitrary stage counts are permitted.

**Proposition.** For every \(p\ge1\), the infimum of \(\mathcal C_p\) over real explicit methods of exact order \(p\), with unrestricted stage count, is \(p\). There are rational examples with \(s\) stages and \(\mathcal C_p=p+O_p(1/s)\) along a sequence \(s\to\infty\). No claim of attainment at order \(p\ge5\) is needed or made.

For proof, use the \(m\)-stage repeated-forward-Euler tableau \(a_{ij}=1/m\) for \(j<i\), \(b_i=1/m\). For a tree \(t\) of order \(n\), its stage vector has entries
\[
 \Phi_t(A)_i=m^{-(n-1)}P_t(i-1)
\]
with a rational polynomial \(P_t\) of degree \(n-1\) and leading coefficient \(n/t!\). This follows by induction: the leaf is one, extension takes a discrete prefix sum of the polynomial and multiplies by \(1/m\), raising polynomial degree by one and dividing its leading coefficient by the new degree; rooted sum multiplies. Consequently its elementary weight \(w_t(m)\) is \(m^{-n}\sum_{j=0}^{m-1}P_t(j)\), a polynomial in \(1/m\) of degree at most \(n-1\), with constant term \(1/t!\). The discrete sum has zero constant term as a polynomial in \(m\).

Take \(p-1\) fixed distinct positive integers \(m_1,\ldots,m_{p-1}\), and a further \(m_p\to\infty\). Use disjoint repeated-Euler blocks with these counts, and multiply the output weights of block \(j\) by its Lagrange coefficient \(\lambda_j\) for interpolation at zero from the nodes \(1/m_j\). Every tree through order \(p\) then has exact elementary weight by interpolation. The order is exactly \(p\): the order-\((p+1)\) chain weight on one Euler block is
\[
 \binom{m}{p+1}/m^{p+1}
   =\frac1{(p+1)!}\prod_{k=0}^{p}(1-k/m),
\]
a polynomial of degree exactly \(p\) in \(1/m\). Its interpolation error at zero for \(p\) distinct nonzero nodes is nonzero, since it is its leading coefficient times the product of the node differences. The combined chain therefore fails the next order.

The fine-block interpolation coefficient tends to one, while every fixed-block coefficient is \(O_p(1/m_p)\) since its numerator contains the fine node \(1/m_p\). Within a block the derivative terms have one sign, namely that of the outer output weight \(\lambda_j\), because all original block coefficients are nonnegative. Different blocks have distinct perturbation variables and no cross-edge derivatives. By homogeneous degree \(n\) within a block,
\[
                      D_{t,1}=n\,t!\sum_j|\lambda_j|w_t(m_j)
                                  =n+O_p(1/m_p)
 \quad(n\le p).
\]
The finite tree budget then gives \(\mathcal C_p=p+O_p(1/m_p)\), matching (4), and \(s=\sum_j m_j=m_p+O_p(1)\). The spine variant has the same infimum by its chain lower bound and the inequality with \(\mathcal C_p\). If the tableau is canonically reduced, the exact order is preserved and the condition number can only decrease, so the same global infimum holds even for canonical realizations. This is an unrestricted-stage statement, not an alternative to the fixed-stage obstructions of Section 4.

## Exact replay and scope

The replay independently computes all first derivatives by reverse traversal of the rooted tree (summing repeated occurrences before taking absolute values), and compares with exact multivariate polynomial expansion for all trees through order five in a signed tableau and its duplicate. It checks grouping, first/full-degree duplication invariance, the strict intermediate-degree counterexample, and the Euler identity. A classical RK4 base with the five-stage hidden module is checked exactly: all weights through order five, scalar first profiles and minimality remain as claimed while (1) grows. Finally it evaluates the already certified uniform near-order families at \(p=6,7,8\) and slow-split odd ones at \(p=5,7\), with two rational parameter values, computing the exact residual and first derivative row sums for every tree through \(p\). These small examples supplement the all-order proofs, not a fit to numerical trajectories. The repeated-Euler extrapolation corollary is replayed with exact rational tree weights and Lagrange coefficients at orders two through five, including the exact failing next chain. The spine variant is also checked on the hidden module and the near-order families.

The reverse derivative recursion costs polynomial time per tree (at most \(O(|t|s^2)\) field operations with cached tree weights and one reverse row per occurrence), rather than expanding every perturbation monomial. No claim of avoiding the number of candidate trees in the *maximum* (1) is made: linear span-based exact order checkers need not preserve the maximum norm over actual tree labels.

Independent review: the benchmark research lane independently audited the full rooted-tree quotient and perturbation formulas, cloning, all pole bounds, the hidden-module minimality and sensitivity, and the Euler extrapolation infimum and exact-order guard. No gap identified.
