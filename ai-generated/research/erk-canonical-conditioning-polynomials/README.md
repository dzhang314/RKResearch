# Canonical absolute path and relative-perturbation conditioning

For a real explicit Runge–Kutta tableau, define its absolute output path polynomial
\[
 W_{A,\mathbf b}(x)\coloneqq
 |\mathbf b|^T(I-x|A|)^{-1}\mathbf1
   =\sum_{j\ge0}x^j|\mathbf b|^T|A|^j\mathbf1.
 \tag{1}
\]
Here absolute values are entrywise; the inverse is a finite polynomial by strict triangularity. The previously studied absolute path cap is \(\max(1,W_{A,\mathbf b}(1))\).

**Theorem.** Let two ordinary real ERK tableaux have the same entire elementary-weight series. Its canonical minimum-stage realization, unique up to stage permutation by the [tree/stump realization theorem](../rk-tree-stump-minimal-realization), simultaneously minimizes every coefficient of (1) among all such tableaux. More generally it minimizes every aggregate relative-perturbation coefficient defined in Section 2 below. Thus these canonical conditioning polynomials and profiles are intrinsic to the entire series, not to the number of redundant stages used to realize it.

The result concerns ordinary equivalent Butcher tableaux, not arbitrary regrouped implementations or actual floating-point errors.

## 1. Coefficientwise minimality of the absolute path polynomial

The universal stage-reduction theorem first merges stages indistinguishable by all Butcher weight vectors and then deletes stages which have no output influence. Its merging step has membership matrix \(P\), with one unit entry per row, zero other entries, and quotient tableau \((\bar A,\bar{\mathbf b})\) satisfying
\[
 AP=P\bar A,\qquad \bar{\mathbf b}^T=\mathbf b^TP,\qquad P\mathbf1=\mathbf1.
\]
The triangle inequality gives entrywise
\[
 |A|P\ge|AP|=P|\bar A|,\qquad |\mathbf b|^TP\ge|\bar{\mathbf b}|^T.
\]
Inductively \(|A|^jP\ge P|\bar A|^j\) for every \(j\ge0\), since all matrices in these inequalities are entrywise nonnegative. Multiplying by the unit vector and the nonnegative output row proves
\[
 |\mathbf b|^T|A|^j\mathbf1\ge
 |\bar{\mathbf b}|^T|\bar A|^j\mathbf1.
 \tag{2}
\]
No invertibility of any output weight or stage coefficient is needed.

A stage is deleted in the second reduction precisely when there is no directed path from that stage, along nonzero entries of \(A\), to a stage with nonzero output weight (length zero is allowed). Every coefficient in (1) sums the absolute products of just such paths. Hence deleting these stages leaves all coefficients exactly unchanged. Applying these facts to the canonical reduction of any equivalent tableau proves the theorem for (1). Uniqueness of the minimal realization up to stage permutation means that the resulting polynomial is unambiguous. It is not a claim that only the minimum-stage realization attains this polynomial.

## 2. Aggregate relative perturbations of the stability polynomial

Independently multiply every coefficient of \(A,\mathbf b\) by \(1+u_e\), with one formal variable for each coefficient. Write the perturbed scalar stability polynomial as \(\mathcal R_{A,\mathbf b}(\mathbf u,z)\). Define
\[
 D_{k,\ell}\coloneqq
  \sum_{\substack{S\ {\rm subset\ of\ coefficient\ indices}\\ |S|=k}}
       \left|[z^\ell\prod_{e\in S}u_e]\,\mathcal R_{A,\mathbf b}\right|.
 \tag{3}
\]
Explicit path expansion makes \(\mathcal R\) multiaffine in the relative perturbation variables. If a path uses \(\ell\) coefficients (its final weight and \(\ell-1\) edges), every selected \(k\)-subset contributes its signed path product to degree \(k,\ell\). Different full-path coefficient sets encode different paths. It follows that
\[
 D_{\ell,\ell}=[x^{\ell-1}]W_{A,\mathbf b}(x),\qquad
 D_{k,\ell}\le\binom{\ell}{k}[x^{\ell-1}]W_{A,\mathbf b}(x)
 \quad(0\le k\le\ell,\ \ell\ge1).
 \tag{4}
\]
The terms in (3) and (4) are coefficients of exact polynomials, including the nonzero highest-degree term, not numerical differentiation estimates.

The entire array (3) has the same canonical minimum-stage property as (1). To prove this, perform any merging with membership matrix \(P\). Group original perturbation variables according to the quotient coefficient to which they correspond: all edge entries between the same ordered pair of classes are given the same scale \(1+v_{IJ}\), and output weights in a class the same scale \(1+v_I\). This also applies when an aggregate coefficient is zero, including a same-class edge. The quotient relations persist after this substitution, because each class sum has been multiplied by its common factor. Consequently \(A(\mathbf v)^jP=P\bar A(\mathbf v)^j\) and the scalar perturbed polynomials of original and quotient coincide.

The substitution maps original monomials of total perturbation degree \(k\) to quotient monomials of the same total degree, possibly identifying monomials or producing repeated variables. Each quotient coefficient is the sum of the corresponding original coefficients. Any repeated-variable terms not present in the ordinary explicit quotient polynomial cancel to zero. The triangle inequality on these grouped coefficients proves
\[
                      \bar D_{k,\ell}\le D_{k,\ell}.
 \tag{5}
\]
Pruning a stage without an output path removes no nonzero term from \(\mathcal R\), because multiplication of a zero coefficient by \(1+u_e\) cannot turn it into a nonzero coefficient. Thus pruning leaves (3) unchanged. Together with canonical reduction this proves the simultaneous profile minimum.

An interpretation of its first row is exact. If the perturbation variables obey \(|u_e|\le\varepsilon\), the coefficient of \(z^\ell\) in the first-order variation of the stability polynomial is a linear form in these real variables. Its largest absolute value is exactly \(\varepsilon D_{1,\ell}\), by choosing signs of the independent perturbations. The maximum coefficient norm of that variation is therefore \(\varepsilon\max_\ell D_{1,\ell}\). More generally the entire finite perturbation of the coefficient of \(z^\ell\) is bounded by \(\sum_{k=1}^\ell \varepsilon^k D_{k,\ell}\); equality is not asserted for higher degrees. As a consequence of (4), this is at most \(((1+\varepsilon)^\ell-1)[x^{\ell-1}]W\).

At a fixed stage count the first-order maximum \(\max(1,\max_\ell D_{1,\ell})\) differs from the previously used single-entry measure \(H_1\) by at most the number of tableau parameters. The analogous aggregate of degrees one and two is bounded above and below by fixed-stage multiples of \(H_2\). Hence all prior fixed-stage growth exponents carry over to these aggregate measures by finite norm equivalence. Their canonical minimum property additionally applies when comparing equivalent tableaux with different stage counts.

## 3. Stage duplication separates conditioning measures

Give each original stage \(m\) consecutive copies, all with identical stage equations, by assigning to each copy of a target stage the coefficient \(a_{ij}/m\) from each copy of its original source stage, and weight \(b_i/m\) to each copy of stage \(i\). Here \(m\ge1\) is an integer. The new order is explicit and its membership matrix satisfies the exact quotient relations. The absolute inequalities in (2) are equalities, so the entire absolute path polynomial is unchanged. The largest absolute tableau coefficient, without a maximum-with-one clamp, decreases by exactly \(m\). For the clamped cap \(M\) the new value is \(\max(1,\max_{i,j}(|a_{ij}|,|b_i|)/m)\).

In fact every aggregate coefficient (3) also stays unchanged. An original path containing \(\ell\) stages has \(m^\ell\) lifted paths through the duplicates; each lifted weight product is the original product divided by \(m^\ell\). For a selected subset \(S\) of original coefficient indices let \(J(S)\) be the set of distinct stages touched by these coefficients (both endpoints of an edge, or the output weight's stage). For each consistent choice of clones at these \(|J(S)|\) indices, the perturbed path coefficient sums over \(m^{\ell-|J(S)|}\) free choices of the other clones. Thus the corresponding lifted coefficient of \(z^\ell\) and its selected perturbation variables equals the original coefficient divided by \(m^{|J(S)|}\), regardless of cancellation between original paths. There are exactly \(m^{|J(S)|}\) compatible clone subsets lifting \(S\); inconsistent selections yield zero coefficients. Summing their absolute values proves invariance of (3).

In particular every individual relative first-order weight derivative is divided by \(m\), and every individual edge derivative by \(m^2\), so the single-entry maximum \(H_1\) eventually decreases to its clamp value one. The aggregation in (3) avoids this redundancy pathology as well as that of the raw maximum coefficient. This does not contradict the fixed-stage near-order conditioning obstructions, where duplicating stages is not allowed.

## 4. A direct nonlinear slope-perturbation bound

Let \(f\) be \(L\)-Lipschitz on a region containing the exact and perturbed stage arguments of one ordinary explicit step in a normed space. Assume the initial state and coefficients are exact, the linear combinations are exact, and every computed stage slope differs from \(f\) at its own perturbed stage argument by an additive error of norm at most \(\varepsilon\). Let \(h\ge0\) denote the step size. If \(d_i\) is the norm of the difference between this slope and the exact tableau's stage slope, then
\[
 d_i\le\varepsilon+hL\sum_{j<i}|a_{ij}|d_j .
\]
Writing these inequalities as a vector inequality and using the nonnegative finite inverse of \(I-hL|A|\) gives
\[
                    \mathbf d\le\varepsilon(I-hL|A|)^{-1}\mathbf1.
\]
The final update therefore differs from the exact-arithmetic tableau output by at most
\[
                            \boxed{h\varepsilon\,W_{A,\mathbf b}(hL).}
 \tag{6}
\]
This estimate is dimension-free, works for general nonlinear Lipschitz fields, and explains the natural dimensionless argument \(hL\) of (1). It is attained, for example, on the scalar linear test \(f(y)=Ly\) for nonnegative \(A,\mathbf b\) when all slope errors are the same positive \(\varepsilon\). For signed tableaux it is in general only an upper bound, since error directions and cancellation along paths can be correlated. Equation (6) models additive slope errors in exact weighted combinations; it is not an estimate for all operation rounding, coefficient storage, alternative implementations, or global integration error.

The canonical minimum in Sections 1–2 is among equivalent ordinary Butcher tableaux with the same full elementary-weight series. It does not assert that the minimum-stage implementation minimizes actual floating-point error. The variance and rank limitations of problem-independent arithmetic scores remain relevant.

## Exact replay

The small exact rational replay independently enumerates all paths and perturbation monomials for a signed tableau, its two- and three-fold duplicates, a cancellation-laden signed equivalent enlargement (including intra-class edges whose aggregate is zero) and an enlargement by two dead stages. It checks grouped polynomial equivalence, every profile inequality, duplication invariance, the top-order path identity and combinatorial upper bound. It also replays eight signed slope perturbations of a nonlinear 1-Lipschitz scalar field, and the nonnegative linear equality example. The general proofs above are independent of these finite examples.

The absolute-path quotient/pruning and Lipschitz observations originated in a research checkpoint, and were independently reviewed by the theory lane. No new stage-count bound or Lean-native claim.
