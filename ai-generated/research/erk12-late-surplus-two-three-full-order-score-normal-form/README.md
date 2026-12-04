# All three doubled-score parameters can be normalized without changing order twelve

**Theorem.** In the real nineteen-stage aligned ERK12 full-spread, one-adjoint-escape chart with head lengths \((2,3)\), fix the ordered clocks (including \(c_2\)) and the nonterminal clean/dirty classes. If an original tableau with these data exists, one with the **same clocks, classes, chart and all elementary weights through order twelve** is uniquely specified by the reconstruction below. Its coefficients are rational over the clock field. The three continuous score parameters in the [original-tableau parametrization](../erk12-late-surplus-two-three-full-tableau-parameters/README.md) therefore need not be searched to decide *existence*. We do not assert that every original tableau with these clocks has identical coefficients.

Throughout, **grade = number of vertices minus one**. Thus ordinary order twelve requires all scalar elementary weights through grade **eleven**, inclusive. Under the only change below that does not transport every relevant weight vector exactly, the errors at grade eleven lie in a specified two-dimensional space; both its generators have zero scalar weight. This is a theorem about the full nineteen-stage tableau, not just its first fourteen rows.

## 1. Which changes are exact on elementary weights?

Let \(S\) be invertible lower triangular, fix the constant vector, and mix coordinates only at identical clocks. Define
\[
            A'\coloneqq SAS^{-1},\qquad
            \mathbf b'^\top\coloneqq\mathbf b^\top S^{-1}.             \tag{1}
\]
The new tableau is strictly explicit, with the same clocks; \(S\) commutes with \(C\). In particular alignment survives purely by algebra, before using any order condition: \(\mathbf b'^\top\!A'=\mathbf b^\top\!A S^{-1}=\mathbf b^\top(I-C)S^{-1}=\mathbf b'^\top(I-C)\). The score vectors \(\mathbf B,\mathbf g,\mathbf h\) in the [two different clock normalizations](../erk12-late-surplus-two-three-full-tableau-parameters/README.md#1-the-clock-grid-determines-the-sums-of-both-backwards-score-vectors) transform by \(S^{-\top}\), by substituting (1) in their definitions. No transformed order condition is needed for these identities.

First allow arbitrary lower triangular changes fixing constants *within each matched class*. The numerical tree weights through grade six are constant on each such class: they are scalar polynomials of the clock plus pure vectors from the five class indicators and the two marked heads \(\mathbf w,C\mathbf w\), whose entries are constant there by [coprimality and the matched-status theorem](../erk12-late-surplus-two-layer-clean-poles-and-repeats/README.md). Then every numerical tree vector through grade thirteen satisfies \(\boldsymbol\Phi_t(A')=S\boldsymbol\Phi_t(A)\). Indeed extension intertwines exactly; in a rooted sum of grade at most thirteen at least one factor has grade at most six. Componentwise multiplication by that factor commutes with \(S\) on every class. Induction gives the assertion and hence equality of all elementary weights needed here. This does not claim arbitrary changes between different statuses at one clock preserve products.

For a matched pair \(k<j\), changing coordinate \(x_j\) to \(x_k+\rho(x_j-x_k)\) with \(\rho\ne0\) divides each individual score at \(j\) by \(\rho\), transfers the difference to \(k\), and leaves its class sum unchanged. A triple permits, in addition, adding a multiple of the difference of its first two coordinates to its last coordinate.

## 2. One exceptional dirty score can be removed

Use the terminology and nonzero pivots in the [three-parameter proof](../erk12-late-surplus-two-three-full-tableau-parameters/README.md#2-no-more-than-three-free-scalar-entries-of-the-score-vectors). Write \(v=c_{15}=c_{16}\), \(\sigma=B_{15}-g_{15}\ne0\), and \(\epsilon=B_{16}=g_{16}\ne0\). The only case requiring a change *across* two statuses is dirty stage 15 with \(\beta=B_{15}\ne0\). The carrier theorem makes \(\mathbf b\) supported on clean stages, so 18 is clean because \(b_{18}\ne0\). Since \(h_{15}=\beta/2\ne0\) and \(\mathbf h\) is localized at \(c_{18}\), this clock is \(v\). There are exactly two pairs: clean 16 and 18, and dirty 15 and an earlier representative \(k\). By the [unconditional identity \(\mathbf B\odot\mathbf d_f=0\)](../erk12-nineteen-late-surplus-two-three-clean-carrier/README.md#1-localizing-the-actual-ordinary-row), the latter pair is **not** the forward quadratic-defect class. Hence 16 and \(k\), besides having the same clock, have the same zero quadratic defect. Their stage weight vectors agree through grade two. The two dirty rows \(15,k\) agree through grade six.

First use the within-class 16/18 pair change to set \(h_{18}=-\epsilon/2\ne0\). This does not change \(\mathbf B,\mathbf g\), since \(B_{18}=g_{18}=0\). The \(\mathbf h\)-sum on the clean pair is zero, so \(h_{16}=\epsilon/2\): **\(b_{16}=0\)** at this point. On this new tableau apply the shear
\[
     S\mathbf x\coloneqq\mathbf x+\tau(x_{15}-x_k)\mathbf e_{16},
                     \qquad \tau\coloneqq\beta/\epsilon.              \tag{2}
\]
It fixes the clocks and preserves alignment by (1). The score at 15 in each dual column changes by minus \(\tau\) times its score at 16. Thus \(B'_{15}=0,\ g'_{15}=g_{15}-\beta,\ h'_{15}=0\); \(\sigma,\epsilon\) are unchanged. Also \(\mathbf b'=\mathbf b\) because \(b_{16}=0\).

**Why this changes no elementary weight of order at most twelve.** For columns \(\mathbf x,\mathbf z\) put \(\Delta x=x_{15}-x_k,\ \Delta z=z_{15}-z_k\). The product error \((S\mathbf x)\odot(S\mathbf z)-S(\mathbf x\odot\mathbf z)\) is supported at 16, with value
\[
 \tau\big[(x_{16}-x_k)\Delta z+(z_{16}-z_k)\Delta x\big]
                     +\tau(\tau-1)\Delta x\Delta z.                  \tag{3}
\]
For old rooted-tree inputs, a nonzero difference within the dirty pair costs grade at least seven, and a nonzero difference between the clean and dirty rows costs at least three. Thus (3) vanishes at total grade at most nine. Induct on rooted sums and extensions for the *accumulated* error
\(\boldsymbol\Phi_t(A')-S\boldsymbol\Phi_t(A)\):

* At grades \(0,\ldots,9\) the error is identically zero.
* At grade 10 (order 11) it belongs to \(\mathbb R\mathbf e_{16}\). Extension acts on an error-free input; (3) accounts for every possible rooted sum of positive grades.
* At grade 11 (**order 12**) the error belongs to \(\operatorname{span}\{\mathbf e_{16},A'\mathbf e_{16}\}\). Extension applies \(A'\) to a grade-ten error. In a nontrivial rooted sum any nonzero lower error can only be grade ten, paired with grade one; their product is still supported at 16. All other inputs are exact and their new product error is (3). No two positive-grade error terms can occur simultaneously at this budget.

Both last-stage error generators have zero output. Explicitly \(S^{-1}\mathbf e_{16}=\mathbf e_{16}\), so **using only old alignment**,
\[
       \mathbf b'^\top\!A'\mathbf e_{16}
        =\mathbf b^\top\!A S^{-1}\mathbf e_{16}
        =\mathbf b^\top(I-C)\mathbf e_{16}=(1-v)b_{16}=0,            \tag{4}
\]
and \(\mathbf b'^\top\mathbf e_{16}=0\). Together with (1) this proves the full scalar claim. It does not assert exact transport of the numerical grade-ten or grade-eleven vectors.

All the changes used so far transport the defining chart, not just order. In both types of shear every tree vector through grade nine transports exactly with its original scalar model. Hence \(F'_5=SF_5,\ F'_6=SF_6,\ E'_6=SE_6\). Since \(C\) commutes with \(S\), this preserves \(F_6=F_5+CF_5\), its maximal clock-invariant subspace, \(W=\operatorname{Ann}E_6\), its maximal clock-invariant subspace, and the dimension of \(W+WC\). These are the [defining one-escape and two head-length ranks](../erk12-nineteen-late-surplus-forward-heads/README.md). The actual lower adjoint ranks follow from the [aligned full-spread theorem](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md). Here the genuine fourth adjoint rank is three. The terminal coefficient stays fixed and the protected penultimate remains nonzero: \(S\) never changes row 19 or mixes its coordinate with 18; the column-18 contribution to \((\mathbf b^\top A)S^{-1}\) is just its old value times a nonzero diagonal factor. The true numerical vectors through grade six are themselves unchanged, because the inputs are constant on matched classes and the off-diagonal difference in (2) vanishes there. Thus class labels and measured clocks are retained. At the mixed step it would be incorrect to infer preservation of an arbitrary filtered space at grades above nine solely by conjugation.

## 3. Normalize the remaining scores within matched classes

We now have \(B_{15}=0\) whenever 15 is dirty. There are exactly two surplus positions among the eighteen nonterminal representatives of sixteen classes. One is 18. If 15 is clean, the other is \(j=16\): when clean it matches 15, and when dirty it matches its earlier dirty representative. If 15 is dirty then 16 is clean, and the other is \(j=15\), matching an earlier dirty stage. In both possibilities the two surplus positions either lie in two disjoint pairs, or are the second and third representatives of one triple. No assumption on coincident clocks of different statuses is involved.

Use the within-class pair change at \(j\) to set \(\epsilon=1\) when 15 is clean, or \(\sigma=1\) when 15 is dirty. The relevant nonzero terminal score at \(j\) is respectively \(g_{16}=\epsilon\) or \(g_{15}=-\sigma\). All the other doubled entries of \(\mathbf B,\mathbf g\) are now determined by their class sums as in the full reconstruction. Independently normalize \(h_{18}=1\) by a matched pair change at 18 relative to a prior representative of its own class; this leaves \(\mathbf B,\mathbf g\) unchanged. It remains to specify \(h_j\).

* For a triple \(k,j,18\), add \(h_j(x_j-x_k)\) to coordinate 18. Since \(h_{18}=1\), the new \(h_j=0\). This within-class operation again leaves \(\mathbf B,\mathbf g\) unchanged.
* For two disjoint pairs, if 18 is dirty then \(b_{18}\ne0\) on its dirty class. The [indicator restriction \(\operatorname{diag}(\mathbf b)U\subset\mathbb R\mathbf h\)](../erk12-nineteen-late-surplus-two-three-clean-carrier/README.md) implies that \(\mathbf h\) is supported entirely on that class; hence \(h_j=0\).
* If 18 is clean, that same restriction forces \(\mathbf b\) to be supported entirely on the cleans, since a nonzero dirty restriction cannot be proportional to \(\mathbf h\) with \(h_{18}\ne0\). For dirty \(j\) this gives \(h_j=B_j/2\), now known. For clean \(j\) in a different class from clean 18 the two clocks differ, so \(h_j=0\) by localization.

The zero sums on the classes now determine all other entries of \(\mathbf h\). The [full-tableau proof](../erk12-late-surplus-two-three-full-tableau-parameters/README.md) reconstructs all remaining entries with no free choice from these scores and clocks, proving the theorem.

For each algebraic ordered clock/status grid through 17, the remaining unassigned \(c_2\) either equals an already known clock, or is a free argument in rational formulas with \(c_{18}\) equal to that argument or one of the known clocks. The ordinary equations and chart/denominator tests are therefore univariate rational tests over the algebraic clock field, with finitely many pivot choices. A nonzero residual polynomial has finitely many roots; if all required equalities are identities, one must check the remaining guards rather than discard that case or confuse it with an exclusion. This reduces the search, not its final verdict. No new unrestricted real stage bound or native Lean result is asserted.

The replay enumerates all 7,813 rooted trees of orders one through twelve on a nontrivial integral fixture. It checks exact within-class transport and every exceptional-shear error and output, including nonzero grade-ten errors and their physically propagated grade-eleven components. The fixture tests the shear lemma; it is not presented as an order-twelve method.
