# Seven ordinary weights: the mixed Gaussian edge has at most two exterior weights

**Result.** In the [normalized seven-pair real DIRK14 flag](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md), suppose there are exactly seven physically weighted rows. Then all exterior weighted rows precede or equal the second physically weighted row. In particular at least three exterior weights is impossible. If there are exactly two, they are the first two weighted rows, all five weighted dirty classes have appeared by the second, and the literal first row belongs to the unweighted dirty origin pair.

More generally if the four-dimensional pure mask \(U=F_6^0\) is clock-invariant in this seven-weight case, the first three proper retained scalar debuts are all head-live, hence unweighted. No pair can complete before the fourth proper retained scalar debut. This applies in particular to the whole two-exterior case, where \(U\) is necessarily the span of the four literal exterior ghost axes. These are mixed-case exclusions and prefix restrictions, not a proof that the remaining normalized cases are impossible.

## 1. The actual seven-class Gaussian matrix

The normalized pure mask census gives \(k=5\) and \(\varepsilon=1\) when the physical ordinary weighted count is seven. Thus the literal first effective class is unweighted. If \(m\) counts individual weighted exterior singleton rows and \(z\) counts unweighted dirty pairs, then \(m=z\). The seven weighted effective classes have seven distinct proper Gauss labels, by ordinary exactness through degree thirteen and the positive scalar square. A weighted dirty class is its whole physical pair (one ordinary weight); a weighted exterior class is its singleton. Unweighted classes, including the literal first class, are still actual physical classes, and may share a clock with a weighted class. They are not pooled into it.

For each proper Gauss node \(\xi\), let \(Z_\xi\) be the actual unique weighted row of its weighted class and \(B_\xi\ne0\) its weight. All actual \(F_7\) values at \(Z_\xi\) vanish: the true ordinary tests against \(\mathcal P_6\) invert on the seven distinct weighted labels. Let \(\ell_\tau\) denote the degree-six Gaussian cardinal at \(\tau\), \(J_7(\xi,\tau)=\int_0^\xi\ell_\tau(x)\,dx\), and put \(v_\xi=\mu_\xi/B_\xi\) where \(\mu_\xi\) is the reciprocal derivative of the monic seven-node hull at \(\xi\).

For any unweighted effective physical class \(G\), the column of actual tap sums \(\bigl(\sum_{j\in G}A_{Z_\xi j}\bigr)_\xi\) is a scalar multiple \(\gamma_G v\). In fact for \(\deg P\le5\) the genuine adjoint primitive discrepancy \(A^{\mathsf T}(bP(c))-b\int_c^1P(x)\,dx\) lies in \(M_6=q\mathcal P_4\). Its sum over \(G\) is zero, since \(G\) is an exterior singleton with \(q=0\) or an actual opposite-\(q\) pair. There is no ordinary weight on \(G\). Its tap sum therefore annihilates all scalar polynomials through degree five under the seven ordinary weights, giving the stated barycentric line. This also covers the first class, whose indicator need not be pure.

For the weighted classes, let \(\widehat A_{\xi\tau}=\sum_{j\in W_\tau}A_{Z_\xi j}\), where \(W_\tau\) is the actual weighted class at \(\tau\). No triangularity of \(\widehat A\) is asserted. The actual forward scalar laws through degree six at these weighted rows have zero pure error. Using the Gaussian cardinal inputs and keeping unweighted classes separate therefore gives
\[
 \widehat A_{\xi\tau}=J_7(\xi,\tau)-v_\xi u_\tau,\qquad
 u_\tau=\sum_{\text{unweighted }G}\gamma_G\ell_\tau(c_G).
\tag{1}
\]
The [exact 210-role comparison](../dirk14-width-twenty-low-fifteen-nineteen-max-escape-zero-pool-normalization/README.md#4-no-weighted-exterior-rows-a-fixed-causal-gauss-comparison) shows \(J_7(\xi,\tau)/v_\xi\ne J_7(\eta,\tau)/v_\eta\) whenever the three labels are distinct. This comparison is solely of fixed Gauss cardinal entries and does not require its earlier special split of the seven weighted classes.

If no raw from weighted class \(\tau\) has appeared before or at the second physically weighted row, actual triangularity makes both first weighted rows' tap sums into \(\tau\) zero. Equation (1) then contradicts the comparison. Hence every weighted class has made its actual physical debut by the second weighted row. In particular a weighted exterior singleton must itself be one of the first two ordinary weights, proving \(m\le2\). If \(m=2\) those are the first two weights and all five weighted dirty classes already had their unweighted helpers by the second exterior weighted row.

## 2. Invariant \(U\): a fixed primitive obstruction at every first-three proper role

Write \(K\) for the five effective mask indicators of the prefix theorem and \(U=F_6^0\subset K\) for its rank-four true mask. Suppose \(U\) is invariant, so its annihilator on \(K\) is supported at a single numerical clock \(\sigma\). After the actual class-pivot projection the only unmasked proper scalar-base-live clocks are the seven Gaussian weighted class clocks: the excluded literal first class is at zero, and retained second coordinates of other unweighted pairs are scalar-dead. Let \(a,t,u\) be the first three distinct proper base-live labels, in physical order. The [prefix mask test](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md#3-prefix-mask-compensation-and-first-possible-completion) forces \(\sigma\notin\{0,a,t,u\}\) and a genuinely nonzero prefix coefficient at \(\sigma\).

Put \(P=x(x-a)(x-t)(x-u)\). The two inputs
\[
                 p=(x-\sigma)P,\qquad xp
\]
have degree at most six, and their prefix mask values lie in \(U\) because they vanish at \(\sigma\). They vanish on the full compensated prefix through the third proper detection. Consequently their projected pure errors there are in the true two-dimensional head band \((\pi w)\mathcal P_1\). If the head at one of these three proper rows, of clock \(\zeta\), were zero, its two primitives would vanish. Writing \(Jp=J(xP)-\sigma JP\) and \(J(xp)=J(x^2P)-\sigma J(xP)\), this would give
\[
                  JP(\zeta)\,J(x^2P)(\zeta)-\bigl(J(xP)(\zeta)\bigr)^2=0.
\tag{2}
\]
No division by an unknown clock or primitive is used. The exact checking below certifies that the determinant is nonzero for all 105 choices of a three-element subset of the Gauss roots with a distinguished root in that subset. Thus all first three proper retained base-live heads are nonzero.

The same two input polynomials are still zero after the genuine prefix compensation at any row strictly before the fourth distinct proper base-live debut. The remaining head-only or repeated rows cannot enlarge the scalar root set. The first three primitive evaluations of these two inputs have rank two by the four-double-root argument, since the inputs are independent members of \(x(x-a)(x-t)(x-u)\mathcal P_2\). If a dirty pair completed in that extended prefix, the two equal scalar primitive evaluations at an unmasked pair, or the zero measurement at the scalar-dead peer of a masked pair, would force both affine multipliers to vanish at its label. Their span would then have rank at most one, a contradiction. This proves the fourth-debut restriction without assuming which helper appears between the third and fourth labels.

For the certificate in (2), at each of the split primes \(643,673\) the shifted \(L_7\) has seven distinct roots and all denominators of the relevant integrals are units. For the 105 exact roles the products of the determinants are respectively \(11\) and \(162\) modulo these primes. Since the rational monic hull splits simply at each prime, work in the ring obtained by adjoining all its roots over the localization of \(\mathbb Z\) at that prime. At a maximal ideal above the prime the seven characteristic-zero roots reduce to distinct modular roots; every real algebraic role is among the checked modular roles. Hence any vanishing determinant would reduce to a modular vanishing, which was excluded. This checks fixed values only, not a numerical tableau or the unknown real \(\sigma\).

## 3. Which mixed cases inherit the invariant mask

If \(m=2\), there are five ordinary-weighted dirty labels; every \(F_4\) has an actual scalar polynomial trace of degree at most four on all the \(q\)-rows, and vanishes at those five weighted labels. Its trace is therefore zero. Hence \(F_5=F_4+CF_4\) and \(U=F_5+CF_5\) are also supported only on the exterior ghost axes. There are exactly four such axes and \(U\) has dimension four, so \(U\) is their whole invariant span. The literal first row cannot be among those ghosts (pure vectors vanish there), nor a weighted row (all Gauss nodes are proper). It is in one of the two unweighted dirty pairs at zero. The other unweighted pair's indicator is the unique missing mask direction, at its actual clock \(\sigma\). Its first occurrence must be in the first-three prefix from the general mask lemma, but neither unweighted pair can finish before the fourth retained proper debut. The first three proper retained rows are unweighted helpers of three different weighted dirty classes, because all other proper scalar-base-live rows are the two exterior weights. This does not exclude mixed chronologies after that prefix.

If \(m=1\) and the literal first row is exterior, the same argument using six weighted dirty labels makes \(U\) supported on the four exterior ghost axes other than the literal first one, and so invariant as well. The one unweighted dirty pair supplies the missing mask, and §2 applies. The \(m=1\) origin-pair case may have noninvariant \(U\), as may the \(m=0\) first-ghost case. Nothing in §2 is applied to such a noninvariant \(U\) without earning the single-clock premise.

## Replay

Both modes verify the two pinned endpoints and the 105 determinant roles via independent exact polynomial evaluation/integration formulas. The weighted-class comparison (1) is a transfer of the canonical exact Gauss stencil, not an equation for a supposed smaller triangular tableau. No new Lean-native certificate or general stage bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
