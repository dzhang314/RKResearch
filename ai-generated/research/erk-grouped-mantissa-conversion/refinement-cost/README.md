# Sharp positive coefficient-expansion cost and conditioning tradeoff

Status: independently audited written proofs and exact arithmetic replay (PASS); not native Lean. This is a scoped addendum to the grouped-mantissa conversion/refinement theorem. It quantifies the cost of the stipulated sign-preserving dyadic coefficient pieces, not the globally minimum stage realization of an equivalent RK method.

## 1. Exactly how many positive floating pieces are needed?

Fix a minimum binary precision \(q_0\ge2\), with unrestricted exponents. A \(q_0\)-bit dyadic number is exactly representable at all precisions \(q\ge q_0\). The nonzero bits of its absolute value occupy an interval of at most \(q_0\) integer bit positions. For a finite nonnegative dyadic \(d\), let
\[
g_{q_0}(d)=\min\{\text{number of length-}q_0
 \text{ integer intervals covering its nonzero bit positions}\},
\quad g_{q_0}(0)=0.                                               \tag{1}
\]
This is obtained greedily from the most significant remaining nonzero bit: cover it and the \(q_0-1\) positions below it, then repeat. Indeed any interval covering that largest remaining position can have its right endpoint shifted down to it, without losing any other required position, and induction applies.

**Theorem.** The least number of nonnegative \(q_0\)-bit dyadic summands whose exact sum is \(d\) is exactly \(g_{q_0}(d)\), even if summands can have exponents below the least nonzero bit of \(d\).

The greedy intervals give an exact decomposition by assigning the corresponding original bits to each word, so it remains to justify why overlapping words with carries cannot use fewer. Write \(q=q_0\) in the following elementary proof. Adding one nonnegative \(q\)-bit word \(z\), with bits in \([l,u]\), \(u=l+q-1\), to any nonnegative dyadic \(v\) increases (1) by at most one. Bits below \(l\) are unchanged; give the sum one new interval \([l,u]\). If there is no carry out of \(u\), this already covers every changed bit. Otherwise the carry into \(u+1\) clears a consecutive string of ones there, and sets a new bit \(k\ge u+1\).

If \(k>u+1\), an old covering interval contains the cleared bit \(k-1\). Either it already contains \(k\), or its upper endpoint is \(k-1\); shift it upward one. Its lost lower endpoint is \(k-q\ge l+1\), hence is either in the new interval or among the cleared bits. This covers the new bit without losing any required unchanged bit.

If \(k=u+1\), there may be no cleared bit above \(u\). A carry out of \(u\) nonetheless requires at least one old nonzero bit of \(v\) in \([l,u]\) (if that whole block were zero, adding \(z\) could not overflow it). Take an old interval covering such a bit. If it starts above \(l\), its endpoint is at least \(u+1=k\), so the new interval \([l,u]\) suffices. Otherwise it contains \(l\), and we can instead choose the new interval \([l+1,u+1]\). Thus in all cases \(g_q(v+z)\le g_q(v)+1\). The argument applies to arbitrary finite dyadic positions, including negative ones.

Starting from zero and adding \(M\) nonnegative words proves \(g_q(d)\le M\). Combined with the greedy construction this proves the theorem. The same count applies to nonpositive numbers after sign reversal.

The sign guard matters: a long run \(1-2^{-K}\) of \(K\) one-bits needs \(\lceil K/q_0\rceil\) nonnegative words but only two signed powers of two. Allowing such subtractions is a different cost/conditioning problem.

## 2. Column-adaptive stage replication: exact minimum within the expansion model

Recall the preceding theorem: for a rational tableau, choose \(K\) with \(2^K\equiv1\pmod{d_o}\) for every odd part \(d_o\) of a reduced coefficient denominator. With \(\rho=2^{-K}\),
\[
x=(1-\rho)x+\rho x,
\qquad \widehat{x}_{\mathrm{agg},q}
    =x+\rho(\operatorname{RNE}_q(x)-x).                          \tag{2}
\]
The first term is dyadic and is stored as exact pieces; the last is the only potentially rounded piece. All same-sign pieces are distributed across identical copies of a source stage. Their exact aggregate determines the original tableau, and summing rounded pieces determines its exact mathematical rounded quotient. The earlier proof used signed binary powers and a common number of copies for every stage. Both costs can be improved.

Fix the attenuation \(\rho\) and the minimum precision \(q_0\). For each nondyadic nonzero \(x\), impose the following model: one designated residual \(\rho x\), and nonnegative-magnitude, same-sign \(q_0\)-bit pieces summing to \((1-\rho)x\). By §1 the exact minimum piece count is
\[
                 N_x=1+g_{q_0}(|(1-\rho)x|).                    \tag{3}
\]
Do not infer a lower bound for an arbitrary B-series-equivalent tableau, signed decompositions, or other rounding correlations from (3). Dyadic coefficients may simply be represented exactly with \(N_x=g_{q_0}(|x|)\) words when the goal is small leakage, including precisions where direct storage of a long dyadic was inexact. If exact line-contraction (2) is required at every such low precision, use its prescribed residual construction as well, except that a coefficient already \(q_0\)-exact needs no refinement. At sufficiently high precision both dyadic conventions agree. For zero entries take \(N_x=0\).

For source stage \(j\), put
\[
M_j=\max\bigl(\{1,N_{b_j}\}\cup
                    \{N_{a_{ij}}:i>j\}\bigr).
\tag{4}
\]
Construct \(M_j\) copies of stage \(j\), not necessarily the same number at every stage. Order the classes by the original explicit order. Each row copy of stage \(i\) takes one \(a_{ij}\) piece per copy of each predecessor \(j\), padding with zeros, and the copies of stage \(j\) carry the \(b_j\) pieces. All copies within a row class have identical rows. The exact row sums across predecessor classes and the output sums give the original tableau, so smaller-tree induction proves equality of every elementary weight. After rounding, the same identities hold for the aggregate rounded coefficients, because the row copies have identical stored entries.

**Exact cost in this model.** The physical stage count
\[
                             S(K)=\sum_j M_j                     \tag{5}
\]
is sufficient and necessary for representations of this stipulated form. Sufficiency is the preceding construction using the greedy pieces. For necessity, every output aggregate \(b_j\) has at most one scalar piece per copy of stage \(j\), and every row aggregate \(a_{ij}\) has at most one scalar piece per copy of that predecessor, for each individual destination row. The per-entry minima therefore force all bounds (4) independently. This is a sharp representation cost, not a new unrestricted RK stage lower bound.

There is also a storage/work distinction. If identical row copies are shared rather than evaluated redundantly, the multiword representation requires \(\sum_x N_x\) nonzero coefficient words (one expansion per original nonzero entry), and \(s\) distinct RHS evaluations instead of \(S(K)\) on the exact mathematical map. Weighted sums can then be organized with one term per stored word in each distinct row/output, rather than repeating identical stage evaluations. This only proves an exact-algebraic equivalence and operation count for the representation, not that low-precision products/sums reproduce the exact aggregates.

In fact re-rounding the coefficient aggregate to the original precision **loses the entire gain** in the exact contraction construction:
\[
        \operatorname{RNE}_q(\widehat{x}_{\mathrm{agg},q})
                      =\operatorname{RNE}_q(x).                   \tag{6}
\]
The aggregate in (2) lies on the segment from \(x\) to its rounded value. The preimage of that rounded value under scalar nearest rounding is a convex interval (with the appropriate tie-even endpoints), and the segment stays in it. This applies at every precision without clipping. It explains why the multiple pieces must be retained in higher-precision/compensated accumulation or exact products to realize their storage benefit on a numerical computation. Merely forming a single rounded coefficient first defeats it. Even the correctly rounded product with a power-of-two slope has the original precision's product by scale commutation. We make no execution-roundoff benefit guarantee.

**A practical alternative avoiding long common periods.** Exact line-contraction (2) may require an impractically large common \(K\) when rational odd denominators have long binary periods. The earlier uniform amplitude construction does not have this restriction. For any real \(x\), take the dyadic truncation to its first \(K\) significant bits, split that leading part into greedy \(q_0\)-bit words, and keep the residual. There are at most \(\lceil K/q_0\rceil+1\) words (omit a zero residual). The same exponent-drop proof as before gives aggregate error at every \(q\ge q_0\) bounded by \(2^{-K}u\,2^{e(x)}\). This works at any chosen \(K\), and (3)–(5) give the exact clone cost for that prescribed leading-part/residual decomposition. It sacrifices the exact contraction of the *actual signed* RNE vector and of the grouped polynomial, not the uniform amplitude guarantee. For rational nondyadic coefficients its leading word count has the same density (7) by scanning that exact prefix.

## 3. The stage price of exponential attenuation is linear in its bit count

For a nonzero nondyadic rational \(x\), let \(L_x\) be the period length of its eventually periodic binary fraction (one can use the multiplicative order of two modulo its odd denominator). Scan the binary digits of \(|x|\) from the most significant downward. The greedy rule in §1 is a finite-state process: when uncovered and reading a one, open an interval and skip the next \(q_0-1\) positions; otherwise decrement the skip counter or continue past zeros. In the periodic tail the state consists of the binary phase and this counter, so its trajectory eventually repeats. The long-run number of opened intervals per digit is a computable rational
\[
                         \gamma_{q_0}(x)>0.                     \tag{7}
\]
The cycle calculation works in at most \(q_0 L_x\) states after the binary preperiod. Successive opened starts are at least \(q_0\) positions apart, and since the tail has a one in every full period they are at most \(q_0+L_x-1\) apart. Thus
\[
              \frac1{q_0+L_x-1}\le\gamma_{q_0}(x)\le\frac1{q_0}.
\tag{8}
\]

For \(K\) through multiples of the denominator period, the exact leading-piece count has the asymptotic
\[
                   g_{q_0}(|(1-2^{-K})x|)
                       =\gamma_{q_0}(x)K+O(1).                  \tag{9}
\]
Here all constants may depend on the fixed coefficient and \(q_0\). We must justify that the bits of the dyadic leading part follow the original rational's periodic bits closely enough, rather than assuming it.

Write \(|x|=a/(2^v d_o)\) in lowest terms with \(d_o>1\) odd, and let \(e=\lfloor\log_2|x|\rfloor\). Set \(m=K-C\) for a fixed integer \(C\) with \(2^C>d_o\). For all large \(K\), the grid at the first \(m\) significant bits is \(\Delta=2^{e-m+1}\) with \(x/\Delta\) having exactly odd denominator \(d_o\). Thus the distance of \(|x|\) to the preceding grid point is at least \(\Delta/d_o\), strictly greater than \(2^{-K}|x|<2^{e-K+1}\). Subtracting \(2^{-K}|x|\) cannot change those first \(m\) significant bits. Also \((1-2^{-K})|x|=a(2^K-1)/(2^{v+K}d_o)\) is dyadic with no bits below \(-v-K\). Its highest bit is the fixed \(e\) for large \(K\). Beyond the common prefix of length \(m\) there are at most \(C+v+e+1\) remaining positions, a constant. Greedy counts differ by at most this constant. The state cycle on the common prefix opens \(\gamma_{q_0}(x)m+O(1)\) intervals, proving (9).

Use the practical dyadic convention in §2 (store them exactly with finite fixed words). For each source stage set
\[
 \Gamma_j=\max\bigl(\{0\}\cup
  \{\gamma_{q_0}(x):x=b_j\text{ or }x=a_{ij},\,i>j,\
                                  x\text{ nondyadic}\}\bigr).
\]
Then along arbitrarily large common denominator periods,
\[
                 S(K)=K\sum_j\Gamma_j+O(1).                     \tag{10}
\]
The word count of the shared representation similarly equals
\(K\sum_{x\ {\rm nondyadic}}\gamma_{q_0}(x)+O(1)\).
For a fixed rational tableau these are exact leading cost coefficients of this expansion model. Thus binary attenuation \(2^{-K}\) is purchased with stage/storage cost linear in \(K\), logarithmic in the reciprocal error scale. For an all-dyadic tableau there is of course no growing cost. The practical convention leaves every dyadic entry exact and gives the same exact grouped contraction at high precisions; it does not insist on the line identity at a small precision where an original long dyadic was inexact.

For coefficients of reduced odd denominator 3, the eventual binary ones occur every other position. Therefore \(\gamma_{q_0}=1/(2\lceil q_0/2\rceil)\): after opening an interval the next available one is at the smallest even distance at least \(q_0\). For \(q_0=11,24,53\), take \(K=12,24,54\) respectively (the next even integer). Each nondyadic entry of the following standard methods then needs exactly one leading word and one residual; all their dyadic entries are already representable. The exact column-adaptive costs, reproduced by the companion script, are the same at these three choices:

| Method | Distinct stages | Physical stage copies | Nonzero words in shared representation |
|---|---:|---:|---:|
| Heun2 | 2 | 2 | 3 |
| Ralston2 | 2 | 3 | 4 |
| SSPRK3 | 3 | 6 | 9 |
| Classical RK4 | 4 | 8 | 11 |
| \(3/8\) rule | 4 | 5 | 12 |

Heun is already dyadic and needs no attenuation. In the \(3/8\) rule only column one needs extra predecessor copies, whereas classical RK4 has nondyadic output weights in every stage. These are exact storage and representation counts, not execution benchmarks.

## 4. Absolute path conditioning is unchanged; independent worst-case conditioning cannot improve

Let \(F_t(x)=t!\,b^T\Phi_t(A)\), \(n=|t|\), and define its absolute monomial majorant
\[
                    U_t=t!\,|b|^T\Phi_t(|A|)\ge0.               \tag{11}
\]
Replacing \(A,b\) by their entrywise magnitudes counts the absolute value of every stage-labelled monomial. For **any** same-sign expansion in §2, the absolute row aggregates of the expanded tableau are precisely \(|a_{ij}|\), and absolute output aggregates are \(|b_i|\). Thus the absolute tableau itself quotients exactly, proving
\[
                             \widetilde U_t=U_t                 \tag{12}
\]
for every tree, all grades, and in particular every absolute chain/path coefficient. This equality is independent of the chosen number of dyadic pieces or attenuation. It is stronger than merely keeping the nominal stability function and exact order conditions unchanged.

For comparison define the independent relative derivative and independent finite-box error by
\[
 \kappa_t(x)=\sum_i |x_i\partial_i F_t|,\qquad
 \Delta_t(x,\varepsilon)=
   \max_{|\theta_i|\le1}|F_t(x_i(1+\varepsilon\theta_i))-F_t(x)|.
\]
Here each nonzero coefficient varies independently, \(0<\varepsilon<1\). Lift any such perturbation of the original tableau to the pieces by applying its same relative multiplier to all pieces of that coefficient, in every relevant copy row. The quotient identities then reproduce the perturbed original tableau exactly. Consequently the expanded independent box contains all those lifted effects; the same lifting at first order proves derivative monotonicity. By the absolute monomial representation, every monomial has \(n\) factors counting occurrences and changes by a factor between \((1-\varepsilon)^n\) and \((1+\varepsilon)^n\). Thus
\[
\begin{split}
 \kappa_t(x)&\le\kappa_t(\widetilde x)\le n U_t,\\
 \Delta_t(x,\varepsilon)&\le\Delta_t(\widetilde x,\varepsilon)
                        \le ((1+\varepsilon)^n-1)U_t.            \tag{13}
\end{split}
\]
The lower monotonicity needs only quotient identities; same-sign pieces make the upper bound exactly the *same* \(U_t\), by (12). If the original tableau is entirely nonnegative, all stage-labelled monomials have nonnegative coefficients, and uniform positive relative scaling attains both bounds. Thus all independent derivative and finite-box condition numbers are then **exactly invariant** under the same-sign expansions.

The first inequality of (13) can be strict even without any new coefficient sign cancellations. For a four-stage order-two ERK take
\[
 a_{21}=1,\quad (a_{31},a_{32})=(-1/2,1),\quad
 (a_{41},a_{42},a_{43})=(3/2,-1,0),\qquad
 b=(0,0,1/2,1/2)^T .
\]
Its clocks at the two output stages are both \(1/2\), so the first two conditions hold. The normalized three-vertex chain has zero weight: its two terms cancel. The nonzero signed relative derivatives are \(+3,-3\) on the two output weights and \(+3,-3\) on the two coefficients \(a_{32},a_{42}\). The derivative on \(a_{21}\) is zero. Thus \(\kappa=12\). Now duplicate stage two, with identical row \(a_{21}=1\), and let the positive \(a_{32}\) tap one copy while the negative \(a_{42}\) taps the other. All row and output aggregates are unchanged; there is no splitting into opposite signs. The two independently perturbable copies of \(a_{21}\) now have relative derivatives \(+3,-3\), so \(\widetilde\kappa=18\). In both representations \(U_t=6\), and the expanded norm attains \(nU_t=18\). This illustrates how refinement can separate cancellations in the derivative calculation without introducing additional cancellation in the actual aggregate coefficients.

In the rational contraction refinement, the actual grouped polynomial becomes \(P_t(\rho d)\), so its derivative norms shrink by exactly \(\rho\), and its degree-\(j\) part by \(\rho^j\), as established in the preceding packet. Equations (12)–(13) instead leave absolute conditioning fixed and prevent general independent worst-case conditioning from decreasing. For a positive tableau the latter is unchanged as well. This is a precise separation: better coefficient storage through a redundant representation is not improved worst-case relative conditioning and need not introduce any new cancellation among coefficients. It does cost more words/operations, and (6) remains a barrier to keeping the benefit if everything is re-rounded to the original format.

All these comparisons concern specified coefficient representations in exact arithmetic after conversion. No universal application-error score or recommendation to execute redundant stages follows.

## Exact replay and dependency

Run `node verify.js` in this `refinement-cost/` directory beneath the grouped-mantissa conversion packet. The small wrapper pins the parent `../verify.js` SHA-256 and reuses only its exact arithmetic/tree helpers; it does not duplicate its data or tests. `supplement.js` exhaustively compares the greedy count against integer dynamic-programming minima through 2048 at seven precisions, checks arbitrary-position dyadic carries, periodic-prefix densities, coefficient aggregate and re-round identities, the column-adaptive expansion, equality of absolute tree weights through order five, independent relative derivative bounds, and sampled exact finite-box changes. The sharp proof, not the sample size, establishes the unrestricted results. Compare the JSON output with `expected.json`.
