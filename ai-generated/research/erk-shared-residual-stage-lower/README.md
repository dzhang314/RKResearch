# Stronger explicit Runge–Kutta stage lower bounds

Let \(p\) be the ordinary rooted order of a strictly explicit tableau over a nonzero commutative unital ring. Order is expressed by the denominator-cleared rooted tree conditions. Then
\[
 s\ge B(p)\coloneqq 2p-6+
 \sum_{\substack{k\ge3\\8k^2\le p+2}}(p+4-8k^2)
 \qquad(p\ge12).
\]
For ordinary order \(p\ge14\), the lower bound improves to \(B(p)+1\). The proof first works over fields and then specializes the tableau to a maximal-ideal quotient: the tall-tree order condition makes \(p!\) a unit. The extra stage uses ordinary order and is not asserted for the weighted moment functional.

| Order | New ordinary ring lower bound |
| --- | ---: |
| 12 | 18 |
| 13 | 20 |
| 14 | 23 |
| 15 | 25 |
| 16 | 27 |
| 17 | 29 |
| 18 | 31 |
| 19 | 33 |
| 20 | 35 |
| 256 | 887 |

Over the reals the separate order-12 result still gives 19 stages. The new argument shortens its exclusion of 18 stages but does not exclude 19. The asymmetric bound alone gives \(s\ge (590/(197\sqrt{197}))p^{3/2}\) for every positive ordinary order, using the tall-tree bound at small orders. Its asymptotic leading coefficient is still \(\sqrt2/6\).

1. [Shared residual lemma](rk-erk-twojump.md): chronological elimination forces at least two new defect dimensions when seven polynomial columns remain separated. Both multiplication and integration use the same residual space.
2. [Asymmetric count](rk-erk-asymmetric-cut.md): cut beyond the midpoint to use every available double increment, and combine it with the larger commutator rank increments. This proves \(B(p)\) and the uniform coefficient.
3. [Reverse count](rk-erk-reverse-plus-one.md): at the last nonzero output weight, apply the same rank argument backwards to gain one further stage for ordinary order.

These are independently reviewed written proofs, not Lean certificates. The finite-field regression script independently explores some of the truncated-jet identities and is supplementary, not the justification for the general theorem. No prior source or certificate is removed. The pre-audit reference snapshot is `36ad56189fda821fb0972ff0d20b4e52755d668b`.
