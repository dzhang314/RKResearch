# Same-sign repeat weights reopen the ERK12 short-child gate, not the full suffix

Use only the [fixed-fold first size-six release](../erk12-size6-release-fixed-fold/README.md) at physical \(20\mapsto13\), with its exact 20/12 source, nine unchanged forward rows, fixed folded clocks, fixed other output weights, and held donor direction \(n\). The sole adjustment is the output split at the actual remaining equal-clock raws 16 and 17. The [fixed-split receipt](../erk12-size6-release-fixed-fold/OBSERVED.md) is not repeated.

## Exact sign transfer and the four rays

Let \(\mu=b_{16}+b_{17}\) and set \(b_{16}'=\alpha\mu,\ b_{17}'=(1-\alpha)\mu\) with real \(0<\alpha<1\). Let the other weights be unchanged. All nine pooled weights and clocks, the grouped moment hull \(\Omega\), and the binary forms
\[
 S_k(p)=\sum_d \frac{d^k p(d)^2}{\mu_d\Omega'(d)^2},\qquad k=0,1,
 \quad q=S_1-d_*S_0
\]
are unchanged, where \(d_*=c_{16}=c_{17}\) and \(p\) is affine. The new coefficient of the squared within-pair difference is
\(\eta_\alpha=b'_{16}b'_{17}/\mu=\alpha(1-\alpha)\mu\).
The exact prior receipt has \(\mu>0,\eta_{\rm old}<0\), two distinct real projective roots of \(q\), and strict \(-S_0(p)/\eta_{\rm old}<0\) on each. Hence \(S_0(p)<0\) on both rays. Without any new evaluation, \(-S_0(p)/\eta_\alpha>0\) on both for every such \(\alpha\). Each permits both real signs of the nonzero within-pair difference \(\Delta\), determined by \(\Delta^2=-S_0(p)/\eta_\alpha\). For a representative normalized \(p\) the actual entries recover as
\[
 \begin{aligned}
 m_*&=p(d_*)/(\mu\Omega'(d_*)),\\
 x_{16}&=m_*+(1-\alpha)\Delta,\qquad x_{17}=m_*-\alpha\Delta ,
 \end{aligned}
\]
with \(x_i=p(c_i)/(b_i\Omega'(c_i))\) at singleton suffix clocks. Thus there are exactly four distinct real projective \(x\) directions for the moment gate at each fixed \(\alpha\in(0,1)\). The endpoint zero-weight cases are not covered by the same-sign statement. The symmetric split \(\alpha=1/2\) is one exact choice, not a claim it is optimal for later constraints.

## What is now paid, and what is not

Before release, the exact original suffix attachment \((I_c-S_AE)D_F\), together with its causal suffix taps \(S_A\), has truthful stage derivatives through size six. In detail, the actual forward decoder sends the literal \(\Phi_{\theta,F}\) to its nominal derivative \(g_\theta(X)=|\theta|X^{|\theta|-1}/\theta!\) through size five. Inducting on the children, the suffix-to-suffix taps on their actual truthful values cancel the same decoder evaluations in the attachment. For each particular size-five child this proves the exact incoming scalar polynomial \(J_{c_i}g_\theta=c_i^5/\theta!\), not just an approximate stage match. Thus both actual rows at the surviving repeated clock (16 and 17), and both at the deleted pair's clock (13 and 20), have identical true primitives through size-five inputs and identical stage profiles through size six before either the lump or the split. The fixed-clock source separates all other suffix labels from these two pairs. For the released rows the size-five preservation induction is independent of \(b\), so those actual stage profiles through size five stay unchanged. The split also preserves every bush moment by equality of the two actual clocks.

In fact the necessary moment gate is **sufficient for the entire short-child subsystem** through order twelve in this ansatz. Let \(\tau\) be a true tree all of whose root children \(\theta\) have size at most five. At every changed suffix row \(i\), its genuine stage value is the product of the child primitives
\[
  c_i^{|\theta|}/\theta!+
       {\bf1}_{|\theta|=5}x_i\gamma_\theta,\qquad
  \gamma_\theta=n\Phi_{\theta,F}.
\]
This formula uses the exact unchanged input vectors through size five and does not depend on the still-unset \(B\). The front values stay unchanged. The nominal product agrees with the correct folded baseline short-child output since its only weight change is at an equal-clock pair. A term linear in \(x_i\) has remaining clock degree \(|\tau|-6\le6\); a term quadratic in \(x_i\) has degree \(|\tau|-11\le1\). There are no terms of degree three in \(x_i\), since three size-five children would require at least sixteen vertices. The paid seven linear and two square moments therefore kill all differences, including multiplicities of identical children. This proves every short-child order read through twelve, in particular full order at least six on the literal parametrized rows. It does not pay a tree with a size-six or larger child. The first unpaid family is the unary order-seven tree \([\theta]\) for each true size-six child \(\theta\), with required raw condition \(b'^{\,\mathsf T}A\Phi_\theta=1/(7\,\theta!)\). In particular the seven-node chain asks \(b'^{\,\mathsf T}A^6\mathbf1=1/7!\). The size-six source itself is a genuine short-child stage vector, known once the release is chosen; these first unpaid reads use an additional application of the actual strict suffix. At fixed split and amplitude they give affine constraints in \(B\), but neither those nor the later nested reads are solved here.

The old equal-clock shear is not an order-preserving gauge for this release. For at least one size-five child \(\theta\), the true primitive values \(v_{16},v_{17}\) differ by \(\gamma_\theta\Delta\ne0\). If a causal pair shear \(S\) leaves row 16 fixed and mixes row 17 as \(\sigma\) times row 16 plus \(1-\sigma\) times row 17, with \(1-\sigma\ne0\), then
\[
 ((Sv)^{\odot2}-S(v^{\odot2}))_{17}
 =-\sigma(1-\sigma)(\gamma_\theta\Delta)^2 .
\]
For a nontrivial shear this is a genuine nonzero size-eleven \([\theta,\theta]\) profile defect: the conjugated child profiles themselves agree with the shear through size five, since all children in their construction have unchanged equal-pair primitive values. Under the accompanying weight transformation it is read by the nonzero later weight \(b'_{17}/(1-\sigma)\). Thus the size-six release is not brought back into the fixed-weight veto merely by that previously valid protected-profile normalization.

No higher suffix tap has been solved and none of the four rays is a tableau certificate. This is a written transfer of the exact fixed-split sign result and short-child proof; no additional arithmetic was run.
