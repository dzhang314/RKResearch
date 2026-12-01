# Erratum: the physical horizon in the ERK12 truthful-average proofs

The published pure-cubic, truthful-average proof omitted a scale in a mixed leaf equation. The three affected packets are [the consecutive case](../erk12-f8-four-shared-truthful-average-veto/README.md), [the interleaved case](../erk12-f8-four-shared-interleaved-truthful-veto/README.md), and the [terminal shared-stage dispatch](../erk12-f8-four-shared-terminal-veto/README.md).

Write $p_{\rm phys}$ for the physical reverse abscissa of the rough pair and normalize the local reverse variable by $Y_{\rm phys}=p_{\rm phys}Y$. The actual primal leaf is $1-Y_{\rm phys}=1-p_{\rm phys}Y$, not $1-Y$. Consequently the relation used after normalizing $F(z)=1$ is $F(Yz)=1/p_{\rm phys}$. The old calculation used $F(Yz)=1$, so its exact symbolic checks did not verify the physical equation.

The [verified replacement](../erk12-f8-four-shared-truthful-horizon-correction/README.md) has horizon $\tau=1/p_{\rm phys}$ and leading residual proportional to $\tau+2$. It restores the affected pure-cubic truthful-average exclusions for $p_{\rm phys}\ne-1/2$ under their stated guards. The exterior value $p_{\rm phys}=-1/2$ remains unresolved; the normalized high test used in the replacement vanishes there. Therefore the terminal dispatch is not exhaustive at that value.

This correction does not affect the independent-action or nonzero-dependent-action calculations, for which the relevant normalization has $F(z)=0$. It does not affect the terminal dark cardinal contradiction in physical coordinates, the exact order-eleven tableau checks, or the overall real ERK12 stage bounds. The previous arithmetic replays are preserved as historical calculations; their success is not a verification of the withdrawn conclusions.
