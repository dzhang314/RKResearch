# Two different uses of the last weighted control

These are **separate strict real order-ten tableaux** on the same certified quartic terminal-zero Jacobi mesh. Each keeps all 1,205 original weights through order ten, all canonical \(D_0,\ldots,D_4,N\) identities, the live terminal mirror tap and zero rough-extension value there, and all 180 genuine \(5+6\) weighted double-error products. Each uses the final free weighted coefficient for a different ordinary single-error equation. The equations are **not claimed to hold together**.

## Repair A: the first literal order-eleven failure

Set \(H=ET^3K\), let \(\tau\) be the size-six bush and \([\tau]\) its extension. The first failing original weight of the all-paired quartic tableau is the root with \([\tau]\) and three leaves. For that root the normalized residual is exactly
\[
                          42\,D_3 BH .
\]
Indeed the actual compensated source of \(\tau\) is \(-H\) modulo \(E(KP_2)\). The extension multiplies its \(B\)-term by six and adds a head cubic in the already annihilated polynomial space. Lower marked terms are exact here by the literal adjoints; the leading term of the three-leaf factor \((1-T)^3\) contributes the remaining factor \(-7\). This is an identity for the original root before fitting, and is separately checked by the outward replay.

Use the available linear direction to set \(D_3 BH=0\). The replay verifies the old failure is now exactly zero and still confirms all 180 paired \(5+6\) products. It passes **1,570 of the 1,842** original size-eleven weights. The now first missing weight is the root with three leaves and the twice-extended size-five bush, residual \(-0.00759610803174541913\ldots\); thus this remains strict order ten. For later work this next root separates the \(EJK,L\) parts of the actual size-six space from the already repaired short size-six direction.

Standalone source: `erk12-f5-terminal-zero-Jacobi-quartic-first-order11-repair-20261204.py`.

## Repair B: complete short/medium \(5+6\) roots at order twelve

Instead spend the same final degree of freedom on \(D_5 H=0\). For a size-six child with no immediate size-five child, its actual discrepancy lies in \(E(KP_3)+\mathbb R e_r\): this covers the seven short size-six trees and the four with a size-four child and one leaf. Their only further degree-five marked component after the earlier moments is precisely \(H\), so the linear equation pays the missing single-error term. The other single-error term is a size-five primitive with a six-leaf mark and is already exact by the \(L\) moments and scalar degree-eleven precision.

All **99 full order-twelve original roots** with one size-five child and one of these eleven size-six children now pass both normalized and unscaled recursion. The remaining 81 mixed roots have their double-error products paid, but not thereby their full conditions. Ordinary order eleven still fails: the earlier bush-extension/three-leaf root has nonzero normalized residual \(+0.00097145076415055855\ldots\).

Standalone source: `erk12-f5-terminal-zero-Jacobi-quartic-99-full-order12-20261204.py`.

A joint continuation must keep both \(D_3BH\) and \(D_5H\) visible as separate exact conditions while varying the scalar geometry. A one-equation weighted retune on this fixed scalar mesh cannot be presented as a joint repair.