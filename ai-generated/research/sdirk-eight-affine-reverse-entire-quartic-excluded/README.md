# Nine-site one-defect chart: affine T forces deg S=5

Over a characteristic-zero field take a strict ten-stage SDIRK tableau of order at least eight. Physical stage one is its only nonzero quadratic defect, and the nine nonfirst physical clocks are pairwise distinct. Among them there are either **nine individually nonzero ordinary weights**, or **eight and one additional ordinary-silent stage with nonzero actual reverse read**. For the original nine-site interpolants, **deg T=1 implies deg S=5**.

The [nine-site moment proof](../sdirk-eight-silent-one-nine-site-pade/README.md) gives S≠0 and deg S≤5. When deg T≤1 its fourth scalar probe implies that deg S≤4 forces S to be proportional to the fourth shifted Legendre polynomial L. In that alternative, split first as follows:

1. If the only further ordinarily silent stage is the actual eighth, use the [weight-independent low-degree silent-eighth theorem](../sdirk-eight-low-reverse-degree-quartic-weight-independent-eighth/README.md). No inverse of b₈ is taken. Otherwise the actual eighth, ninth and tenth are ordinarily active; a silent seventh or other reverse-live silent site is still allowed.
2. A shared root of the affine T and quartic S is excluded by the [marked Gauss argument](../sdirk-eight-affine-reverse-marked-gauss-quartic-excluded/README.md). For coprime T,S, [terminal contact](../sdirk-eight-affine-reverse-coprime-quartic-terminal-gauss-excluded/README.md), [nonterminal contact with star rear](../sdirk-eight-affine-reverse-quartic-all-gauss-star-rear-excluded/README.md), and [nonterminal contact with arithmetic rear](../sdirk-eight-affine-reverse-quartic-all-gauss-arithmetic-rear-excluded/README.md) eliminate every physical Gauss contact.
3. On the remaining Gauss-free chart the [literal forward](../sdirk-eight-clean-front-universal-fifth-clock/README.md) and [literal reverse](../sdirk-eight-nine-active-constant-nonunit-quintic-excluded/README.md#the-rear-fixes-the-diagonal-before-the-literal-head-is-used) laws each give two possibilities. Only the actual last-three-row derivation is used from the latter reference, not its constant-T model. These four combinations exhaust the current sector:

| physical forward opener | physical rear | independent exclusion |
|---|---|---|
| star | star | [two original rational projections](../sdirk-eight-affine-reverse-gauss-free-star-star-excluded/README.md) |
| arithmetic | star | [entire quadratic coefficient field](../sdirk-eight-affine-reverse-gauss-free-arithmetic-star-excluded/README.md) |
| star | arithmetic | [both fifth laws and their original exceptional fields](../sdirk-eight-affine-reverse-gauss-free-star-arithmetic-excluded/README.md) |
| arithmetic | arithmetic | [full generic diagonal and the original degree-72 exceptional gcd](../sdirk-eight-affine-reverse-gauss-free-arithmetic-arithmetic-excluded/README.md) |

Thus the quartic alternative is impossible. The argument does not assert that quintic tableaux exist, nor does it eliminate them. Repeated nonfirst clocks, further nonzero quadratic defects, other output supports, a further reverse-silent site, and deg T=2 are not included. There is no change to the real minimum interval **10–11**. This ledger joins source results; it makes no claim of a new end-to-end Lean tableau proof. Run `python -Bu audit.py` to verify the named source manifests and the full coverage list.
