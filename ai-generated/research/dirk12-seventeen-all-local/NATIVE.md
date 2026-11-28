# End-to-end Lean proof for every admissible local ring

The checked theorem `RKResearch.Certified.DIRK12AllLocal.exact17`
gives an exact order-twelve, width-17 DIRK tableau over **any**
local commutative ring inverting $12!$. Neither a field
structure nor Henselianity is assumed. Lower triangularity and
the diagonal receipts $A_{00}=0$, $24 A_{11}=1$ are part of
the theorem.

The two new localization modules kernel-check the actual
[13/23 literal](local13-23.json) and [17 literal](local17.json).
A graded integer flag supplies the complete rooted order
conditions for each; no interpolation weights or denominators
of flag basis vectors are implicitly inverted in the target.
The checked bush and mixed order-13 defects preclude order
thirteen by explicit integer Bézout identities. Their
corresponding reduced numerator pairs are
$$
(-6260017124237240289259,\ 46950135144106121272013),
\qquad (41046571,\ -105209417).
$$

The portfolio theorem adds the two previously checked rational
tableaux. It computes the four-way gcd $1032727449600$ and proves
that it divides $(12!)^3$. Repeated application of the local
unit lemma chooses an invertible denominator. This is existence
from four fixed choices, not the assertion that one of those
choices has all coefficients in $\mathbb Z[1/12!]$.

Run `bash replay-native.sh` from this directory to regenerate
and compare both flag data files, build the modules, and check
the separately typed import. The complete proof checks on
**Lean 4.36.0** with pinned Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Its only axioms
are `propext`, `Classical.choice` and `Quot.sound`. The
standalone Init arithmetic receipt is checked separately on
4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The clean-ring
decomposition and Zariski base-change statements in the
[arithmetic write-up](README.md) are mathematical corollaries,
not claims of additional native endpoints.
