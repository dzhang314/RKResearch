# Strict common nonzero diagonals over general coefficient rings

**Status:** the [prescribed nilpotent conversion](../../lean/RKCert/ReviewedNative/NilpotentBlockRealization.lean) and the [nonnilpotent and reduced-ring lower transfers](../../lean/RKCert/ReviewedNative/NonnilpotentACWordStageFloor.lean) are checked in Lean 4.34.1 and 4.36.0. The asymptotic comparison still uses the written localized explicit upper bound.

Let \(R\) be a nonzero commutative unital ring and let \(p!\) be a unit. Write \(s_E,s_D,s_S\) for the minimum stages of order at least \(p\) for explicit, lower-triangular, and common **nonzero**-diagonal tableaux, respectively. The last class allows nonunit diagonals.

- **Nonreduced rings.** A nonzero square-zero diagonal gives \(s_D(R,p)\le s_S(R,p)\le 2s_E(R,p)\), as in the [original proof](https://github.com/dzhang314/RKResearch/blob/16c356ba5d243399f738d41735ac705f7e63fd4e/ai-generated/research/moenius-nonreduced-sdirk/README.md#proof-by-exact-conversion). Thus this full SDIRK class has uniform \(\Theta(p^{3/2})\) growth. The [localized explicit upper](../moenius-localized-upper/README.md) and [finite upper](../moenius-finite-upper-refinement/README.md) give its asymptotic upper coefficient \(8/3\) and finite upper coefficient \(10/3\). The [current triangular lower](../DIRK-LINEAR-WORD-BOUND.md#asymptotic-and-all-order-coefficients) gives the uniform \(s\ge(3646/498^{3/2})p^{3/2}\) and, for \(p\ge2304\), \(s>p^{3/2}/3-p/4\). These strengthen the [historical lower coefficient](../moenius-asymptotic-lower-refinement/README.md) \(\sqrt2/6\).
- **Reduced rings.** Every nonzero common diagonal is nonnilpotent. The [nonsingular word floor](../../lean/RKCert/ReviewedNative/NonsingularACWordStageFloor.lean) after the field reduction below, and the [diagonal-one all-ring construction](../rational-sdirk-two-order/universal-separated-head/README.md), give the sharp leading constant \(1/8\) for the full SDIRK class. In general the same \(1/8\) applies when the common diagonal is *required* to be nonnilpotent but may otherwise be chosen, even if \(R\) is nonreduced. The upper does not prescribe an arbitrary nonnilpotent diagonal.

These comparisons are uniform over admissible \((R,p)\). They do not imply that a fixed positive-characteristic ring supports arbitrarily large \(p\).

## Exact conversion for a prescribed nilpotent diagonal

Let \(\gamma^r=0\), with \(r\ge1\). Given any \(s\)-stage explicit tableau \((A,b)\) over \(R\), the following \(rs\)-stage lower-triangular tableau has common diagonal \(\gamma\) and exactly the same output elementary weights at **every** rooted tree. If \(\gamma\ne0\), this is a strict SDIRK tableau; all exact-order defects of the explicit source are preserved. No paid denominators are needed for the conversion. The [Lean realization](../../lean/RKCert/ReviewedNative/NilpotentBlockRealization.lean) uses the exponent `r+1` in its parameterization, gives a physical matrix on exactly `Fin (s*(r+1))`, and proves every rooted output equality and the ordinary order equivalence.

Replace stage \(i\) by the consecutive block \((i,1),\ldots,(i,r)\). Every row in this block reads \(a_{ij}\) from the last copy \((j,r)\) of each earlier block \(j<i\). Inside its own block it has diagonal \(\gamma\) and, for \(k>1\), the one predecessor tap \(-\gamma\) into \((i,k-1)\). Give only the last copy \((i,r)\) the output weight \(b_i\).

For each rooted tree \(t\), copy \(k\) has stage elementary weight equal to its explicit model modulo the ideal \((\gamma^k)\). The leaf is immediate. For a child \(u\) of \(t\), the induction hypothesis gives exact earlier-block inputs because their last copies have paid the ideal \((\gamma^r)=0\). At \(k=1\) the internal child read is a multiple of \(\gamma\). At \(k>1\) it is the difference of the two consecutive same-block child weights times \(\gamma\); the difference lies in \((\gamma^{k-1})\), since both child weights agree with the same source value modulo that ideal. Thus each child factor is correct modulo \((\gamma^k)\), and so is their product. This proves the simultaneous assertion at all stages by induction on tree size. The last copy is exact, proving the weighted claim.

Taking any nonzero nilpotent's last nonzero power gives a prescribed nonzero square-zero element for the nonreduced-ring upper. More generally the same argument gives the bound \(r s_E(R,p)\) at an already prescribed nilpotent diagonal of exponent \(r\).

## A nonnilpotent diagonal retains the nonsingular floor

For a nonnilpotent common diagonal \(\gamma\), choose a prime ideal \(\mathfrak p\) disjoint from \(1,\gamma,\gamma^2,\ldots\), and take the fraction field of \(R/\mathfrak p\). The coefficient map preserves the lower-triangular shape and every cleared ordinary condition, and sends \(\gamma\) to a nonzero element of the field. Ordinary order supplies the word-order tests there. The field nonsingular floor gives
\[
                s\ \ge\ \left\lfloor\frac{(p+1)^2+4}{8}\right\rfloor .
\]
No residue field of \(R\) was assumed to retain \(\gamma\): a nonnilpotent nonunit can belong to every maximal ideal. In a reduced ring this argument applies to every admissible nonzero common diagonal, so the diagonal-one upper has the matching leading term for the full class.

The Lean version instead localizes away from the common diagonal. Nonnilpotence makes the localization nontrivial, and the diagonal becomes a unit, so the known nonsingular word theorem applies. The same wrapper works for any diagonal entries that divide a shared nonnilpotent element.

## A simplifying-assumption obstruction over reduced rings

For a consistent lower-triangular tableau with common diagonal gamma,
the simultaneous classical D(1), D(2) assumptions force gamma^(2s)=0.
Define the denominator-cleared defects
```
d1 = b^T A - b^T (I-C)
d2 = 2 b^T C A - b^T (I-C^2).
```
Entrywise expansion gives
```
d2 - d1 (C+(gamma+1)I) = b^T (M-gamma^2 I)
M_ij = a_ij (2c_i-c_j-gamma-1)   (i>j)
M_ij = 0                        (i<=j).
```
If both defects vanish, b^T M = gamma^2 b^T. As M^s=0, this gives
gamma^(2s) b^T=0, hence gamma^(2s)=0 by consistency. This excludes
simultaneous global D(1), D(2) for strict SDIRK over reduced rings,
but not generalized adjoint constructions.
