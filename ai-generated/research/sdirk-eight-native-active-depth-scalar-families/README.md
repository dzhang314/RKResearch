# Every needed one- and two-mark scalar is paid by ordinary native order eight

These three small native modules are the complete family of `HasOrder 8 A b` scalar targets for the [seven-edge active-path theorem](../sdirk-eight-stage-ten-active-depth-at-least-seven/README.md) over a characteristic-zero field. They import the [prior physical diagnostic](../sdirk-eight-native-active-depth-graph-diagnostic/README.md); those two already checked members are shared, not redefined. The proofs evaluate the physical words through the [generic native scalar transfer](../sdirk-eight-native-scalar-word-transfer/README.md) and normalize in the coefficient field. No graph hypothesis is used here.

Write `N=A−gI`, `C=diag(A 1)`, `asix(g,r)=6g+r(1−2g)` and `mark_r=6C−asix(g,r)I`. `L,M,P` are the explicit integer polynomials in `SDIRK8PhysicalWordDefs`. For the original field and the actual tableau the 19 exports give:

* `tall7`: `40320 bᵀN⁷1=L`, and `tall6`: `5040 bᵀN⁶1=M`.
* For all seven `r` from 0 to 6, `241920 bᵀN^{6−r}CN^r1 = 8 asix(g,r) M+(6−2r)L`.
* For each of the ten pairs `0<r<t<6`, `40320 bᵀN^{6−t} mark_t N^{t−r−1} mark_r N^r1 = r(6−t)P+4(3−r)(3−t)L`. For adjacent indices both marks act on the same physical stage. The endpoint values are not needed in this native family.

The `PublicConsumer.lean` listing imports all of these results. `sh check.sh` uses the pinned 4.36.0 compiler and a `LEAN_PATH` containing the compiled diagnostic, curated ancestors, Mathlib and packages; the scripts in both packets create separate output trees. A fresh canonical `lake build` of the three modules in `build-order.txt` uses the same public dependencies. For Python controls see the two independent stdlib replays in the source theorem. The three modules do not, by themselves, assert the entire physical graph argument or improve the unrestricted stage minimum.
