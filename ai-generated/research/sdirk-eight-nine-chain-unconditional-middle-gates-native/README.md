# A true two-site pencil and the fourth clocks of a nine-edge order-eight chain

**Theorem.** Let \(A,b\) be a lower triangular Runge–Kutta tableau over any characteristic-zero field. Suppose it has order at least eight, at most ten stages, a common nonzero diagonal \(g\), and a nine-edge path of strict nonzero taps ending at an individually nonzero output weight. Number the resulting ten stages \(0,\ldots,9\) in chronological order, and write \(t=c_1-g\) and \(u=1-c_8-g\). Three two-by-two determinants defined below vanish, and the strict matrix has a nonzero top-left entry. Independently, if \(t=g\) then \(c_3=2g\); if \(t=2g\) then \(c_3=g\). The same implications hold for \(u\) with \(1-c_6\) in place of \(c_3\). No rank, abscissa-separation, sign or pointwise-weight hypothesis is added.

**Why only two sites enter.** Put \(N=A-gI\), and let \(H,R\) be the actual ordinary and signed accelerated heads from the [original nonvanishing theorem](../sdirk-eight-nine-chain-nine-square-quintics-native/README.md), with \(R\) written as a row. The two columns \(NH,(C-c_3I)H\) vanish below height four; the two rows \(RN,R(C-c_6I)\) vanish above height five. Here \(C\) is the original diagonal clock matrix. Denote the two-column array by \(E\) and the two-row array by \(O\). On the two middle sites, the restriction of \(N\) is strict triangular with a single available entry. Consequently
\[
 \det(T)=0,\qquad [s]\det(B+sT)=0,\qquad [s]\det(K+sT)=0,
 \quad B=OE,\quad K=OCE,\quad T=ONE .
\]
These are direct determinant expansions, even when the restricted rows or columns are dependent or \(c_4=c_5\). Each scalar is an actual paid grade-at-most-eight tree-word combination. In particular \(T_{00}=RN^3H\ne0\); the signed centered clock changes sign when expressed in the local reflected coordinate. The expanded [physical endpoint](../../lean/RKCert/ReviewedNative/SDIRK8NineMiddleWordPencil.lean) uses no separately assumed abstract polynomial model.

**Why a special shift fixes a physical clock.** Use \((M,z)=(N,\mathbf 1)\) on the ordinary side and \((N^\top,b)\) on the signed side. Let \(h\) be the local clock minus \(g\), so \(Mz=h z\), and let \(d=g^2z+2gMz+2M^2z-h^2z\) be the true quadratic defect. The original paid line is \(g^2 h d=(g^2+2gt-t^2)Md\) on the first side, with \(u\) on the second. For shift \(g\) the actual head equals \(g^3(g^2z+gMz-d)\), and \((h-g)H=2MH\). For shift \(2g\) it equals \(4g^3(g^2z-d)\), and \(hH=MH\). At the fourth local row \(MH=0\) by support and \(H\ne0\) by the original head theorem. This gives the asserted clock, without dividing by a stage weight. The [original-node cubic rules](../../lean/RKCert/ReviewedNative/SDIRK8VerticalNodalInputs.lean) cover either special shift, including coincident clocks and zero individual weights: the reflected cubic is multiplied by the original output weight, and is minus the monic cubic of the reflected coordinate.

This is a necessary condition for the nine-edge branch. It does not itself exclude any shift pair or decide the eight-edge branch.

## Replay

From this directory in the canonical checkout:

~~~sh
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo ../../../ | cmp - closure.txt
python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" \
  --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt
~~~

The standard-library control compares the two-site identities and both vertical laws as integer-polynomial identities. Separately it cross-checks literal scalar word expansions against reflected divided-power integration, including singular and coincident fixtures. The native consumer reports twelve results on Lean 4.36.0; the inherited warning is pinned by the runner, and all new sources are warning-free.
