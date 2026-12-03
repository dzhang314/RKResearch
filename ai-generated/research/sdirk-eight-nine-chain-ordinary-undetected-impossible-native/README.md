# The pointwise-undetected ordinary quadratic cannot accompany a lost ordinary head

Let \(A,b\) have native rooted-tree order at least eight over any characteristic-zero field, \(s\le10\), lower triangular \(A\), and a common nonzero diagonal \(g\). Suppose the original strict graph has a nine-edge path ending at an individually nonzero output weight. Let \(H\) be the genuine ordinary head on its ten physical vertices \(p_0,\ldots,p_9\), \(c=A\mathbf1\), and \(D_2=2Ac-c^2\). The native endpoint **Frame.original_undetected_front_live** constructs its actual frame and proves
\[
 H_{p_3}=0\quad\Longrightarrow\quad
  (b_i(D_2)_i)_{i=1}^s\ne0 .
\]
Equivalently, if that *whole vector* vanishes, then \(H_{p_3}\ne0\). This is not an unconditional assertion of detection at either end, of any individual weight being nonzero, or of impossibility of a nine-edge path.

## Physical proof

At a lost ordinary head the [original four defects](../sdirk-eight-nine-chain-missing-defect-support-native/README.md) are nonzero. Pointwise undetection therefore kills their four original weights. The [three actual recovered singleton clocks](../sdirk-eight-nine-chain-opposite-clock-grids-native/README.md) and the opposite opening give the other six sites
\[
 a,\ a+d,\ a+2d,\ 1-g-2gY,\ 1-g-gY,\ 1-g,
\]
where \(Y\) is the true opposite normalized shift, \(d=c_{p_5}-c_{p_4}\) is one common spacing, and \(a=2g\) or \(a=g\) according to the [original phase](../sdirk-eight-nine-chain-short-diagonal-cover-native/README.md). The actual two-hop read used to unscale these clocks is nonzero. No individual mass is divided out and no distinctness is required.

If \(P\) is the product of the six monic nodal factors, ordinary order-eight quadrature forces \(\int P=\int XP=0\). The two resulting quadratic polynomials in the *same* \(d\) have vanishing padded determinant even at degree drops. Three undivided minors identify its \(112R\) normalization. The true three-hop read supplies \(m=0\) and the short pencil gives a cubic-or-degree-twelve diagonal factor vanishing in the same field. In each phase the verified integer identities \(Um+VR=T\) and \(pT+qf_3f_{12}=k>0\) are inconsistent with these physical equations. The [original integer witness](../sdirk-eight-nine-chain-lost-six-nodal-rational/README.md) is checked natively in full, not imported as an arithmetic oracle.

## Replay

From this directory, in the repository layout:

~~~sh
python3 -B direct.py | cmp - direct-exact.txt
python3 -B generate.py | cmp - generator-exact.txt
python3 -B replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -B replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > native-actual.txt
cmp native-actual.txt native-exact.txt
~~~

A separate fresh importer checks fourteen endpoints on Lean 4.36.0 with only standard axioms. The complete source graph and exact comparison controls are recorded; twenty bounded arithmetic modules can also be regenerated elsewhere with `generate.py --out /fresh/directory`. Both original phase identities and the terminal actual-order proof are warning-clean.
