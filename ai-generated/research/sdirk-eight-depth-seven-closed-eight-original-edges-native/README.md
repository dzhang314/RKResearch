# Nine increasing original stages are necessary at width ten

**Theorem.** Over any characteristic-zero field, suppose a lower triangular Runge–Kutta tableau has rooted-tree order at least eight, at most ten stages, and one common nonzero diagonal. Then there are nine original stage indices
\[
i_0<i_1<\cdots<i_8
\]
such that every \(a_{i_k,i_{k-1}}\) for \(1\le k\le8\) is nonzero and \(b_{i_8}\ne0\). This is the native theorem `BlindProducts.eight_original_edges` in `SDIRK8ActiveEightOriginal.lean`.

Thus active dependency depth seven or less is impossible, including with silent individual weights or cancellations among different path products. The conclusion is a path of individually nonzero coefficients, not a nonzero entry of a matrix power. It applies without deciding whether a tableau at depth eight or nine exists. Those cases are outside this packet; this is not an end-to-end Lean proof of the sharp real stage minimum eleven.

## Why the phase calculation proves the theorem

The previous physical adapter proves `eight_of_original_files`: in the absence of an active eight-edge path, the detected-defect case is already impossible, while the undetected case must have one of two original phases and satisfy two explicit donor-product equations. The [degree-seven phase](../sdirk-eight-depth-seven-undetected-d7-original-products-native/README.md) was ruled out without selecting a root of its extra quadratic clock equation. This packet proves `BlindFile28.closes` for the other phase, over the full original degree-28 algebra.

The formal calculation identifies the physical \(W,V\) bank, its integrally defined fourth \(V\)-reference, both genuine squares, and all fixed calibration and denominator identities. The origin relation has degree at most two and each unreduced donor expression degree at most six. Three and seven checked original-field evaluations, respectively, prove those identities for every \(t\), including collisions. The two raw expressions at \(t\) and \(2-t\) are the sextics \(A(t)\) and \(B(t)\) in the original witness. The 12 coefficient identities give \(A(T)L(T)+B(T)R(T)=1\), so the physical pair cannot vanish. No individual donor mass, no difference between donor and fixed labels, and no leading coefficient in a free parameter is divided out.

The final implication uses the two completed phase theorems in the original adapter. For arbitrary stage count \(s\le10\), the empty stage type is excluded by the existing nonsingular order floor. For positive \(s\), the shifted path is converted to the nine increasing original indices using only lower triangularity and the common diagonal. All actual order and support hypotheses are visible in the final theorem.

## Exact replay

From the repository root let `$P` be this packet directory. The small entrypoints reuse the prior packet’s checksummed phase-independent programs.

~~~sh
python3 -Bu "$P/generate.py" --repo "$PWD" --emit "$(mktemp -d)" \
  --compare ai-generated/lean/RKCert/ReviewedNative
python3 -Bu "$P/direct.py" --repo "$PWD"
python3 "$P/replay.py" run --repo "$PWD" --lean "$LEAN_436" \
  --mathlib-path "$MATHLIB_PATH" --build "$(mktemp -d)"
~~~

The generator (python-flint 0.9.0, SymPy 1.14.0) reproduces all 79 new arithmetic files. The literal comparator independently checks the existing rooted-integral archive, the coefficient convolution and the new native data at 13 donor coordinates, including all three fixed-label collisions. `first-check.tsv` records time and hash per source. The fresh consumer audits eleven endpoints on Lean 4.36.0; only standard axioms occur. The one previously pinned upstream warning is not suppressed or accepted for any new module.
