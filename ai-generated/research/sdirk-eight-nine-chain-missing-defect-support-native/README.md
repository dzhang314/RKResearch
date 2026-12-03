# A missing full-chain head forces four specific nonzero quadratic defects

Over a field of characteristic zero, let the lower triangular tableau \(A,b\) have order at least eight, at most ten stages, and common nonzero diagonal \(g\). Assume the original strict graph contains a nine-edge path terminating at an individually nonzero output weight. Its ordered vertices \(p_0,\ldots,p_9\) are all the physical stages. With the genuine forward and signed accelerated heads \(H,R\) from the [preceding complete four-row result](../sdirk-eight-nine-chain-missing-weight-blocks-native/README.md), set
\[
 d=2Ac-c^2,\qquad d'=2A^\top((1-c)b)-(1-c)^2b,\qquad c=A\mathbf1 .
\]
Products and powers of vectors here are coordinatewise. The vectors called **D2** and **signedSecond** in Lean use twice the conventional quadratic-defect normalization.

* If \(H_{p_3}=0\), then \(d_{p_j}\ne0\) for \(0\le j\le3\).
* Under that same front loss, **if also** \(b_i d_i=0\) for every original stage, then the four individual weights \(b_{p_0},\ldots,b_{p_3}\) vanish. The hypothesis is pointwise, not the single scalar moment \(b^\top d=0\).
* Separately, if \(R_{p_6}=0\), then \(d'_{p_j}\ne0\) for \(6\le j\le9\). The conclusion concerns the true signed defect, not a componentwise multiple of the ordinary defect asserted without proof.

The native endpoint **RKResearch.Certified.Graded.DepthNine.original_missing_defects** obtains one physical frame from the actual tableau and its path and proves all three implications on that frame. There is no assumption or conclusion of undetected defects on the whole width-ten chart. This packet does not exclude either hypothetical loss or the nine-edge branch.

## Physical calculation

Orient the four sites from the chosen end. Set \(z=\mathbf1,\ M=A-gI,\ h=c-g\) forward, or \(z=b,\ M=(A-gI)^\top,\ h=1-c-g\) in reverse physical order. At a missing head, write \(t\) for that end's shift, so \(t/g\) is one or two. The checked block has \(h_j=jt,\ M_{jk}z_k=tz_j\) at all six strict positions \(k<j\); the seed is \(Mz=hz\). Thus
\[
 (M^2z)_j=\binom{j}{2}t^2z_j,\qquad
 (g^2z+2ghz+2M^2z-h^2z)_j=(g^2+jt(2g-t))z_j
 \quad(0\le j\le3).
\]
The first scalar factor is \((j+1)g^2\) when \(t=g\), or \(g^2\) when \(t=2g\). Each is nonzero. The four seed coordinates are all nonzero: they are ones forward and previously proved individually live at the signed end. For the actual identification of defects, use the original \(c=A\mathbf1\) forward and the paid signed first relation \((A-gI)^\top b=(1-c-g)b\) in reverse. The proof does not divide by an individual weight or form a normalized reflected tableau.

## Replay

The independent comparator evaluates the displayed original ordinary and transpose expressions *before* recentering. It includes arbitrary or zero formal shifts, four-site profiles with zero seeds, and full strict arrays implementing all 16 patterns of vanishing early weights. They are controls for the local mathematics, not whole-tableau order-eight examples.

~~~sh
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -B replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > native-actual.txt
cmp native-actual.txt native-exact.txt
~~~

The source and separate nine-theorem importer passed on Lean 4.36.0 with only standard axioms and no new diagnostics. The exact public ancestor warning allowance and 30-second serial cap are unchanged.
