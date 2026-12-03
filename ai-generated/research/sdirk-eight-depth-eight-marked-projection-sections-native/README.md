# A nonzero projection at every strict diagonal

**Native result.** Fix a nonzero diagonal \(g\) in a characteristic-zero field and one of the three middle placements \(m=3,4,5\). Let \(M(g,X,Y)\) and \(K_m(g,X,Y)\) be the [two original marked equations](../sdirk-eight-depth-eight-three-polarized-marked-gates-native/README.md). The padded resultant
\[
P_m(g,X)=\operatorname{Res}_{Y;3,9}\bigl(M(g,X,Y),K_m(g,X,Y)\bigr)
\]
is a nonzero polynomial of degree at most 54 in \(X\). In fact \(P_m(g,3)\ne0\) or \(P_m(g,4)\ne0\). Every simultaneous finite solution \((x,y)\) has \(P_m(g,x)=0\), including when the \(Y\)-leading coefficients of both inputs vanish there.

**Physical scope.** Assume an order-eight lower-triangular tableau on at most ten stages, a common nonzero diagonal, and no nine-edge path ending at a nonzero output weight. One and the same physical eight-edge spine works for every attainable \(m=3,4,5\). At each such placement its ordinary opening ratio \(x=(c_1-g)/g\) is among at most 54 roots of \(P_m(g,\cdot)\); for that \(x\), its signed opposite \(y=(1-g-c_7)/g\) is among at most three roots of the previously proved nonzero cubic. The subscripts refer to spine levels. These are **individual root-set bounds**, not a native multiplicity-weighted count of ordered pairs. The stronger joint count of 54 distinct pairs has a [separate written proof](../sdirk-eight-depth-eight-three-polarized-marked-gates-native/README.md). No placement, diagonal, or tableau is excluded by the present theorem. No positivity, nonzero interior weights, or middle-clock distinction is assumed. A nine-edge path and an interval not meeting the three middle levels are outside the physical conclusion.

## Why these particular sections suffice

The determinant has 12 columns. In the original polynomial ring the three shifted columns from \(K_m\) have \(X\)-degree at most 9 per entry, and the nine from \(M\) have degree at most 3. Expanding the determinant therefore gives \(3\cdot9+9\cdot3=54\), with no exact-degree requirement. Ring-homomorphism compatibility specializes the *same padded matrix*. At an actual common root a Bézout combination with constant term equal to the padded determinant proves its vanishing; this direction uses only upper degrees.

The converse needed at a **test section** must exclude a spurious common point at infinity. For \(k=3,4\) we construct the following exact identity over \(\mathbb Z[g,Y]\):
\[
M(g,k,Y)\,U_{m,k}(g,Y)+K_m(g,k,Y)\,V_{m,k}(g,Y)=r_{m,k}(g).
\]
Here the \(Y\)-degrees of \(U,V\) are at most 8 and 2. Their twelve product coefficients are checked separately. Ten original integer values \(Y=0,\dots,9\) identify the degree-at-most-nine gate used in this identity; characteristic zero ensures these evaluation points are distinct. The full original section determinant has degree 90 in \(g\) and is a nonzero integer multiple of \(r_{m,k}\), as also verified by independent integer elimination.

Put \(h_{m,k}(g)=r_{m,k}(g)[Y^3]M(g,k,Y)\). For each \(m\), a second **unlocalized integer identity** reads
\[
\alpha_m(g)h_{m,3}(g)+\beta_m(g)h_{m,4}(g)=c_m g^{18}.
\]
The positive integer \(c_m\) has bit length 11768, 8603 or 10243, in increasing placement order. Thus at least one test section has both a nonzero Bézout target and a full cubic leading coefficient at this actual \(g\). Coprimality gives a nonzero ordinary resultant there. Padding the other input back to degree nine multiplies it by a power of the full cubic's nonzero leading coefficient. This proves nonvanishing without requiring a full degree-nine gate, without evaluating a physical \(x\) at 3 or 4, and without reducing a single physical parameter modulo a prime.

## Replay

Set S to the canonical ai-generated/lean/RKCert/ReviewedNative directory. The arithmetic scripts require python-flint.
~~~
python3 -B arithmetic.py | cmp - arithmetic-exact.txt
python3 -B generate.py --check "$S" | cmp - generation-exact.txt
python3 -B direct.py --sources "$S" | cmp - direct-exact.txt
python3 -B replay.py plan --repo "$REPO" | cmp - closure.txt
python3 -B replay.py run --repo "$REPO" --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$NEW_EMPTY_DIR" > actual.txt
cmp actual.txt native-exact.txt
~~~
The arithmetic route reconstructs the original divided-power words, interpolates candidate Bézout coefficients, then multiplies them out exactly. The independent comparator instead reads the actual Lean integer tables and checks both coefficientwise identities, the exact full determinant, and the guarded gcd from scratch. The separate Lean 4.36.0 consumer audits thirteen endpoints; the only pre-existing warning and tactic hint are pinned in predecessor sources.
