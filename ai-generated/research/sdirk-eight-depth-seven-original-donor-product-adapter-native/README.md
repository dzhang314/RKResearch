# Both original donor products, without removing collisions

Work over a characteristic-zero field. For an order-eight width-at-most-ten lower-triangular tableau with common nonzero diagonal, the detected depth-seven branch has already been eliminated in [a native endpoint](../sdirk-eight-depth-seven-detected-four-moment-closure-native/README.md). The remaining source-only branch has an original [two-donor algebraic exclusion](../sdirk-eight-depth-seven-undetected-two-donor-products/README.md). This packet supplies the entire **native physical implication** for that exclusion. It does not by itself instantiate either algebra file in Lean.

For each of the two phase points (the degree-seven point includes its **unselected** middle quadratic), the precise remaining scalar interface is `CaseClosed`: a file of the four contact values, fixed mass ratios and inverses satisfying `FileValid`, followed by incompatibility of the two raw residuals at \(t,2-t\). Under these two scalar premises, `eight_of_original_files` returns a genuine eight-edge path ending at a nonzero original output. This is conditional; it does not yet imply the depth-eight or depth-nine stage exclusions.

The physical reconstruction uses all five original late rows even when two clock values coincide. Take \(m=b r,\ n=bU,\ q=br^2\), with \(r\) and the two square reads as in the [original delayed-square packet](../sdirk-eight-depth-seven-original-delayed-square-trace-native/README.md). The ordinary moments of \(m\) are paid through index four, those of \(n\) through index three, and those of \(q\) through index one. \(V_4\) is a freely computable **reference**, never an assumed fourth moment of \(n\). Signed tests give the individual middle ratios using [two original contacts](../sdirk-eight-depth-seven-undetected-two-contacts-native/README.md); no quotient by an output is used.

Write \(F(s)=s(s-X)(s-Z)\), \(F_i(s)\) the product of the other two fixed factors, and \(B_i,D_i\) the corresponding four-factor reads. On the actual tableau \(B_i=m_i(t-a_i)(v-a_i)F_i(a_i)\) and \(D_i+\lambda=n_i(t-a_i)(v-a_i)F_i(a_i)\). The first interior ratio gives \(\lambda=k_1 B_1-D_1\) even at a collision; only the nonzero origin cardinal is canceled. With the resulting three fixed-square ratios, each of \(M,V,H\) is exactly \(F(t)(t-v)\) times the associated original \(m_t,n_t,q_t\). Therefore \(HV-U(t)M^2=0\), directly from \(q_t n_t=U(t)m_t^2\). Swapping the two literal donor rows proves the other vanishing. The native proof never divides by \(F(t),t-v\), an individual output, or a donor/fixed separation.

```sh
D=ai-generated/research/sdirk-eight-depth-seven-original-donor-product-adapter-native
python3 "$D/direct.py" > "$DIRECT"; cmp "$DIRECT" "$D/direct-exact.txt"
python3 "$D/replay.py" run --lean "$LEAN" --mathlib-path "$MATHLIB_LEAN_PATH" --build "$EMPTY_BUILD" > "$NATIVE"
cmp "$NATIVE" "$D/native-exact.txt"
```

`direct.py` tests known literal original masses rather than inferring a tableau from scalar output. Its rational fixtures include zero individual outputs, coincident fixed/donor labels, and an unobservable free fourth mass. The native theorem covers arbitrary field elements under the stated hypotheses, not just these controls.
