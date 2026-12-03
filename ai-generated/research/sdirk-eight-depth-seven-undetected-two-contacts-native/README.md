# Two signed contact moments on the original source-only frame

This is the first native step of the [undetected two-donor product argument](../sdirk-eight-depth-seven-undetected-two-donor-products/README.md), not its final elimination. Work over a characteristic-zero field with a lower-triangular, strict-common-diagonal order-eight tableau of width at most ten. Suppose there is no output-active path of eight strict taps and every literal product \(b_i D_{2,i}\) vanishes. The published [detected-case closure](../sdirk-eight-depth-seven-detected-four-moment-closure-native/README.md) separately obtains the last premise from the others. Fix the actual bilateral frame given by the preceding physical classification.

Write \(h_i=(c_i-g)/g\), \(j_i=(1-g-c_i)/g\), \(Y_i=((A-gI)^{T})^2 b|_i/g^2\) and \(\kappa(j)=1+2j-j^2\). Let \(U_i=(h_i^2-2h_i-1)(h_i-h_2)(h_i-h_3)\), where the subscripts 2 and 3 here mean the two first interior singleton sites. No condition on equality of abscissae not already proved is imposed.

* The two normalized shifts on the actual distinct upper donors are nonzero and sum to 2. Hence the second donor really realizes \(2-t\). These factors do not assert separation from the fixed middle sites.
* The original two signed tests against \(U\) and \(jU\) lie within the actual order budget: the ordinary columns have grades four and five; the signed quadratic annihilates both. At the ordinary source, both \(b\) and \(Y\) vanish. At the four remaining early rows, \(U\) vanishes. At the signed source and its two upper neighbors, \(Y\) vanishes.
* Consequently \(U_iY_i\) is supported on the two true middle singletons \(i_5,i_4\). For \(k=0,1\), the native endpoint proves
  \[
    \sum_i b_i U_i\,\kappa(j_i)j_i^k+
    2\big(U_{i_5}Y_{i_5}j_{i_5}^k+U_{i_4}Y_{i_4}j_{i_4}^k\big)=0.
  \]
  This is the physical contact calibration before solving a two-by-two system or using its nonzero arithmetic. There is no division by an output weight.

The three new proof sources and separately compiled eight-theorem consumer are indexed by `SOURCE-SHA256SUMS`. A cold Lean 4.36.0 run from the repository with standard Mathlib paths but **no pre-existing project objects** is:

```sh
D=ai-generated/research/sdirk-eight-depth-seven-undetected-two-contacts-native
python3 "$D/replay.py" run --lean "$LEAN" --mathlib-path "$MATHLIB_LEAN_PATH" --build "$EMPTY_BUILD" > "$OUTPUT"
cmp "$OUTPUT" "$D/native-exact.txt"
```

The only inherited warning comes from the pinned public `GradedProducts` file, exactly as on the previous proof. All new files are warning-free. This packet does not alone rule out depth seven or address paths of eight or more taps.
