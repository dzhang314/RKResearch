# The two order-paid squares of the original delayed column

No detection assumption, shape, rank, triangularity or diagonal nonvanishing is needed here. Take any finite original tableau over a characteristic-zero field satisfying rooted-tree order eight, and any \(g,x\). Write \(N=A-gI\), \(C=\operatorname{diag}(A\mathbf1)\), \(e=(C-xI)N^2\mathbf1\) and \(f=N^3\mathbf1\). The normalized column in this packet is

\[
 r=(8!)^2\big[(b^TN^7\mathbf1)e-(b^TN^4e)f\big].
\]

No quotient by a tableau-dependent number is used to construct \(r\). For \(g\ne0\), put \(j_i=(1-g-c_i)/g\). The native theorem `physical_square` computes \(\sum_i b_i r_i^2 j_i^k\) for \(k=0,1\) by an explicit scalar recursion `Ksquare` in \(g,x,k\). With Lean's total division the formal equality also holds at \(g=0\). No \(k=2\) square is claimed.

The reusable theorem `product_trace` tests two input words \(u,v\), followed by a common output word \(w\). A letter either applies \(A-aI\) or multiplies by \(c_i-a\). Orders are paid by \(1+|u|+|v|+|w|\), not by multiplying linear functionals. To see why, normalized tree columns multiply by joining their roots; trees of orders \(n,m\) then have order \(n+m-1\). An arbitrary stage-space linear functional with a known trace on normalized trees can be moved across a whole affordable word. Apply this once with each of the two input words. The module `GradedShiftedSquareTrace` polarizes the square of a difference of two such columns before invoking this product rule.

The exact comparator evaluates the scalar term recursively, with no tree expression or coefficients from the Lean definition supplied as input. In each entire original [two-donor algebra](../sdirk-eight-depth-seven-undetected-two-donor-products/README.md), it compares both answers with that archive's independently integrated polynomial squares. Neither a real embedding nor a modular projection is selected. This is not the arithmetic two-donor exclusion and is not, on its own, a stage-count bound.

```sh
D=ai-generated/research/sdirk-eight-depth-seven-original-delayed-square-trace-native
python3 "$D/direct.py" --repo "$PWD" > "$DIRECT"; cmp "$DIRECT" "$D/direct-exact.txt"
python3 "$D/replay.py" run --lean "$LEAN" --mathlib-path "$MATHLIB_LEAN_PATH" --build "$EMPTY_BUILD" > "$NATIVE"
cmp "$NATIVE" "$D/native-exact.txt"
```

The only inherited compiler warning is pinned to the established `GradedProducts` source. All four new proof modules and the seven-theorem separate importer were warning-clean on Lean 4.36.0.
