# Actual paid b- and h-pools of a late sharp ERK12 advance

Consider literal original strict `Fin 18` with ordinary
`HasOrder 12` and \(f_6=7\) over a characteristic-zero field.
For any genuine \(v\in F_6\) whose first twelve physical entries
vanish, the literal \(Av\) is in \(F_7\) and starts at
original physical row fourteen. Its five **possible** successor
slots are the literal rows 14 through 18, even if some of the
actual values happen to be zero.

The [native protected successors](../erk12-eighteen-native-protected-closed/README.md)
earn distinct reflected clocks and nonzero original output weights
at positions 17 and 18. The five ordinary-clock tests on \(Av\)
are paid through tree size twelve, equivalently the first five
reflected clock moments via the original genuine unary taps.
The three \(hY^k\) tests are the already
[paid sharp grade-seven reads](../erk12-eighteen-native-raw-h-kernel/README.md).
Their literal \(h_iY_i^k\) columns are identified pointwise
with the signed \(h\)-pool moments.

The [generic signed protected five-to-three theorem](../erk12-native-protected-clock-pools/README.md)
then kills **every separate** \(b\)-pool and **every separate**
\(h\)-pool of the original \(Av\), including clock zero.
No order on the reverse tableau, projected-spread or living
clock separation premise, or assumed sharp quotient is used.
Turning those two vanishing pools into absence of individual
living taps requires the distinct-live or no-spill fibre guard
in the separate suffix-invariance proof. This does not itself
contradict \(f_6=7\).

## Replay

Direct public imports: `ERK12WidthEighteenProtectedClosed`,
`ERK12WidthEighteenRawHKernel` and `ERK12ProtectedClockPools`.
Compile those outputs with their pinned predecessors on LEAN_PATH.

    lean -j1 -M2200 -o ERK12WidthEighteenLiteralPaidPools.olean ERK12WidthEighteenLiteralPaidPools.lean

Verified in 16.2 seconds without diagnostics on pinned
Lean 4.36.0 compiler 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The three printed theorems use only `propext`,
`Classical.choice` and `Quot.sound`.
