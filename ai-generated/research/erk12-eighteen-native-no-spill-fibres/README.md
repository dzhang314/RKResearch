# The no-spill fibre guard on the actual sharp width-eighteen tableau

Assume original strict `Fin 18`, ordinary `HasOrder 12`,
actual \(f_6=7\), and a characteristic-zero field.
Write \(B=\operatorname{diag}(b)\), \(Y=I-C\), \(h=2(bY)A-bY^2\).
The separate no-living-spill premise is just the one-way inclusion
\[
                    BF_6\subset B(F_5+YF_5).
\]
The ordinary-clock spread is equivalent since \(Y=I-C\).
No claim is made here that the original tableau must satisfy
that premise.

The paid mixed image is \(BF_5\subset\operatorname{Ann}E_6=hP_3(Y)\).
Thus under no spill every pure weighted grade-six column has a
representation by the same actual weighted polynomial range.
Writing out the ordinary nominal grade-six column, the literal
living reads on one reflected clock \(y\) are of the form
\[
                        a+P(y)\,h_i/b_i .
\]
If there is an \(h\)-active raw physical row on this fibre, its
\(b_i=0\) forces \(P(y)=0\). The ratios are used only when
the particular physical \(b_i\) is nonzero.

At two distinct actual living peers, the ratios must be unequal;
otherwise \(e_i-e_j\) is a nonzero one-clock annihilator of \(E_6\).
There is no such row in the
[sharp backward band](../erk12-eighteen-native-sharp-reverse-band/README.md).
The same contrast with \(P(y)=0\) shows that **every raw peer
at a doubled living clock is \(h\)-silent**. Consequently a local
\(h\)-pool at such a double carries no missed raw contribution.
Finally, three living peers would give the nonzero physical
contrast with coefficients \((r_j-r_k,r_k-r_i,r_i-r_j)\)
on the peers, where \(r_i=h_i/b_i\). It kills both local features
and is again a forbidden localized annihilator.

These are actual fibre premises for the
[three-pool suffix proof](../erk12-eighteen-f6seven-universal-nospill/README.md#1-the-strengthened-three-pool-bound).
This packet does not yet assert either a suffix quotient or the
contradiction of the no-spill chart.

## Replay

Direct public import: `ERK12WidthEighteenReverseBand`. With
that module and its predecessors on LEAN_PATH:

    lean -j1 -M2200 -o ERK12WidthEighteenNoSpillFibres.olean ERK12WidthEighteenNoSpillFibres.lean

Verified without diagnostics in 29.5 seconds at the pinned
Lean 4.36.0 compiler 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
All five printed endpoints use just `propext`,
`Classical.choice`, and `Quot.sound`.
