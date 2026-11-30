# Exact literal width-sixteen equality frame at shift one

Assume a strict explicit `Fin 16` tableau over a
characteristic-zero field and actual `WeightedNative.HasBetaOrder 1 r`
with \(11\le r\). No ordinary order is assumed on this row.
`beta_one_eleven_width_sixteen_frame` proves
\[
 \dim F_5=5,\qquad \dim E_5=11,\qquad b_{16}\ne0 .
\]
All coordinates are physical (one-based here).
The first two ranks use the independent
[weighted midpoint](../erk12-weighted-eleven-native-midpoint/README.md)
and [reverse room](../erk12-weighted-eleven-native-reverse-room/README.md).
The actual last coefficient is nonzero: if it vanished, the same
literal weighted order would survive on the first fifteen rows,
contrary to the separately proved weighted lower floor sixteen.

Use \(Y=I-\operatorname{diag}(c)\),
\(D_1=2bA-bY\) and \(D_2=3(bY)A-bY^2\).
Let \(L_4\) be the actual two-seed reverse space
`betaBack T w 1 4`. Both branches are in the same result:

- If \(D_1=0\), then \(c_{16}=1\) and
  \(L_4=\operatorname{Ann}(E_5+\mathbb K e_{16})\).
  The paid extra axis is independent of \(E_5\), tested by the
  shift-two Gram. The reverse chronology kills that axis.
- If \(D_1\ne0\), then \(c_{16}\ne1\) and
  \(L_4=\operatorname{Ann}(E_5)\).
  Otherwise every paid reverse row would vanish at position
  sixteen and the original endpoint axis would belong to \(E_5\),
  contradicting the same weighted separation.

There are no numerical clock multiplicity assumptions in this frame.
The equality of spaces is a rank equality on the **actual** tableau,
not a choice of a space with the same dimension. This does not
rule out either branch. The next requirements for the written
sixteen-stage exclusion are one genuinely late positive weighted tap,
the exact budget-five fourth-tap vanishing (zero-top and visible-top
branches), charged-clock delay and the weighted Newton reweighting
or terminal-hyperplane contradiction. The current lemma alone
cannot instantiate `NoBetaElevenWidthSixteen`.

## Replay

Direct public import: `ERK12BetaElevenReverseRoom`. Build the
stock Gram data, pinned Midpoint and then ReverseRoom first,
putting their OLean directories and the repository-pinned public
project and Mathlib roots on LEAN_PATH.

    lean -j1 -M2200 -o ERK12BetaElevenReverseFrame.olean ERK12BetaElevenReverseFrame.lean

Verified without diagnostics in 11.8 seconds on repository-pinned
Lean 4.36.0 compiler 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The printed endpoint uses only `propext`, `Classical.choice`
and `Quot.sound`. No exact compiler arithmetic is added.
