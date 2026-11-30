# Native shift-one order-eleven rank room and sixteen-stage floor

This is a theorem about actual `WeightedNative.HasBetaOrder 1 r`
with \(r\ge11\), not about ordinary order or a hypothetical reverse
tableau. It applies to every nonempty strict explicit tableau over
a characteristic-zero field and does not restrict the signs of the
physical output weights or the numerical clock multiplicities.

For any weight shift \(m\), the two genuine adjoint seeds are
\[
   D_1=(m+1)bA-bY,\qquad D_2=(m+2)(bY)A-bY^2 ,
\]
where \(Y=I-\operatorname{diag}(c)\). The existing two-seed
`betaBack` uses these rows, transpose advance, and multiplication
by the actual reflected clock. The reusable paid inclusion here is
\(\beta\mathrm{Back}_n\le\operatorname{Ann}(E_j)\) for
\(j+n+2\le r\). Each consecutive reverse grade grows while paid:
an invariant plateau under the actual strict transpose and the clock
would contain \(bY\) by the chronological invariant-seed test, but
\(bY\mathbf 1\ne0\) by weighted order. The rank growth bound starts
at the genuine initial seed dimension, which can be zero.

The last active row exists from the weighted leaf test alone.
If \(D_1=0\), its actual clock is one. The two-seed flag then
vanishes on that coordinate and on every later physical coordinate.
These are reusable, shift-generic physical rank and tail results.
This file exposes the corresponding arguments from the private
helpers in `RKCert.ReviewedNative.ERKWeightedNineStageFloor`
without changing the public baseline file or assuming ordinary order.

At shift one, put \(j=5,n=4\); the reflected charge is
\(5+4+2=11\). If \(D_1\ne0\), the paid flag has rank at least five.
If \(D_1=0\), it has rank at least four; the
[shift-one endpoint separation](../erk12-weighted-eleven-native-midpoint/README.md)
makes the last active axis independent of \(E_5\), adding one
forward rank. The result is the exact general count
\(\dim E_5+5\le s\). Combined with the native weighted midpoint
\(\dim E_5\ge11\), it proves \(s\ge16\).
Neither a shorter weighted output nor the stronger \(s\ge17\) is
asserted as an assumption. The actual equality frame and late
detector are separate; the latter is still needed to provide
`NoBetaElevenWidthSixteen` for the protected-successor proof.

## Replay

Build `ERK12BetaElevenGramData` and `ERK12BetaElevenMidpoint`
from the midpoint packet first. The other direct public import is
`RKCert.ReviewedNative.ERKWeightedNineStageFloor`.
Put their OLean roots and the repository-pinned Mathlib packages
on LEAN_PATH. From this directory:

    lean -j1 -M2200 -o ERK12BetaElevenReverseRoom.olean ERK12BetaElevenReverseRoom.lean

This standalone source was verified in 19.0 seconds with the
repository pin, Lean 4.36.0 compiler
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All three printed
theorems use only `propext`, `Classical.choice` and
`Quot.sound`. The included native source is pinned Mathlib;
portable coefficient data from the earlier packet run on four
stock releases separately.
