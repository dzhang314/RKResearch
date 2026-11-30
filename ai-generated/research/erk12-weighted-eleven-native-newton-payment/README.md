# Genuine shift-one Newton-chain payments and zero interior reads

The input is the actual unmarked Newton frame of length five on the
strict weighted tableau (see the
[literal detector](../erk12-weighted-eleven-native-unmarked-detector/README.md)),
with `HasBetaOrder 1 r` through \(r\ge11\).
Write \(v_j\) for its literal Newton columns, \(a_j\) for their
advance coefficients, and \(\gamma_j=bv_j\).
The scalar shift of the original row is **one**, but
\(\gamma_j\) is the **zeroth actual \(A\)-tap**, not \(bAv_j\).

The structural native row recursion identifies
\(bA^kv_j\) with the exact recursive `chainRead`.
The weighted one-clock word on \(v_j\in E_{5+j}\) gives
a rising coefficient \(k+2\), with paid cost \(k+j+7\le11\).
This is the exact `chainClockPaid` at shift one and length five.

If the existing scalar detector identities give all five live
advances and the reciprocal relations
\((6-j)a_j=1\), then \(\gamma_k=0\) for \(1\le k<5\).
The proof is the genuinely paid \(AY-YA-A^2\) commutator:
the reciprocal identities cancel its next coefficient, and each
remaining term has the distinct **actual** adjacent clock gap and a
nonzero advance. This argument uses no ordinary order and no
optional compensating terminal vector. The actual stopped/live
weighted-nine contradictions are separate.

## Replay

Direct public imports: `ERK12BetaPaidClockWords` and
`RKCert.ReviewedNative.ERK11NativeNewtonFrame`. Put their
compiled roots and pinned Mathlib on LEAN_PATH.

    lean -j1 -M2200 -o ERK12BetaOneNewtonPayment.olean ERK12BetaOneNewtonPayment.lean

Verified in 13.0 seconds on Lean 4.36.0 compiler
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
All three printed theorems use only `propext`,
`Classical.choice` and `Quot.sound`. The sole lint notes
that the already supplied Newton geometry makes the standalone
strictness argument unused in the last proof.
