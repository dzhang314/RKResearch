# Actual weighted-nine contradiction from a paid length-five Newton frame

Start with a literal strict `Fin 16` tableau over a
characteristic-zero field with `HasBetaOrder 1 r`, \(r\ge11\),
and the actual unmarked `NativeNewtonFrame` with the true
weighted first-seed row \(h=2bA-bY\). Inputs retained here are
the true initial grade-five vector, last-row nonzero weight,
last-row nonzero reflected clock, and actual fourth-tap
vanishing on the initial column. The later wide-label join
earns all of them from the original weighted tableau.

The actual last \(h\)-read is \(-b_{16}Y_{16}\) by literal
strictness; the structural Newton terminal column reads that
same original position. In the stopped scalar chain the
**actual transpose tap** \(A^\top b\) has weight shift two
through size nine, from the paid original weighted rooted
words. Its reads on all five noninitial Newton vectors
vanish by the actual shift mask and final zero advance.

In the full chain, the genuine commutator kills all interior
scalar reads. The row
\[
    \rho=b+h/Y_{16}
\]
keeps weight shift **one** and exactness through size ten,
since the actual seed \(h\) annihilates \(E_9\). The exact
last-row formula makes \(\rho_{16}=0\), and all noninitial
Newton vectors also read zero against \(\rho\). The
nonzero \(Y_{16}\) is the only new division in that step.

In both branches true chronological back-substitution
makes the output zero at physical positions 12 through 16.
The strict **literal first eleven rows** retain effective
weighted order at least nine, with shift two in the stopped
case and shift one in the full case. Thus both meet precisely
the existing `weighted_nine_at_least_twelve` hypotheses
\(m\le2\), \(r\ge9\) on that prefix, which is impossible.
There is no ordinary-order assumption, virtual row,
or status claimed for arbitrary weighted equality charts.

## Replay

Direct public imports: `ERK12BetaOneNewtonPayment` and
`RKCert.ReviewedNative.ERK11NewtonNativeSupport`.
With audited public and research OLean roots on LEAN_PATH:

    lean -j1 -M2200 -o ERK12BetaOneNewtonExitCore.olean ERK12BetaOneNewtonExitCore.lean

Verified in 20.6 seconds on pinned Lean 4.36.0 compiler
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The only diagnostic
was unnecessary sequencing in one small field calculation.
The theorem uses only `propext`, `Classical.choice` and
`Quot.sound`.
