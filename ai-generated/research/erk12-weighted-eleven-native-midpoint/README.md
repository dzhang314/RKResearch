# Native grade-five separation for the two weighted midpoint shifts

This module uses `WeightedNative.HasBetaOrder` on the literal
strict tableau, with **no assumption that its output row supplies
ordinary rooted order**. The coefficient field is any
characteristic-zero field, including the reals.

For weight shift \(m=1\) or \(m=2\), write
\[
  \ell_m(P)=\frac{1}{m!}\int_0^1(1-X)^m P(X)\,dX .
\]
A grade-five coefficient model that is also pure has zero constant
at the actual explicit origin. Pairing its remaining powers \(X^{j+1}\)
with \(X^i\), for \(0\le i,j<5\), gives the anchored matrix
\[
  H_m[i,j]=\ell_m(X^{i+j+1})=\frac{(i+j+1)!}{(m+i+j+2)!}.
\]
These five probes use effective rooted size at most ten.
The source imports two exact integer computation receipts:
\(D_mH_m=T_m\) with \(D_1=27720\), \(D_2=55440\), and
\(U_mT_m=D_mI\). The matrices \(T_m,U_m\) are literal integer arrays.
Both denominators are nonzero in the original field; the Lean proof
casts the two cleared equalities, not an assumed floating inverse.
Hence the full coefficient vector is zero.

The general named probe `betaProbe_coeffEval_degree` charges
\(i+k+q+1 \le r\) for the genuine coefficient column in grade \(q\)
read by \(X^i(1-X)^k\). There is no grade-four restriction on this
identity. The paid grade-five separation feeds the existing weight-free
`grade_five_surplus`, yielding \(f_5\ge5\) and \(\dim E_5\ge11\)
for either shift at effective size at least ten.

For a shift-one output through size eleven, a nonzero-weight physical
axis at \(c=1\) is not in \(E_5\). It is zero at the physical origin
and is killed by the five paid \(X^i(1-X)\) probes; those are the
shift-two Gram tests (with nonzero rising factor 2).
So its model coefficient vector must be zero.
The remaining ordinary-in-clock, shift-one scalar test has
value equal to its nonzero weight, contradicting purity.
This holds at any such row, not only the last living row.

The proof advances the provider needed in the
[protected-successor dichotomy](../erk12-eighteen-native-protected-successors/README.md)
and is the weighted replacement for the ordinary forward/endpoint
inputs in the [written threshold proof](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md).
It does **not** yet exclude width sixteen, nor assume that its
weighted output is the tap of a larger method. The weight-one
reverse rank/marked equality frame, literal late positive taps,
weighted budget-five penultimate gate, physical clock delay and
detector closure still have to be joined to rule out that width.

## Replay and provenance

`ERK12BetaElevenGramData.lean` imports only Init. From this directory:

    lean -j1 -o ERK12BetaElevenGramData.olean ERK12BetaElevenGramData.lean
    python3 verify_beta_eleven_midpoint.py

The two cleared factorial/denominator leaves are axiom-free.
The finite inverse equality uses only `propext`. All three passed
stock Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1 directly, without
compiler axioms. The independent Python replay parses the literal
source matrices, checks both multiplication orders and checks their
factorial values using exact fractions. Its two determinants are
\(1/31052236723200000\) and \(1/131164647918796800000\).

For `ERK12BetaElevenMidpoint.lean` put the directory holding
the data module and the audited project/Mathlib OLean roots on
LEAN_PATH. Its public imports are `ERK12BetaElevenGramData`,
`RKCert.ReviewedNative.ERKWeightedNativeMidpoint` and
`RKCert.ReviewedNative.ERKGradeFiveSurplus`. Run:

    lean -j1 -M2200 -o ERK12BetaElevenMidpoint.olean ERK12BetaElevenMidpoint.lean

Verified in 12.8 seconds without diagnostics on the repository pin:
Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) with Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
All five pinned endpoints use only `propext`, `Classical.choice`
and `Quot.sound`. The pinned structural module is not claimed
to compile against arbitrary versions of Mathlib.
