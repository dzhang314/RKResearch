# Native guarded strict SDIRK7 A/A cubic-leader exclusion

This packet discharges the actual cubic-leading-coefficient degree drop in
[the A/A spectral ingress](../strict-sdirk7-native-aa-secondary-h/README.md).
The exact result is `actual_guarded_AA_leader_ne_of_literal_replays`:
from original `HasOrder 7`, lower triangularity, a nonzero common diagonal,
visible weighted seed, all eight live weights, two nonzero near-edge taps,
four nonzero interior reads, and both spacings different from 1 and 2, it
proves `aaQLeader γ⁻¹ ≠ 0`. The two explicit finite premises are
`primaryCoeffPassed = true` and `leaderAllPassed = true`.
`aa_secondary_exact_of_spectral_read` consequently selects the actual `H=0`
option of the earlier native split. No extra `W` cofactor assumption or
ordinary-order assumption on the reflected bank is used. Nothing here
asserts the joint generic `F,H` fiber exclusion or a new unrestricted
native stage minimum.

## Exact integral model

Let `z = γ⁻¹`, `S = u + v`, `W = uv`. If the literal cubic leader
\[
\ell(z)=z^6-42z^5+630z^4-4200z^3+12600z^2-15120z+5040
\]
were zero, work first in the monic integral algebra
\(B=\mathbb{Z}[Z]/(\ell)\). Let `L` be the exact coefficient of \(S^9\)
in the literal primary \(F(S,Z)\). In the second monic stage put
\(Y=L S\), with exact polynomial
\[
Y^9+\sum_{j=0}^8 L^{8-j}F_j(Z)Y^j.
\]
This quotient over `B` has rank 9, hence absolute rank 54. Its evaluation
at the actual `Y = L(z) S` exists without assuming `L(z) ≠ 0`: the value of
the displayed monic polynomial is \(L(z)^8 F(S,z)\). Only after a
literal inverse product for `L` is checked modulo 13 does the exact
proof use `S = Y/L`. The exact model is over integers, not a good
reduction of unknown method coefficients.

In the full mod-13 tower, the checker verifies `L Li = 1`, `m mi = 1`,
and `norm ni = 1`. Here `m,N` are the two original Bézout expressions;
`W = N mi` is evaluated only after the checked cofactor; `pNorm` literally
uses the doubled Legendre determinant in the two-coefficient arithmetic
on \(U^2=SU-W\). `JointFraction.invOf` transfers each division only after
`MonicTower.detect` has earned a genuine nonzero in the exact field. The
residue need not be a field. The actual pivot-free identity `mW=N` and
the original doubled Legendre equation make the norm zero, a contradiction.

The formal arithmetic leaf is **not** merely an assertion that the supplied
vectors are inverses. It recomputes the column coefficients directly from
the immutable primary array and all three gates, fills both powers to their
monic lengths, and compares the products to one. The independent FLINT
replay verifies the earlier CRT receipt against the source polynomials,
changes variables to `Y=L S` in whole-quotient arithmetic, and regenerates
the three candidate vectors byte for byte. In particular that replay checks
both cubic equations at exactly the reconstructed `W`, though the native
exclusion only needs the paid pivot-free relation and the raw norm.

## Replay and dependency order

The source-search path must contain the previously listed packages (from
`finite-free-lift-native`, `native-mixed-anchor-join`,
`native-mixed-concrete`, `native-aa-four-sums`, `native-aa-primary`, and
`native-aa-secondary-h` with their declared imports).

Run the independent arithmetic and manifest checks from this directory:

```sh
sha256sum -c manifest.sha256
python3 -B generate-leader-tower.py .. --verify SDIRKSevenAALeaderData.lean
```

With Python 3, SymPy and python-flint 0.9, the generator uses the checked
[standalone degree-drop receipt](../strict-sdirk7-eight-real-aa-zero-q-leader/README.md).

Compile the Lean modules in this order, adding each output directory to
`LEAN_PATH` before invoking `lean -j1 -o <out>/<module>.olean <module>.lean`:

1. `SDIRKSevenTowerVector`, `SDIRKSevenAALeaderData`, `SDIRKSevenAALeaderProgram`.
2. `SDIRKSevenMonicTower`, `SDIRKSevenTowerVectorSound`.
3. `SDIRKSevenAALeaderTower`, `SDIRKSevenAALeaderResidue`.
4. `SDIRKSevenJointRingProgram`, `SDIRKSevenAALeaderActual`.
5. Optional: `SDIRKSevenAALeaderCompiled`, `SDIRKSevenAALeaderActualCompiled`.

The native structural endpoint uses only `propext`, `Classical.choice`,
`Quot.sound`. Its optional corollary `actual_guarded_AA_leader_ne`
adds exactly two compiler arithmetic leaves: the prior integer
primary-array identity and this rank-54 test. The intended native pin is
Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Native builds use this
pin only; stock verification of executable files is independent.
The four stock files (including the optional compiler Boolean) passed
Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The finite check took 4.6–6.3 s;
the native structural endpoint took about 5.5 s in the intended pin.
