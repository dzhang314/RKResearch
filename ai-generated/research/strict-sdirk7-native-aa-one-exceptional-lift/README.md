# Strict SDIRK7: native one-exceptional A/A and all-spacing dispatch

The literal width-eight structural theorem
`actual_all_live_AA_no_order_of_all_spacing_replays` begins with original
ordinary `HasOrder 7 A b`, lower-triangular (A), a common nonzero
diagonal, eight genuinely nonzero output weights, and **both actual
normalized near taps nonzero**. It excludes all A/A first spacings,
including exactly one or two spacings in \(\{1,2\}\).
It has only `propext`, `Classical.choice`, and `Quot.sound`, with
explicit finite equality arguments. The optional compiled wrapper
`actual_all_live_AA_no_order_compiled_all_spacings` discharges these
arguments using fixed finite programs, not computation on an unknown
tableau. It has 40 isolated `native_decide` leaf axioms: four from this
packet and 36 from the existing all-live nonexceptional theorem.
These statements work over characteristic-zero fields; they do not
in isolation cover a zero near tap, a zero weight, or a shorter width.

## Literal geometry and exact characteristic-zero projection

- `SDIRKSevenAAOneExceptionalGeometry` obtains the fixed cleared pencil
  determinant (N) from `AAVisiblePencilContact` with coefficient rows
  (((0,1),(0,2),(2,0))). The resulting column ((1,\sigma,\sigma^2))
  is an actual kernel vector. The selected row triple is **not** the
  corner triple, and is invariant as a choice of indices between the
  two literal orientations. Only (Q) and the raw Legendre projection
  are swapped when naming the exceptional spacing first. There is no
  assumption of ordinary order on a reflected method.
- `SDIRKSevenAAQuarticProjectionSound` proves the reusable polynomial
  evaluation law and root preservation through a fixed-size (4\times4)
  Bézout determinant and explicit pseudo-reduction. There is no
  division by a coefficient in this implication.
- `SDIRKSevenAAOneExceptionalProjection` binds the exact masks to the
  actual equations. The native `causalQ` normalization is such that
  (5040^2\,\mathrm{causalQ}=35280zQ_*\) or (846720Q_*\); the separate
  Python packet writes the same equations using its (Q\) already
  multiplied by (5040\). For the raw Legendre determinant, the factors
  are (128m_D\) or (2097152m_D\) with
  (m_D=v^3\kappa(v)d(v)(v-2)^{2[a=2]}\). All cancellations use actual
  nonzero guards. The quartic leader is ((v-2)(v-1)^2\).
  `oneException_spectral_of_point` concludes true equations (F(v)=0),
  (Q_*(z,v)=D_*(z,v)=0), and (N(z,u,v)=0), using fixed exact integer
  coefficient equality for the projected identity. Degrees of (F\)
  are 63 and 51, respectively.

## Unit ideal with fractions and actual dispatch

`SDIRKSevenAAOneExceptionalResidueSound` interprets the typed two-layer
normalized Horner program as the *entire* monic mod-11 quotient. It
reads the inverse of the quartic leading coefficient and both literal
orientation identities (D_*C+NP=1\). The two finite bases have sizes
(63\cdot4\) or (51\cdot4\), including the repeated linear factor in
the first base. No passage to the radical is used by Lean.

`SDIRKSevenAAOneExceptionalLift` uses two successive `FractionalRootStage`
constructions. It preserves compatible bases and linked fractions at
each leading normalization and lifts the unit ideal on the two true
physical generators. The original real or characteristic-zero unknowns
are **not** assumed to reduce modulo 11. Both field-valued candidate
orientations are eliminated by `no_AA_one_exceptional_of_replays`.

`SDIRKSevenAAOneExceptionalEndpoint` earns the essential six nonzero
bank seeds from the actual tableau, including the two verified
third-seed replay inputs. It dispatches neither-exceptional to the
existing generic endpoint, both-exceptional to the standard-only
four-corner theorem, and the remaining four orientation/gap choices
to the one-exceptional lift. It does not route a zero tap to an A chart.

## Independent exact arithmetic replay

The adjacent [`one-exceptional-quartic-units`](../strict-sdirk7-one-exceptional-quartic-units/README.md)
contains the exact independent Python/FLINT verifier, including the
whole repeated quotient. From this directory:

```sh
sha256sum -c manifest.sha256
E=../strict-sdirk7-one-exceptional-quartic-units
python3 -B "$E/generate-exceptional-units.py" .. --verify "$E/exceptional-quartic-units.json"
python3 -B emit-one-exceptional.py "$E/exceptional-quartic-units.json" \
  SDIRKSevenAAOneExceptionalData.lean --verify
```

## Lean replay and toolchain scope

First expose the predecessor stock outputs on `LEAN_PATH`. Then run
`bash replay.sh stock /absolute/lean /absolute/output`. This compiles
the six finite stock modules, including both optional exact projection
Booleans and both optional mod-11 residue Booleans. These are checked
on Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1. The projection and
residue leaves use `native_decide`; they are not imported by the
structural theorem. Use `AA_EXC_NO_LEAVES=1` to compile the stock
programs and data without these evaluations. The timed replay bounds
each module separately.

Expose the predecessor native output directories and cached Mathlib
packages on `LEAN_PATH` and run `bash replay.sh native` with the same
absolute arguments to build the standard-only structural interface.
Only if wanted, run `bash replay.sh compiled` for the actual dispatcher
without finite replay arguments. The pinned native check uses Lean
4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, one direct thread with
`-j1 -M2200`. The four stock portability checks do not assert a
full Mathlib replay on the other releases.

This source follows the predecessor chain listed in `DEPENDENCIES.md`.

Observed stock wall times for the paired exact projection checks and
paired mod-11 checks:

| Lean | Projection | Full residue |
| --- | ---: | ---: |
| 4.34.1 | 0.37 s | 73.94 s |
| 4.35.0 | 0.38 s | 70.80 s |
| 4.36.0 | 0.38 s | 66.56 s |
| 4.37.0-rc1 | 0.30 s | 56.62 s |
