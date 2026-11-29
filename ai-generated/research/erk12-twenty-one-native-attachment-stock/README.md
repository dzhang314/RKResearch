# ERK12 Fin21: exact literal attachment over the oriented real root tower

This is an intermediate native arithmetic certificate for the **unchanged**
published real order-12 construction in `erk12-twenty-one-real`. It checks
the raw 29-row chronological representation before folding to 21 physical
stages. It is not the final `HasOrder 12` bridge.

The raw tableau splits after the nine forward rows. On the last twenty
raw rows the lower triangular transition is `T`, the head decoder is
`D`, the elementary degree-zero through degree-four clock readout is
`E`, and its termwise primitive is `I`. The exact receipt covers

* 11 actual clocks and their powers through degree 11;
* all 100 literal moment entries of `U = I - T E`;
* all 180 literal lower-left attachment entries of `B = U D`;
* denominator-safe nonzero inverses for all 20 signed raw weights;
* zero outside each sparse lower-triangular row support.

`AttachRead` records soundness of the local exact relations directly over
an abstract stock `Lean.Grind.Field` with the signed integer casts nonzero
and the two root relations. The two parameters remain the published
degree-28 mesh root and its square radical; no new fit is introduced.

The generator uses Python 3 and `python-flint` only as an exact witness
producer. The checked Lean expressions and their guards are reconstructed
from the published literal and bound by the displayed theorem; the witness
producer is not in the proof trust base. Every computed guard is reduced by
the Lean kernel, not `native_decide`. The final audits for
`actual_entry`, `actual_moment` and `weight_nonzero` have only the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`.

Run the published `build21.py --emit … --trace …` to recover the two
inputs (pinned uncompressed digests are in the generator). Compile the
existing stock prerequisite packets supplying `HornerCore`, `ScalarCore`,
`RootData`, `FrontInt`, `ClockData`, `RawRows` and `RawMass`.
Then pass their local `.olean` directory stack to:

```sh
LEAN=/absolute/path/to/lean \
  ./replay.sh /path/to/trace21.json.gz /path/to/literal21.json.gz \
  /path/to/fresh/scratch /path/to/prerequisite/oleans
```

The recorded validation is Lean 4.36.0 with stock imports for every
new source here. Generated sources are reproduced locally and checked
against `GENERATED.sha256`; neither generated sources nor binaries
are required in version control.
