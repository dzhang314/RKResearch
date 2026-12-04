# The repeated equal-opening carrier is impossible on the full nine-edge chart

An order-at-least-eight strict SDIRK tableau over a characteristic-zero
field cannot satisfy all of the following: at most ten stages, a genuine
nine-edge dependency path to a nonzero output weight, nonzero individual
quadratic stage defects, equal ordinary and signed-reverse normalized
openings, and vanishing of the primitive bidegree-(7,6) carrier.
The named Lean endpoint is
`RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.actual_repeated_carrier_excluded`.
There is no additional rank, nonzero fourth-clock divisor, fourth-clock
occupation or separation hypothesis. The other equal-opening carrier,
unequal openings and shorter active depths are not excluded by this
theorem. No unrestricted stage bound changes.

The existing scale theorem leaves only plus or minus one. The positive
case uses the actual midpoint exclusion. In the negative case, the
actual diagonal satisfies the primitive degree-70 equation, and the
actual two fourth stages force the cleared homogeneous cubic trace to
vanish. The trace is the literal one evaluated from the paid order
conditions, not an assumed normalization of a stored candidate.

Over the algebraic closure of the field with 1213 elements, the
degree-70 diagonal polynomial keeps its degree. The leading coefficient
of the degree-six carrier is invertible at every diagonal root.
Normalize that carrier by its checked leading inverse. The literal
trace has a checked inverse modulo the monic diagonal and opening
relations. The fixed-size resultant therefore has no common root with
the diagonal polynomial at this place. Preserving the degree of the
diagonal polynomial lifts this coprimeness to characteristic zero.
There is no reduction map on the putative tableau itself.

The generated arithmetic proofs form a topological sequence of 961
named circuit expressions. Lean checks that this circuit is the actual
trace, including the conversion to the dimensionless shift. Each small
arithmetic step is checked at residue roots. For a dense product,
the stored quotient witnesses pay a single signed-packed integer
identity in the two monic relations and 1213. Neither the Python
generator nor its proposed packed data is trusted by Lean.
The separately checked eight-factor residue route is not needed here.

## Replay

The replay compiles each source serially, with a hard 30-second and
3-GiB stop on each new module, against the SHA-pinned public ancestors.
The optional `--regenerate` flag independently rebuilds the source
data and checks every generated proof source byte-for-byte using
python-flint 0.9.0. Ordinary Lean compilation has no Python
dependency.

    python replay.py --ancestor /path/to/verified/object/overlay \
      --source-checkout /path/to/RKResearch/ai-generated/lean \
      --library-root /path/to/.lake/packages --lean /path/to/lean \
      --output /tmp/rk-sdirk8-repeated-cold --regenerate

Use additional `--ancestor` arguments for disjoint verified overlays.
Supply Lean 4.36.0 and its corresponding mathlib cache for the archived
replay. The axiom receipt makes no claim about toolchains not tested.

The fresh worker audit records 22 declarations, including the original
physical endpoint. It contains only `propext`, `Classical.choice` and
`Quot.sound`; one declaration is axiom-free. The proof sources contain
no native evaluation axiom or admitted proof.
