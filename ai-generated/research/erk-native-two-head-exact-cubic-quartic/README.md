# The initial ranks of the two-step clock head

The goal is to pay for the quartic head at grade four, rather than
merely finding it in the grade-five space. In a strict explicit method
this matters whenever a genuine square of that head is used later.
For an arbitrary stage count over a characteristic-zero field, suppose
the method has order at least eight, that the grade-five and grade-six
pure spaces are the first two and first three powers of the same
clock head over a three-dimensional invariant core, and that the
grade-six inclusion is strict. Then the cubic has rank two and the
quartic is exactly the core plus the first head power, with rank four.

1. Strict growth means the next head power cannot already belong to
   the quintic. Any quartic vector and its first clock multiple fit
   the quintic, so its highest quintic head coefficient has to vanish.
   The same reasoning one grade lower puts the cubic in the core.
2. If the quartic had rank three, its cubic would have rank two.
   A clock-stable cubic would force two outgoing dimensions, so the
   cubic and its clock multiples must span the whole quartic inside
   the core. That would make the quartic clock-stable, but its incoming
   gain also costs two dimensions. Hence the quartic rank is four.
   A rank-three cubic would be the stable core and would force a
   quartic rank of at least five. Thus the cubic rank is two.

The first module proves the two peels over any field; it does not use
the order, strict triangularity, or any rank assumption on the core.
The second module uses the genuine polynomial separation from the
attained explicit order, and the independently paid incoming and
outgoing growth. Neither assumes a terminal unit, a signed weight,
a count of zero weights, or even real clocks. This is a conditional
rank result, not an exclusion of any stage width.

Lean v4.36.0 compiled both exact sources and their fresh importers with
only propext, Classical.choice and Quot.sound. `PUBLIC_REPLAY_ORDER.tsv`
lists the canonical sources, in dependency order, at commit
`b381f64bfb953bbbcff86e0aac72d8bd8949f346`. Its first two modules were
the shared verified base; the next eighteen were individually rebuilt
with a 30-second hard timeout, -j1, default heartbeats and -M2200.

## Independent replay

All twenty pinned dependencies, both theorem sources, and both fresh
consumers were independently rebuilt in a new Lean 4.36.0 output
tree. Both public endpoints reported only the three standard axioms.
With the pinned Mathlib cache and its package object paths available,
run the following from this directory. The second argument is a
colon-separated list of those object paths; the third is an empty
output directory.

```sh
bash replay.sh /path/to/lean "$mathlib_and_package_object_paths" /path/to/empty-output
```
