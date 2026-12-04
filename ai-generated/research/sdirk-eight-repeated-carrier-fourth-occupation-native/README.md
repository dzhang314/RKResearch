# Native SDIRK8 fourth-clock occupation exclusion
This packet verifies one part of the original repeated equal-opening case
over characteristic-zero fields. It does not establish the full native
strict SDIRK8 stage bound.

A frame here is an actual order-eight, width-ten tableau with a nine-edge
strict dependency path ending at a nonzero output weight. Assume a lower
triangular tableau with common nonzero diagonal, nonzero actual quadratic
defects at all stages, a shared forward and signed-reverse normalized
opening, and vanishing of the repeated carrier (D). Then neither
orientation's fourth clock coincides with any of its own first three
opening clocks. The forward fourth and reverse fourth are two actual
tableau coordinates. They need not be distinct from each other.

There are three steps:

1. On a physical four-stage segment, the literal nonzero third strict
   action multiplies the fourth denominator. If the fourth clock occupies
   one of the three opening clocks, the numerator in the path identity
   vanishes. This forces the denominator to vanish. Existing original
   guards remove only known nonzero factors, giving one of the three
   deflated opening poles. The raw fourth-clock equation already holds,
   before any division by its coefficients.
2. On the shared opening the two literal raw equations agree. The compact
   circuit verifies this symmetry without using a fourth clock or an
   unknown tableau in a finite field. The degree of the carrier is at
   most seven in the diagonal.
3. Modulo 9437 the three pole polynomials factor into ten linear sections.
   In each section the carrier retains degree seven in the diagonal, and
   the raw equation has a checked inverse modulo that carrier. The proof
   lifts the fixed resultant and coprimality using integer polynomial
   identities. It does not reduce a characteristic-zero tableau modulo
   9437, assume its coefficients integral, or require the clock equation
   to retain its degree on the residue sections.

The theorem is `actual_fourths_unoccupied`. The source also records the
strictly weaker implication from an occupied original site to the pole
and raw equation alone, without the equal-opening or repeated-carrier
hypothesis. No claim is made about an unoccupied fourth on this component,
unequal openings, non-dirty tableaux or shorter maximum path cases.

## Reproducibility
On the checked P34 public ancestor closure, run:

```sh
python replay.py --ancestor /path/to/independent-p34-complete \
  --source-checkout /path/to/RKResearch/ai-generated/lean \
  --library-root /path/to/RKResearch/.lake/packages \
  --lean /path/to/lean --output /new/empty/occupation-replay
```

The script checks source and receipt digests, regenerates all ten
section modules and their collector from the pinned arithmetic data,
and compiles the new sources serially. The final import's axiom audit
must match byte for byte. This replay is independent of the separate
large integer Bézout certificate; it uses the small modular data and
Lean's checked literal circuits instead.
