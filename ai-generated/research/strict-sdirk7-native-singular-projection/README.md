# Actual strict SDIRK7 singular-front projection and linear rear read

The standard-axiom theorem
`actual_singular_degree30_and_gap_of_replays` starts at the original
`HasOrder 7 A b`, a lower-triangular eight-stage matrix with nonzero common
diagonal, the actual zero first weight and the actual front κ = 0.
Its remaining front input selects the literal Z or A tap case, not a
constraint on its value beyond that split. With the separately named
replays it earns the live arithmetic rear, excludes rear spacings
0,1,2, and proves both the exact degree-30 equation and the reduced
affine gap contact for the actual spacings.

The physical helpers `actual_singular_clock_bank` and
`actual_singular_weight_read` relate all seven positive-address clocks
and their actual weights to the same fraction-free scale and seven
omitted-node cardinal products. They assume no clock separation or
nonzero middle scale, and do not infer nonzero weights on their own.
This packet alone does **not** exclude the surviving degree-30 cases.

## Literal cofactor projection, not generic-degree specialization

In the exact rank-two coefficient ring u² = 2u + 1, take the literal
raw integer tapes Q,P with degrees 3,9 in v. The generator uses fixed
pseudo-remainders A = prem(P,Q) and B = prem(Q,A) to obtain exact
univariate-in-v cofactors. Write A = A₀ + A₁v + A₂v² and
B = B₀+B₁v. The constant
A₂B₀² − A₁B₀B₁ + A₀B₁² is obtained by taking B₁²A and subtracting
(B₁A₂v+B₁A₁−B₀A₂)B. Expanding the two pseudo paths lifts this to A/Q
and thence to an exact Q/P cofactor representation. The generator then
performs exact polynomial division by the common polynomial
A₂² Q₃¹⁴, where Q₃ is the raw top v-column. This division is solely
a way to *find* small cofactors and is checked with zero remainder;
an actual tableau never divides by either coefficient.

The receipt multiplies the resulting cofactors against the original
raw Q/P tapes and checks every coefficient of
`U Q + V P = N z^24 f2 f1^2 f0^3 f30` (N is an explicit nonzero integer).
Each cofactor degree in v is at most 8 or 2, respectively, and its z
degree at most 80 or 72. The projected polynomial has z degree 78.
The degree-30 factor has literal z-leading coefficient 11 (Z) or
88 (A). The common z factor is removed only at the earned z = 1/γ ≠ 0.

The previously checked raw v-linear pseudo polynomial has a pure
z¹⁴ factor. The new exact receipts check both coefficient identities
for this factor. Let R₀,R₁ denote the reduced coefficients. For each
i = 2,1,0 the two separate exact polynomial checks are:

1. a nonzero integer times R₀ + i R₁ is a multiple of fᵢ;
2. fᵢ and R₁ have an integer Bézout identity with nonzero scalar.

Thus fᵢ = 0 and the actual R₀ + v R₁ = 0 imply v = i without a leading
assumption. The already native exceptional stride 1/2 proof and the
literal noncoincidence of the last two clocks remove those cases.
What remains is the actual f30 = 0 plus the checked true linear read;
no degree-30 unit or square exclusion is asserted in this packet.

## Replay

From the packet directory, after installing SymPy and python-flint:

```sh
python3 -B extract-singular-spectral.py . > /tmp/sdirk7-spectral-inputs.json
python3 -B singular-spectral-exact.py .. --read /tmp/sdirk7-spectral-inputs.json
sha256sum -c manifest.sha256
```

The extractor reads the literal Lean declarations. The independent
verification route checks their full products and the literal raw
normalization, without generating any cofactors or trusting numeric
roots. For regeneration use `--write` instead, then use
`emit-singular-spectral.py INPUT .`. Large exact coefficients are
stored as decimal strings decoded by the closed check, avoiding a
parser depth dependency. Everything is an ordinary source file.

Stock proof order: Program, ZData/AData, ZLeaf/ALeaf, after the earlier
`SDIRKSevenSingularLinearProgram` has been built. Sound, Actual and
ClockActual use the project Mathlib pin, Lean 4.36.0. The optional
Compiled module consumes the two portable Z/A leaves and previous
SingularLinearLeaf. All its compiler axioms stay in the incremental
receipt leaves; the three mathematical soundness/physical modules
are standard-only with receipt inputs.
