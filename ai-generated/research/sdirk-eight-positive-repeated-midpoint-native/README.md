# Native exclusion of the positive signed scale on the repeated carrier

`actual_positive_repeated_excluded` proves that an original
width-ten, nine-edge, all-dirty strict SDIRK tableau of order at least
eight, on the shared normalized opening and repeated carrier (D=0),
cannot have signed scale (+1). The field has characteristic zero.
The signed scale is the actual fitted same-stage scale supplied by the
public `LocalCubic.has_fit`. There is no assumed fourth occupation,
pair-rank condition, determinant pivot, or candidate diagonal. Only the
stated repeated-carrier sign is excluded; no other sign or global stage
bound is claimed. This is a native proof of a known subbranch using a
shorter alternate midpoint argument.

The verified reflection capacity shows that every physical clock-defect
pair reflects, and the verified midpoint count gives six placements.
Four placements are excluded by the two affine original head/action
readings, their nodal determinant, and the true single central edge.
The other two use the two literal centered word rows and a small
primitive Bezout identity with the repeated carrier. The common factor
is precisely a nonzero integer times (g^4). In the proof, only a
fourth stage that is already at the midpoint must avoid its opening
nodes; this follows from the existing midpoint theorem. The separate
occupation exclusion is not an input.

## Independent replay

Use Lean 4.36.0 and python-flint 0.9.0. Start with the independently
checked parity output, and the independently checked midpoint and
individual-weight outputs. Pass them as repeated `--ancestor` flags.
Duplicate linked ancestors must agree byte-for-byte. The fresh output
must not yet exist.

```sh
python replay.py \
  --ancestor /tmp/root-sdirk8-repeated-parity \
  --ancestor /tmp/rk-independent-midpoint-join-sealed \
  --ancestor /tmp/rk-independent-weight-join-sealed-v2 \
  --source-checkout /tmp/rk-moving/ai-generated/lean \
  --library-root /path/to/.lake/packages \
  --lean /path/to/lean --output /tmp/fresh-positive-midpoint-replay
```

The checker regenerates the exact data from eight pinned literal
integer source modules, rebuilds all ten proof modules serially,
and byte-matches the fresh 17-declaration standard-only axiom audit.
The underlying integer identity, not the modular gcd diagnostic,
is used by the native proof.
