# Negative repeated carrier: the two literal original equations

`actual_negative_repeated_profile` says that an original
width-ten nine-edge all-dirty strict SDIRK tableau of order at least
eight, with shared normalized opening, repeated carrier (D=0),
and actual fitted signed scale (-1), satisfies two equations:
the degree-70 diagonal factor vanishes and the literal homogeneous
fourth-stage cubic trace vanishes. The domain is any characteristic-zero
field. The actual fit is supplied by the published `LocalCubic.has_fit`.
No occupation, nonzero sum/product divisor, or fourth-clock distinction
is assumed; the fourth calibration handles collisions directly.

The packed even projection verifies the exact integer identity
(Q_D D+Q_E E=163840,g^6 R_{70}(g)). The two fourth-stage readings
have a common cubic, and the paid raw word rows give its undivided
sum and product trace. The original proof is complete up to these
two conditions. Their incompatibility is a separate arithmetic bridge;
it is not claimed by this packet, and no new global stage bound is claimed.

Use Lean 4.36.0, python-flint 0.9.0, and the independently checked
parity, occupation arithmetic, and individual-weight object trees.
The root-independent replay regenerates the integer cofactors,
byte-checks the repeated projection data, builds eight new proof files,
one canonical dependency, and a fresh 12-declaration audit.

```sh
python replay.py \
  --ancestor /tmp/root-sdirk8-repeated-parity \
  --ancestor /tmp/root-occupation-exclusion \
  --ancestor /tmp/rk-independent-weight-join-sealed-v2 \
  --source-checkout /tmp/rk-moving/ai-generated/lean \
  --library-root /path/to/.lake/packages \
  --lean /path/to/lean --output /tmp/fresh-negative-profile-replay
```

Only generic word-row symmetry is used from the occupation arithmetic
path, not the actual occupation exclusion.
