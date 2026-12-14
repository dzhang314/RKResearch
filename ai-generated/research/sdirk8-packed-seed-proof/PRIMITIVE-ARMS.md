# Both primitive centered arms for the SDIRK8 witness

At a root of the same degree-28 selector, each arm is the centered
clock times the three differences of centered squares. It is used
in the grouped nodal denominator, not in a new tableau construction.
The [shared circuit](src/RKCert/ReviewedNative/SDIRK8CenteredArmCircuit.lean)
reads a square, a pair, or the two pieces of an arm using the
[scaled-chain checker](../../lean/RKCert/ReviewedNative/PackedScaledResidueChain.lean).
The operation indices come from Lean source. Generated coefficient
lists and quotients supply witnesses, and every packed multiplication
checks its integer equality and the strict coefficient-norm bound.
All root readouts hold over any commutative ring.

Use the [original setup](README.md) for the pinned selector data and
same-pin dependency closure. Copy this overlay as described there and
build the dependencies of both `SDIRK8CenterAProduct` and
`SDIRK8CenterMProduct`; no raw pair or triple audit is imported.
Generate the two earlier square/pair files as in
[the primitive square replay](PRIMITIVE-SQUARE.md). Then, in the same
work directory with python-flint 0.9.0 and the same `$DATA`:

```bash
G="$WORK/src/RKCert/ReviewedNative"
python "$PACKET/export-primitive-centered-arms.py" "$DATA" --center a > \
    "$G/SDIRK8PrimitiveAArmData.lean"
python "$PACKET/export-primitive-centered-arms.py" "$DATA" --center m > \
    "$G/SDIRK8PrimitiveMArmData.lean"
printf '%s  %s\n' \
  8dde942f336898db7d054df1d8e73809a615c10966be98f3e73048f709cda080 "$G/SDIRK8PrimitiveAArmData.lean" \
  5810b353b061024ad4aa9cf18eb559846fd2636091ab806c0a75ad29a6962901 "$G/SDIRK8PrimitiveMArmData.lean" | sha256sum -c -
(cd "$PACKET" && sha256sum -c PRIMITIVE-ARMS-SOURCES.sha256)
```

Do not use Python's optimized mode. The `--json` outputs are optional
arithmetic replays and are also generated, not tracked. Their SHA-256
digests are `00c4be803c5bce52e83b7d468b285fca68c60ca1980e6db2dc0c60851fcfa343`
for a and `4aae6c73f319ba0103ef749c6dc3e0eae394d3843944d21706c8352f98c420a6`
for m. The existing a-square and a-pair exporters remain byte-identical.

With the earlier square check built and the two isolated output
directories for Lean 4.34.1 and 4.36.0, call the documented
`replay_modules` routine, once per pin:

```bash
replay_modules \
    RKCert/ReviewedNative/PackedScaledResidueChain \
    RKCert/ReviewedNative/SDIRK8CenteredArmCircuit \
    RKCert/ReviewedNative/SDIRK8PrimitiveAPairChainData \
    AuditSDIRK8PrimitiveAPairChain \
    AuditSDIRK8PrimitiveAPairChainNegative \
    RKCert/ReviewedNative/SDIRK8PrimitiveAArmData \
    AuditSDIRK8PrimitiveAArmPrefix \
    AuditSDIRK8PrimitiveAArm \
    RKCert/ReviewedNative/SDIRK8PrimitiveMArmData \
    AuditSDIRK8PrimitiveMArm \
    MArmGateSquare MArmGatePair MArmGatePrefix MArmGateSuffix MArmComplete
```

The two a-tail products use widths 1,408 and 1,536. The m
square, pair, triple, and arm use widths 1,408, 1,472, 1,728,
and 1,984, with coefficient costs of 1,387, 1,445, 1,713, and
1,956 bits. Each arithmetic chunk can be replayed separately.
The final readouts are `PrimitiveAArm.eval_arm` and
`PrimitiveMArm.eval_arm_checked`; neither establishes root existence,
the full determinant or inverse, row sums, or word order.
