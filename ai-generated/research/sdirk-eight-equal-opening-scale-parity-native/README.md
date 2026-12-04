# Shared opening on the SDIRK8 repeated carrier: only the two unit signs survive

This packet formalizes the signed-scale split on the original width-ten
nine-edge strict SDIRK chart. Over any characteristic-zero field, assume
ordinary order at least eight, a lower-triangular matrix with common
nonzero diagonal, nonzero individual quadratic defects, and matching
normalized forward and signed-reverse openings. If the repeated
bidegree-(7,6) carrier D(g,u) vanishes, then the actual fitted scale
is +1 or -1. The result assumes no condition on the two fourth clocks,
no occupation or rank premise, and no candidate diagonal. The published
`LocalCubic.has_fit` supplies the actual fit required by
`actual_repeated_scale_sign`.

The proof reflects the two common fitted quadratics about the physical
clock one half. When the scale differs from both signs, the even
determinant and the even/odd sum vanish. Only verified nonzero opening
factors are cancelled to identify these as the primitive rows E and K.
An exact integer combination of D,E,K equals a nonzero integer times
(u−2)^2. The signed coefficient bounds and the identity are verified
inside Lean by integer packing, and an independent FLINT replay
regenerates the literal Lean data and scaling checks. The algebraic
argument is an alternative short dispatch of a known subbranch. This
packet does not exclude either remaining sign, the other carrier, or all
ten-stage methods; it does not improve a stage bound.

## Replay

Use Lean 4.36.0 and python-flint (0.9.0). Begin with a hash-matched
worker-independent P34 complete object tree; no new occupation proof is
required. Point `--source-checkout` at the canonical
`ai-generated/lean` and `--library-root` at the Lake packages root.
For example:

```sh
python replay.py --ancestor /tmp/independent-p34-complete \
  --source-checkout /tmp/rk-moving/ai-generated/lean \
  --library-root /path/to/.lake/packages \
  --lean /path/to/lean --output /tmp/fresh-parity-replay
```

The named output must be absent. The replay links ancestor objects into
one package tree, verifies the pinned canonical source and packet bytes,
regenerates the checked data before running Lean, rebuilds six new proof
modules and seven prerequisites serially, and matches the fresh
11-declaration audit byte-for-byte. Each source stops at the first
diagnostic, 30 seconds, or roughly 3 GiB.
