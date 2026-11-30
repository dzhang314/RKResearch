# Strict SDIRK7: complete native visible-ghost exclusion

The original-tableau theorem
`RKResearch.Certified.Graded.SDIRKSeven.Border.actual_weighted_seed_zero_of_ghost_of_replays`
starts with literal ordinary `HasOrder 7` on \(8\times8\) lower-triangular
\(A\), a common nonzero diagonal, and a positive physical zero-weight
count. It proves the entire weighted quadratic defect is zero, with **no
clock separation, sign, visibility or near-tap hypothesis**. The companion
`actual_first_weight_zero_of_ghost_of_replays` forces the first actual
weight to vanish. Their structural theorems use `propext`,
`Classical.choice`, and `Quot.sound` and take the finite checks explicitly.
The compiled corollaries have four new isolated exact arithmetic leaf
axioms and two earlier mixed-chart leaf axioms. They do not exclude
already invisible ghost tableaux and do not assert the native stage floor.

## True causal equations and characteristic-zero arithmetic

- The [physical rank and head split](../strict-sdirk7-native-visible-ghost-ingress/README.md)
  give a nonzero third-from-last weight on the visible branch, one true
  visible clock, rear \(\kappa(v)=0\) and exactly the four supported A/A
  scalar cases. That geometry does not depend on these finite identities.
- `SDIRKSevenVisibleGhostTapeSound` interprets the integer beta tape via
  the standard-only `ghostPairTapeQ_read` and `ghostPairTapeP_read`, on
  arbitrary scaled quadratic banks. The six contracted reads and their
  positive integer factorial scaling come from the original causal word
  formulas. There is no division by a middle pivot, clock or weight.
- Direct exact characteristic-zero cofactors are in the [separate
  arithmetic packet](../strict-sdirk7-visible-ghost-aa-exact-units/README.md).
  `SDIRKSevenVisibleGhostExactSound` interprets the literal monic quotient
  \(v^2=2v+1\), and in the pure-third contact the extra monic equation
  \(\alpha^3=12\alpha^2-12\alpha-32\), \(\alpha=4u\). The exact integer
  identity \(\widetilde Q C+\widetilde P D=N\ne0\) evaluates immediately
  at an actual characteristic-zero solution. Neither reducing an unknown
  tableau modulo a prime nor transferring a resultant degree is needed.
- `SDIRKSevenVisibleGhostEndpoint` splits the original raw near taps. It
  uses \(b_6\ne0\) from terminal chronology and the earned \(b_5\ne0\)
  for nonzero normalization of the right tap. Z/Z and the two mixed
  branches use the existing actual (not ordinary reflected) endpoints.
  A/A uses the new exact identities above.

The same module proves a standard-only structural lemma: if the weighted
quadratic seed is zero and the first-neighbor \(\kappa(u)\ne0\), the
actual strict advance is also invisible and the two literal generators
span the hidden cubic plane. Thus the remaining ghost charts are the
fully hidden cubic plane or front \(\kappa(u)=0\); neither is claimed
excluded here.

## Exact and native replay

From this directory, with Python 3 and SymPy:

```sh
sha256sum -c manifest.sha256
E=../strict-sdirk7-visible-ghost-aa-exact-units
python3 -B "$E/ghost-bezout.py" .. "$E/ghost-bezout.json" \
  SDIRKSevenVisibleGhostExactData.lean --verify
```

Then expose the previously built stock program modules on `LEAN_PATH`.
`bash replay.sh stock /absolute/lean /absolute/output` builds just the
new exact program, data and optional four compiler leaves. Set
`VG_NO_LEAF=1` to build the two underlying source modules only.
These checks passed on stock Lean 4.34.1, 4.35.0, 4.36.0, and
4.37.0-rc1; each paired four-case receipt took under one second.
The kernel-only `decide` probe was time-boxed and not used as a claim.

Use the same command with `native` and the earlier Mathlib/research
outputs on `LEAN_PATH` to check the structural theorem only. Use
`compiled` if also supplying the optional actual corollaries. The
native replay used pinned Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and one direct
thread; the stock releases do not claim full Mathlib portability.
The immediate additional sources are the separate visible-ghost
rank/split, earlier `SDIRKSevenAACoeffEval` and
`SDIRKSevenTowerVectorSound`, and `SDIRKSevenVisibleMixed`.
See `axiom-receipt.txt` for the actual printed dependency boundary.
