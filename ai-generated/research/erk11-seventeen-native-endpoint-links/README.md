# Exact endpoint adjoints, ten-node Beta payout, and ordinary order two for the literal real 17-stage tableau

On exactly the same certified real root and the same [strict matrix](../erk11-seventeen-native-physical-bound/README.md), pinned Mathlib 4.36.0 verifies all the following without hypotheses:

* `ordinary_adjoint : b ᵥ* A = p` on all seventeen physical columns, including the five rough donors and the terminal zero column. The first sixteen weights satisfy `old_complement`; the terminal weight is nonzero, and `weight_normalized` gives ordinary unit mass.
* `Cards.polynomial_payout` verifies **every** first-Beta scalar polynomial of degree at most nine on the ten distinct construction nodes, not just ten sampled values. Each interpolatory mass is computed by the literal source register formulas in the proof kernel. The coefficient recursion represents the actual nodal polynomial; a bounded-degree moment functional and Mathlib's Lagrange interpolation theorem close the argument. The ten scalar nodes are chosen construction parameters; their identification with every physical row sum is not implicit in this result.
* `shifted_mass` regroups the literal signed double-clock weights, obtaining $p\cdot 1=1/2$. Thus `first_moment` gives $b\cdot A1=1/2$. Since the old complement identities hold and the last weight is nonzero, `terminal_clock` proves the actual seventeenth row sum is **exactly one**, and `full_complement` gives $b_i(1-(A1)_i)=p_i$ even at the appended stage.
* `order_two : RKResearch.HasOrder 2 A b` is the reviewed project's ordinary rooted predicate for this same matrix. This does **not** assert that full native order eleven is complete. The [mathematical construction](../erk11-seventeen-double-real/README.md) and [generic full endpoint bridge](../erk-ordinary-endpoint-bridge/README.md) remain separate. Higher physical prefix, single-mode, and final square identifications are still required.

`RefCore.lean` includes a fast, untrusted address-hint map whose choices have no logical role: every selected opcode or folded rational operation is independently checked, and `RefSound.lean` proves every successful high-level operation denotes the true real result. `CardSemantic.lean` lifts that relation through polynomial construction, Horner evaluation, the Beta moment, and normalized cardinal weights. The 29 generated modules (including hint data, 16 column checks, and ten weight checks) are stored as source only. No native_decide or compiled oracle is used. All printed real theorems use only propext, Classical.choice and Quot.sound.

With the pinned native repository and Mathlib modules available on LEAN_PATH, rebuild the [short audit](../erk11-seventeen-kernel-root-audit/README.md), [real root](../erk11-seventeen-native-real-root/README.md), and [physical matrix](../erk11-seventeen-native-physical-bound/README.md) first. Then:

```
python3 -B build.py /tmp/links /tmp/physical /tmp/realroot /tmp/short --jobs 2
sha256sum -c manifest.sha256
```

The two optional generators can be run beside the preceding packet's physical_gen.py and bind_gen.py in an isolated scratch directory. The archive is sufficient for the independent lean build. No Mathlib cache or olean is distributed.
