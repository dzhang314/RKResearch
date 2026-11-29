# The actual seventeen-stage real tableau, its checked evaluation, and failure at twelve

On the same unique real eight-equation root as the [Banach proof](../erk11-seventeen-native-real-root/README.md), this pinned Mathlib packet introduces literal native `ERKPhysical.A : Matrix (Fin 17) (Fin 17) ℝ` and `ERKPhysical.b : Fin 17 → ℝ`. No rational-proximity inference is substituted for a vanishing equation. The witness is given as a rational straight-line program, not by its displayed decimal approximations.

* `Sharper.lean` constructs a zero in the narrower real cube of radius $2^{-122}$ by the already verified offset and Lipschitz inequalities; uniqueness identifies it with the earlier zero.
* `Material.lean` agrees with the first 1,304 root registers, then interprets the appended program as real operations. `all_material_bounds` certifies all 5,993 actual values with the trusted kernel, including guards for 87 inversions. `physical_constraints` gives all eight old root equations for exactly this evaluator.
* `Tableau.lean` constructs the literal coefficients and output, proves `strict : RKResearch.ERK A`, reconstructs the dot and powers from every row in the native `actual_clock` and `actual_bush` theorems, and derives `not_order_twelve : ¬ RKResearch.HasOrder 12 A b` from the proved interval $-521/10^8 < 12\sum b_i c_i^{11}-1 < -520/10^8$. No native decision oracle is used for the calculation. These theorems use only propext, Classical.choice and Quot.sound. This does **not** yet by itself prove native `HasOrder 11 A b`. The mathematical positive sufficiency proof is [here](../erk11-seventeen-double-real/README.md).

The archive contains only the 17 clock/weight checks and 60 data/60 arithmetic-check shards plus their small assemblies, all as Lean source. The independent arithmetic trust boundary is their `by decide +kernel`, not the Python generators. The appendix uses only Init until Sharper, Material, and Tableau. For a fresh rebuild, first compile the sibling trusted kernel audit and pinned Mathlib real root packets following their READMEs. Expose both the pinned Mathlib 4.36.0 cache and the native repository `RKResearch.ERK.olean` in LEAN_PATH, and run:

```
python3 -B build.py /tmp/phys /tmp/short-check /tmp/real-root --jobs 2
sha256sum -c manifest.sha256
```

To regenerate the archive's text independently, in a scratch copy of this directory placed beside the same sibling packets run `python3 -B guard_gen.py` and `python3 -B bind_gen.py`. Besides metadata and generator traces, those write PhysicalProgram.lean, guard-source/*.lean, and Bind*.lean; compare filenames and bytes with the archive. No olean, compiler cache or external dependency is included in this packet.
