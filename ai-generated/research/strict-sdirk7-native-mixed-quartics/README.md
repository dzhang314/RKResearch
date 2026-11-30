# Native strict SDIRK7 mixed quartics, including their genuine repeats

Both original-tableau mixed Z/A and A/Z charts are impossible when the
actual arithmetic stride is one or two. The native statements
`no_actual_ZA_exceptional_stride` and
`no_actual_AZ_exceptional_stride` start directly from `HasOrder 7`,
eight physical stages, lower triangularity, a shared nonzero diagonal,
the visible weighted seed, and the corresponding actual near taps. They
do **not** ask that any clocks be pairwise distinct or that every output
weight be nonzero. A/Z uses only scalar clock reflection and reindexing
of original weights and original paid moments, not reverse ordinary
order. The proofs depend only on `propext`, `Classical.choice` and
`Quot.sound`. No compiler-backed receipt is imported.

This improves and formalizes the
[written exceptional origin exit](../strict-sdirk7-eight-real-mixed-quartic-origin-exit/README.md).
It needs neither the ten extra-hit checks nor grouping coincident
weights. The [nonexceptional two-rear mask](../strict-sdirk7-eight-real-mixed-two-rear-mask/README.md)
is separate; its new cut is written, not part of this native endpoint.
The full strict SDIRK7 stage floor is not newly formalized here.

## Two original-row polynomial tests

Use the scalar orientation with the true Z origin first. Its literal
first three clocks are (1,1+u,3-u) and their true normalized seeds are
(1,kappa,kappa), where (kappa=(1+u)(3-u)-2).
Let (a,c) be the actual middle clocks and (r_0,r_1,r_2) the three
actual arithmetic rear clocks. Define
[
F(X)=(X-a)prod_{i=0}^2(X-r_i),qquad
P_u(X)=(X-(1+u))(X-(3-u)),qquad P_2(X)=X^2-4X+2.
]
Here (P_u=P_2+kappa=(X-3)(X-1)+kappa-1). At the true origin,
(P_u(1)=kappa-1); the two variable head clocks have (P_u=0).
The mask (F) vanishes at the first center and all three arithmetic
rear slots, but its value at the second center is initially retained.

Multiply the original normalized seed in each of the eight actual rows
by (F) and compare with ((kappa-P_u)F). These agree at every
physical stage except possibly the second center, where the difference
is (F(c)(g_c+P_2(c))). The actual weighted-seed degree-four moment pays
zero on (F); the ordinary rule pays degrees four and six on (F)
and (P_uF). Hence the exact reusable identity is
[
M_z(F)-M_z((X-3)(X-1)F) + b_c F(c)(g_c+P_2(c))=0 .
]
This argument is on literal rows, including repeats and signed or zero
weights. It does not divide by (kappa), a mass, a label separation,
or a putative head parameter. The actual correction is row 4 for Z/A
and the original row 3 for A/Z in zero-based indexing.

For arithmetic stride one the paid crossing contacts give
(F_1(z)=0, a=2z/3-1, c=r_1); for stride two they give
(F_2(z)=0, a=2z/3-1/3, c=r_2). The small integer center proof
cancels (T) only after the corresponding exact quartic/cubic Bézout
has earned (T
e0), with (z
e0) from the genuine diagonal.
Thus (F(c)=0) regardless of any additional clock equality. The
difference of means above is exactly the two frozen origin slopes,
one for each quartic. The padded integer identities (which ignore
only trailing zeros) bind the actual polynomial moments after
multiplication by (420,3^5). The exact integer Bézout makes each
slope nonzero at **every** corresponding characteristic-zero root.
There is no modular assumption on the unknown tableau.

## Direct replay and scope

Verify the manifest, then build in this order:

1. `SDIRKSevenQuarticOriginReadReceipt` (stock `Init`, after the
   adjacent frozen `SDIRKSevenQuarticHitReceipt`). The three printed
   padded arithmetic identities are axiom-free on Lean 4.34.1, 4.35.0,
   4.36.0 and 4.37.0-rc1.
2. `SDIRKSevenOriginTest`, after `SDIRKSevenLiteralAnchorPolys` from
   the [native anchor join](../strict-sdirk7-native-mixed-anchor-join/README.md).
3. `SDIRKSevenQuarticOriginScalar`, the characteristic-zero integer
   coefficient and mean transfer.
4. `SDIRKSevenQuarticOriginContacts`, adding
   `SDIRKSevenMixedSpacingContacts` from the
   [crossing contacts](../strict-sdirk7-native-crossing-contacts/README.md).
5. `SDIRKSevenActualMixedExceptional`, the two actual original
   tableaus and their stride-one/two dispatch.

The native modules were directly checked on Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with the matching upstream
compiled source path. The Mathlib proof is not claimed portable to
other releases. The commands were a single thread with
`lean -j1 -M3500 --profile -o "$OUT/$m.olean" "$m.lean"` and
`LEAN_PATH` pointing to the prebuilt imports. The standalone
import-only probe for the scalar leaf took 10.45 s wall; on the passing
runs, Lean reported 3.55 s imports / 6.70 s total wall for the scalar
leaf, 1.18 / 4.57 s for the contact leaf, and 6.13 / 7.37 s for the
actual endpoint. The pins and proof signatures above are the
verification scope, not performance requirements.

The underlying integer coefficient arrays can independently be
regenerated and verified with `check-extra-hit.py --verify` in the
frozen written-origin predecessor. That independent script is not
trusted by this Lean proof. For nonexceptional strides the present
result only provides the reusable literal origin correction, not a
native phase exclusion.
