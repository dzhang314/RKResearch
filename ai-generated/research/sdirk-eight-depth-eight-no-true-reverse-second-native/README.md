# The signed reverse second height and the central-or-rigid split

Consider an order-eight lower triangular RK method over a characteristic-zero field with common nonzero diagonal `g` and at most ten stages. Its dependency graph uses individual strict matrix taps. The rear height of a row counts the longest walk ending at an **individual** nonzero output. Original intermediate weights may be negative or zero. This packet proves the signed counterpart of the [ordinary second-height exclusion](../sdirk-eight-depth-eight-no-true-second-double-native/README.md) directly on the original tableau. It formalizes and sharpens the structural use of the earlier [signed reverse height proof](../sdirk-eight-saturated-signed-reverse-heights/README.md).

**The unoriented local test.** Fix a true sink `z` and a row `u` whose only strict receiver is `z`. A stage `i` sends a nonzero tap to `u` and sends no strict tap outside `{z,u}`. Then there is at most one such stage. In particular, at any cut with singleton top and next height, no two stages at the preceding height can each have a genuine two-edge path to a live output. An arbitrary cover alone does not certify that these paths exist.

For the original weights set `t = 1−g−cᵤ`, `Vᵢ = N[u,i] bᵤ`, `N=A−gI`. The sink and the sole neighbor have nonzero weights, and `t ≠ 0` by the original first adjoint identity. A true signed cubic gives `1−g−cᵢ = 2t`. The signed quadratic and first identities give

```
E = 4tg² − (g²+2gt−t²)(2g−t),   R = 2g²t(3t−2g),
Vᵢ E = R bᵢ,                      N[z,i] b_z + Vᵢ = 2t bᵢ.
```

Here **R**, not E, must be nonzero: if R vanished then `3t=2g` and `27E=4g³≠0`, contradicting `Vᵢ ≠ 0`. For two prospective stages, crossing the equations shows their weighted masses and every entry of their two strict columns are proportional, with scales `Vᵢ,Vⱼ`. The vector `Vⱼeᵢ−Vᵢeⱼ` is killed by the strict matrix; the two stages have the same clock, and all original polynomial output probes kill this vector. The previously proved full-rank visibility of Volterra eigenvectors forces the vector to vanish, impossible for distinct rows. No division by E, bᵢ or bⱼ occurs. In particular the case where both carrier weights vanish is retained.

**Consequence at exact active depth eight.** Fix an actual eight-edge spine; `a,r` are the true front and rear heights of its sole off-spine stage. The [height-interval theorem](../sdirk-eight-depth-eight-true-extra-height-interval-native/README.md) gives the exact possible placements. Neither `a` nor `r` can equal 2. A true doubled height 6 or 7 at either end forces a true first-height split at the other. Unless `a=1` or `r=1`, either there is an admissible cover doubled at 4, or the true pair is `(3,5)` or `(5,3)` and **each** stage lies on some full walk. A central cover does not imply both true heights are four, and no single walk visits all ten. These are necessary original-stage facts, not exclusion of depth eight or nine.

The native specialization is `DepthEight.Frame.central_or_rigid`. The ten independent public theorem requests use only standard axioms (Lean 4.36.0). Direct arithmetic reconstructs the original signed local matrices, and separately exhibits valid local scaled comparisons on the irreducible cubic E=0 with **two zero original weights**. That local check is not an order-eight tableau.

```sh
python3 -Bu direct.py | cmp - direct-exact.txt
python3 -Bu replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -Bu replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > actual.txt
cmp actual.txt native-exact.txt
```
