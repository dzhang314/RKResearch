# Native checks for the two remaining signed W=0 first-column coordinates

The concrete theorems `actual_quadratic_W0_mass_c1_b_checked` and
`actual_quadratic_W0_clock_c1_c_checked` identify the physical normalized
coordinates with exact factor `2*d` under any coefficient-preserving
polynomial evaluation map in their statements. Neither coordinate has
a time carry. Both reuse their respective signed third-column left
weights unchanged; the right-J data use only the paid affine term.
Together with the existing seven checked coordinates, this verifies all
nine coordinate identities needed to assemble the first residual in
this branch. It does not verify the determinant equality, the other
residuals, or the stage exclusion.

The four limbs for each coordinate were checked by kernel `decide`.
For each coordinate the limb-zero module was built and audited before
building the three remaining limbs and the physical-coordinate theorem.
Each module produced identical artifacts on two stock Lean 4.36.0 builds.
The physical theorems have only `propext`, `Classical.choice`, and
`Quot.sound`; the limb-zero theorems have only `propext`.

From the repository root, check the sealed data and regenerate each selector
independently:

    p=ai-generated/research/sdirk8-w0-c1-polar-native-coordinates
    (cd "$p" && sha256sum -c SHA256SUMS)
    sha256sum -c "$p/LEAN_INPUTS.sha256"
    for selector in c1b c1c; do
      sha256sum -c "$p/$selector/ORDER.sha256"
      out="$(mktemp -d)"
      timeout 10s bash -c 'ulimit -v 262144; exec python3 -I -B "$@"' bash \
        "$p/exact-w0-c1-polar-activate.py" --repo "$PWD" --selector "$selector" --out "$out/out"
      cmp "$p/$selector/receipt.json" "$out/out/receipt.json"
      cmp "$p/$selector/ORDER.sha256" "$out/out/ORDER.sha256"
    done

Each selector uses 6,363 scalar products, 434 packed products and 72 exact
positive divisions. `Audit.lean` contains the four public axiom queries;
from `ai-generated/lean`, after building the imported modules, run
`lake env lean ../research/sdirk8-w0-c1-polar-native-coordinates/Audit.lean`.
