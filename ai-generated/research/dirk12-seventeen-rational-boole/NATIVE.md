# End-to-end native exactness of the rational Boole width-17 literal

The Lean endpoint is
`RKResearch.Certified.DIRK12RationalBooleSeventeenFlag.exists_exact_localization`.
For every nonzero commutative ring where
$D=5039374016687003004211200$ is a unit, it supplies an ordinary
lower triangular tableau with 17 physical stages, a zero first
diagonal, the identity $24A_{11}=1$, and the reviewed
`HasOrder 12` together with `¬ HasOrder 13`.
This includes every field of characteristic zero. It does not
require an ordered field or positivity, and does **not** imply an
upper bound of 17 under the weaker hypothesis that only $12!$ is a unit.

## Literal proof

The integer scaled data section regenerates from the separately
verified `tableau17.json`, SHA-256
`555292f4adb1680e0acd6e8c2609f9e5f0c2281df593fdfe30ce91a1a3c4085f`.
The cumulative graded flag sizes are
`[0,0,0,1,2,3,5,8,11,13,14,15]`. The reviewed
`ScaledIntegerFlagReplay` theorem converts exact kernel checks of
the stage row sums, scalar moments, graded silence, primitives,
linear actions and componentwise products into all rooted order
equations. Denominators of the internally chosen flag basis do not
become requirements on the target ring.

The raw integer identities for the thirteenth bush and one mixed tree
are
$$
15519651840\,D_{\rm bush}=(-135139)D^{13},\qquad
3103930368\,D_{\rm mix}=90851D^{13}.
$$
Each $D_{\bullet}$ is the scaled integer defect. If both trees passed
at order thirteen in the target ring, their left sides would vanish.
Since $D$ is a unit, both right side numerators would vanish. The
kernel-checked Bézout identity
$$
40853(-135139)+60768(90851)=1
$$
rules this out even in the presence of zero divisors.

## Checks and reproducibility

The full native kernel proof and its typed import audit were checked
on **Lean 4.36.0**, Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The theorem uses only the usual Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), not `native_decide` or
`sorry`. Separate denominator/defect arithmetic checks on Lean
4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1 are recorded in
`core-four-releases.txt`. They are not a cross-version replay of
the full Mathlib-backed rooted theorem.

From this directory, run `bash replay-native.sh` to reproduce the
generated literal byte-for-byte, build the pinned modules and
replay the typed witness audit. The two independent exact tree
catalogs and actual tableau reconstruction are documented in the
main arithmetic README.
