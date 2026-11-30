# Actual ERK12 width-eighteen numerical and pure rank ingress

Theorems in `RKResearch.Certified.Graded.ERK12.WidthEighteen` start from
a strict original `Fin 18` explicit tableau with the reviewed ordinary
`HasOrder 12`. They do not use width-seventeen saturation, a tableau
constructed from its weighted transpose, individual clock distinctness,
or a sign condition on weights. The statements hold over any
characteristic-zero field and in particular over the reals.

Let Fⱼ be the actual zero-model column space `zeroSpace A j`; Eⱼ is the
actual numerical column space `treeSpace A j`. Grades are rooted sizes
minus one. The reusable mixed-product theorem gives
`(zeroSpace A m).map (diag b) ≤ annih (treeSpace A n)` if m+n+1≤p,
from the literal `HasOrder p`. Restriction of diag(b) to F₅ then has
kernel F₅ ∩ ker diag(b), so actual rank-nullity gives the kernel debit.

The frame `actual_width_eighteen_frame` proves this debit
f₅+f₆ ≤ 11+dim(F₅∩G), the exact numerical ranks E₅=6+f₅ and
E₆=7+f₆, f₅≥5, f₆≥f₅+1, and f₆ + dim(back₀)≤7. It leaves
exactly the three **allowed-by-this-argument** pure rank pairs
(5,6), (5,7), (6,7), not an assertion that any pair is realizable.

If f₆=7, the actual E₆ rank is 14 and the measured reverse
capacity has no room above its four paid steps. The first seed is
zero; all measured reverse ranks 0 through 4 are exact and the
full level-four annihilator is saturated by both flags.
`exists_actual_great_six_terminal` earns a literal last
**active** physical t from HasOrder. It has clock one; every
physical axis at and after t belongs to E₆. This is not the assertion
that t=17 in zero-based coordinates, nor that all of F₆ vanish at t.
The published narrower-width floor can separately remove a zero
weight at the very last row by strict prefix restriction.

See [dependency-audit.md](dependency-audit.md) for the written
width-eighteen dependency map at
`8e567206b7d7740682fba54b199667124c9d74d8`, remaining native
boundaries, and two grade-six/growing corrections at that commit.
No native exclusion of width eighteen or new mathematical stage
bound is claimed here; the written real bound is already nineteen.

## Build

`ERK12WidthEighteenCounts.lean` uses only Init and was checked on
stock Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1.
For `ERK12WidthEighteenRanks.lean` use pinned Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with the public
reviewed sources for actual order, paid growth, products and
terminal capacity. The five previously missing public prerequisites
in the scratch partial overlay are in build order in
`pinned-project-prerequisites.txt`. Then build the local modules
in `order.txt`. The three monitored propositions use only
`propext`, `Classical.choice`, and `Quot.sound`.
Run `sha256sum -c manifest.sha256`. No binary artifacts are included.
