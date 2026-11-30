# Strict SDIRK7: native visible-ghost rank and actual A/A entrance

The premise is original `HasOrder 7`, a lower-triangular width-eight
tableau with common nonzero diagonal, at least one zero output weight,
and **nonzero weighted quadratic defect**. No ordering, weight sign, or
clock separation is assumed. These two modules are the necessary actual
geometric reduction of that chart, not yet its native contradiction.

`actual_visible_ghost_tail` combines the existing cubic ghost census,
paid grade-three rank, terminal chronology, and actual reflected
quadratic read. The image of the true two-dimensional cubic defect
space under multiplication by the weights has rank one. It contains
both the visible quadratic defect and its clock multiple. The actual
terminal read is nonzero, so every nonzero weighted quadratic read
has the terminal clock. On the quiet penultimate seed the distinct
terminal clocks force \(\kappa(v)=0\); the true third-from-last weight
is nonzero by the separate native literal-tail theorem. The mask has
at most two zero weights. The proof does not divide by a ghost weight.

`actual_visible_ghost_AA_contact` additionally takes the two literal
nonzero normalized tap hypotheses, each kept explicit. It pays the
original (Q,P) contacts and the four-way actual head split:
\(z=2\), \(z=2+u\), \(z=2+2u\), or \(4u^3-12u^2+3u+2=0\).
Front \(\kappa(u)=0\) is accepted and immediately forces horizon 2;
otherwise the first actually weighted and seen coordinate forces the
corresponding terminal read. If both first physical weights vanish,
the mask bound earns the third weight. Its zero-seed alternative uses
the paid third-row law to produce the scalar cubic. The reusable
`actual_pure_third_contact_of_A` isolates this last calculation.
The zero-tap branches are not inserted into an A/A contact.

Both modules kernel-check with exactly `propext`, `Classical.choice`,
and `Quot.sound`; no finite arithmetic receipt is required for the
geometric statements. Direct serial pinned verification used Lean
4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, warm 1.73 and 3.21 s.
Build `SDIRKSevenVisibleGhostRank` then `SDIRKSevenVisibleGhostSplit`
with their prior rooted/phase modules on `LEAN_PATH`. The immediate
research imports are `SDIRKSevenRearVisibility` and
`SDIRKSevenAAKappaZero` in the earlier native dependency chain.

The [independent exact arithmetic](../strict-sdirk7-visible-ghost-aa-exact-units/README.md)
checks all four specialized coefficient identities; it is not an import
of these two geometric theorems.
