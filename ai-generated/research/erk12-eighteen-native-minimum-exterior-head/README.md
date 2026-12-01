# Original minimum exterior head reads

Under the actual strict width-18 ordinary order-12 growing visible minimum
frame, every internal h-active raw row has a nonzero read of the one-head
column w if the stable core is pointwise h-silent. Its true raw F6 witness
decomposes into a core term (zero on that row) and a polynomial times w.

If that whole core is raw, the actual rank-one weighted F5 line and its
injective terminal read force the head to be nonzero at the living terminal.
The multiplier of a genuine raw F6 witness must then vanish at clock one.
This rules out a numerical unit clock at any internal h-active raw row in
the all-raw core shape. The theorem does not assert this for the separate
two-unit living-pair core shape.

Direct pinned Lean 4.36.0 / Mathlib fc4f59e5 compile of
`ERK12WidthEighteenMinimumExteriorHeadRead.lean`, with its public imports
and previously checked ActiveRawSextic available, passed in 1.66 s (-j1).
All three public endpoints print only `propext`, `Classical.choice`, and
`Quot.sound`. No ordinary order for a shortened tableau is assumed.
