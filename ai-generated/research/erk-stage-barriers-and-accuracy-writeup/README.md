# Weight vectors, stage barriers, and principal errors

This is a combined mathematical manuscript reconstructed from the verified research notes and current exact certificates. It is not a verbatim recovery of the previous inaccessible TeX attachment. The source is formatted for phone-width light/dark PDF output. The document contains:

- Pages 2–8: the nonvacuous order-five five-stage obstruction, the twelve retained conditions, the two omitted residuals and an exact rational witness.
- Pages 9–11: extension to the p+1 stage lower bound for every p≥5, including nonzero commutative rings with identity.
- Pages 12–17: the direct order-seven nine-stage lower bound via forward defect growth, reverse row growth and the last nonzero weight. This specializes the existing native theorem [ERKUniform.lean](../../lean/RKCert/ReviewedNative/ERKUniform.lean); the [kernel replay](../../lean/evidence/reviewed-native-erk-uniform/README.md) records its proof status. The [nine-stage upper witness](../erk-seven-factorial/README.md) shows sharpness over all factorial-admissible rings.
- Pages 18–20: the polynomial-model motivation, pictorial integration and the factors in the row identities, after the logical arguments.
- Pages 21–34: the four-stage order-four variety, the two forced principal errors, all six unique norm minimizers with exact certificates, algebraic degrees and the tableaux. See [the complete exact optimization packet](../erk-four-stage-order-four-principal-error-minimizers/README.md) for the replays.

The [earlier weighted stage barrier](../../lower-bounds/erk-weighted-five-stage-barrier.md) is the source for the factorial-extension argument. The new manuscript presents the nonvacuous retained-condition version. Run `python check-stage-five.py` with SymPy to verify the twelve retained identities, unique expansion and two residuals of the five-stage witness exactly.

The PDF can be compiled by ordinary PDFLaTeX using `rk-stage-barriers-and-accuracy.tex`; define `\RKDark` before including the document for its dark theme. Forest, mathtools, amssymb and xcolor are required. This manuscript is mathematical prose; it does not claim that every presentation step is separately formalized in Lean.
