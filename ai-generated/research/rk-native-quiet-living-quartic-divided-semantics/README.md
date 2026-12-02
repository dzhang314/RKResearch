# Native polynomial semantics of the two Jacobi divided differences

The first true polynomial divided difference has the exact content 13
relative to the gate F tape. The second true divided difference uses
the divided coefficient lists of the first. Both defining polynomial
identities are checked over characteristic-zero fields, including all
singular numerical specializations; there is no division by a possibly
zero scalar. The first and second polynomial evaluation formulas and
both identities passed a separate fresh audit with standard axioms.

Source/fresh passed 4.314s/1.076s. This relates the tape to the genuine
polynomials only; normalized forward and backward primitives and the
actual tableau exclusions are separate modules.
