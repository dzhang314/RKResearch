# Exact numerical tree spaces under prefix restriction and affine change

Over any field, take the literal prefix of a strictly lower-triangular tableau and affinely change one retained read by two distinct coordinate positions. If the original Butcher weight vectors agree at the two positions through rooted size q, the numerical tree space of the resulting conjugated prefix through grade g (rooted size g+1 at most 2q) is exactly the linear image of the corresponding original numerical space by prefix restriction and that affine change.

A separate linear-algebra lemma checks that a selected subspace and its image have the same dimension whenever the chosen map has an exact left inverse on that subspace alone. These results allow the original grade-eight rank to be transferred using explicit tail readback; they do not assume that the unrestricted physical prefix map is injective.

Both ordered sources passed the bounded Lean 4.36.0 check. The fresh public importer prints and audits the two exact theorem types, all with standard axioms only. No numerical stage bound is claimed.
