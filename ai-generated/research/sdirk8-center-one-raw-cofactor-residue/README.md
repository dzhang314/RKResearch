# First actual center-one cofactor at residue 1031

The Lean theorem `actual_center_one_raw_r0_residue` identifies the
positive cofactor of the actual columns 1, 2, 3 with the recorded
polynomial under the oriented map from the prime field. It assumes
neither a root of the complement polynomial nor a cofactor pivot.

The generator pins nine input sources and checks modular convolution
against the scalar determinant at 27 distinct points. The packed signed
carry is validated again by stock Lean `decide`, using the actual fitted
columns. This does not certify the other two cofactors or the minor.

From the repository root, supply its absolute path and a nonexistent
absolute output directory outside the checkout to the Python script.
Compare the generated Lean and receipt hashes to the included receipt.
