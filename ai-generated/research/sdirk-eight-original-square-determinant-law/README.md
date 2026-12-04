# Five-coordinate determinant laws for the ordinary and detected signed squares

The commutator associated with a Runge–Kutta tableau is CA−AC−A², with C diagonal and c=A1. Apply it to four stage vectors and put the square of the stage-order-two defect in a fifth column. Under the hypotheses below, the five-by-five determinant formed by sampling these columns at any five stages vanishes. No leading four-by-four minor, spatial order of sampling, or distinctness of the abscissae is needed.

For an ordinary order-eight lower-triangular tableau of width at most ten and nonzero diagonal entries, the four inputs may be any elements of the span of tree weight vectors through grade two (tree order three). The commutator images and square of 2Ac−c² all belong to the same four-dimensional space of fourth-grade defects. Sampling is linear, so the matrix cannot have five independent columns.

For a common nonzero diagonal and a detected ordinary weighted defect, the same conclusion holds for the signed, reflected problem. The original output weight at a stage is denoted by bᵢ. The rank bound for the annihilator of the third-grade tree space is four. It contains each of the four signed commutator images and a fifth vector of the form bᵢqᵢ², where q is a true second-grade ordinary defect and the actual signed second defect is bᵢqᵢ. Dividing each of these five entries by bᵢ on a live row turns the last entry into the square of the normalized signed defect. The native theorem uses field division, which returns zero at a zero denominator; necessary determinant vanishing continues to hold there. This is not a license to normalize the tableau at a silent stage when reconstructing coefficients.

The doubly scaled defect used here is 2Ac−c² (and its signed counterpart); its square is four times the square of Ac−c²/2. The four concrete column inputs are 1, c, c², (A−gI)²1 on the ordinary side, and their weighted objects with 1−c and the transposed strict matrix on the signed side.

On the nine-edge forward-vertical chart, the preceding seven-node theorem supplies the required detection. The endpoint therefore applies the exact determinant identity without an additional hypothesis of weighted detection. It does **not** establish that any particular numerical or algebraic determinant contradicts the identity, and does not change the stage-count interval.

## Independent convention check, not a native linkage

`square-scale.py` evaluates the archived reconstructed five-row model at both full reduced diagonal algebras and at each of 1009, 1013 and 1033. It tests both unit seed weights and the nonconstant normalizing vector (2,3,5,7,11), checks all twenty commutator entries and five squared defects, and recovers exactly four times the archived zero-based projective factor 19 with its original denominator. These are coordinate and scaling checks on archived candidates, **not** a proof that the original tableau prefix has the computed entries. The Lean determinant-law theorem uses no residue calculations.

Run from this directory with Python and python-flint:
```sh
python3 -B square-scale.py | diff -u square-scale-exact.txt -
```
