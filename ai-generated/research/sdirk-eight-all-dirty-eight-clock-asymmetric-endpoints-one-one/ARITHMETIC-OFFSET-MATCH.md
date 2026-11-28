# Different visible D: the two signed interior offset sets cannot meet

**Result (2026-11-28).** Over every characteristic-zero field, assume an all-dirty strict ten-stage SDIRK tableau of rooted-tree order eight has exactly eight clock labels, D/S endpoint multiplicities, one doubled label in each literal opening triple with the visible labels different, and two true arithmetic openings. Let \(u,v\) be their actual nonzero forward and reflected gaps. Then
\[
 \{u,-u,2u,-2u\}\ \cap\ \{v,-v,2v,-2v\}=\varnothing .
\]
In particular the literal endpoints are the **only** matched oppositely centered pair between the two three-clock readings; a second pair from the two interiors would already give such an overlap. “Signed” here is algebraic and requires no field ordering. These are the six exact overlap ratios, not a scan over possible unequal gaps.

A meeting of the two sets is equivalent to \(v/u\in\{1,-1,2,-2,1/2,-1/2\}\), because \(u,v\ne0\) and the fields have \(2\ne0\). Equal gaps \(v=u\) are covered by the [equal-gap parity proof](ARITHMETIC-EQUAL-GAP.md). For the other five ratios apply the original paid affine arithmetic rows in the [generic asymmetric chart](FRONT-ARITHMETIC-OTHER-CONSTANT.md), after dropping its constant-profile hypothesis. Specifically substitute \(d=h-k(v/u)u\) as a literal clock, with \(k=1\) or \(2\) according as the second or third reflected reading is the other doubled label. The other interior reading is singleton. No relation \(\lambda^2=1\) for those unequal ratios is imported. Constant \(F\) and lower front \(T\) degree have separate proofs; no extra degree condition is imposed on the reflected fit \(T_R\).

## Exact two-clock proofs

Keep \(G\), the original two-front singleton compatibility row, the \(012\) augmented quartic minor, \(Z\), the front graph row cleared by the true Cramer numerator, and \(01\), the original affine minor of the first two rear quartic readings. All hold at true physical rows; no minor requires nonzero rank. Following literal substitution and removal solely of true supports, the exact common \(h\)-projection degrees are:

| \(v/u\) | Reflected A2 | Reflected A3 |
|---:|---:|---:|
| \(-1\) | 3 | 7 |
| \(2\) | 15 | 3 |
| \(1/2\) | 18 | 3 |
| \(-2\) | 3 | 3 |
| \(-1/2\) | 10 | 3 |

Every irreducible factor is checked independently. The residue degree cap uses a simple place of its exact characteristic-zero \(h\)-field and a preserved full nominal degree in at least one primitive \(u\)-row. The unit residue gcd of all required rows then excludes all algebraic residue roots. The only non-unit terminal gcd needs the exact guard line in the A2 ratio-two degree-12 factor, where \(L_4(d)\ne0\) and an exact homogeneous subresultant guard certificate excludes the whole common line. The replay neither treats modular guard zeros as exact zeros nor uses an identically zero resultant as a projection.

A small exact inference from this is that, after the obligatory physical endpoint pair at \(a=-b\), neither interior clock on one end can equal minus either interior clock from the other end. The result does not constrain other generic unequal gaps and does not close the prior rear-star intersection.

## Replay

Python 3, SymPy 1.14 and python-flint 0.8, with optional `RK_MP_LIB` from the earlier exact packets:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python arithmetic_offset_match.py

No unrestricted stage-count claim follows.
