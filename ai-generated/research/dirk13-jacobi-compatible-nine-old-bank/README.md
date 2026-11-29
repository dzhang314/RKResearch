# An actual nine-stage old DIRK bank with Jacobi-compatible real copy sites

This is a literal old lower-triangular block and a true six-coefficient
decoder. It is **not** an order-thirteen tableau. Let z be the smallest
real root of `33z⁴−132z³+168z²−72z+8`; the irreducible quartic has
exactly one root in (0,1/4) and no smaller real root. After scaling
by 1/2 the three pure copy clocks are `1/2, z/2, 1−z/2`. All are roots
of the shifted Legendre derivative L′₆. They are not the arithmetic
progression of the earlier Boole copy architecture.

`changed-bank.json` encodes every entry of the **normalized** 9×9
matrix A₀, the 6×9 decoder D and the nine normalized clocks in ascending
powers of z. For physical scale 1/2 multiply A₀ and the clocks by 1/2
and decoder row j by 2^j, j=0,…,5. The physical chronology is
`0,1/8,1/4,3/8,1/2,1/2,−1/2,z/2,1−z/2`. Rows 5,7,8 (zero-based)
are the three distinct integrated copies, not the dirty row 4.

The construction retains the six standard Boole rows. On their dirty
positions the true quartic primitive and A h are affine in the clock
times the cubic h, and the quintic and A(C h) are quadratic times
h. A new dirty row at −1 is solved against the seven actual vectors
1,c,c²,c³,c⁴,h,Ch. For the next pure row at z the six scalar reads
(degrees 0–5) and three true dirty reads (h,Ch,C²h) must have a joint
solution in eight taps. The augmented 9×9 determinant is affine in the
unknown dirty cubic; its coefficient is nonzero in Q(z). Solve it and
then the nine actual equations for the final pure row at 2−z. The
resulting nine feature rows are linearly independent in that field,
so their dual defines D. All eliminations use exact field arithmetic,
with nonzero pivots; no specialization of unknown real quantities.

`bank.py` checks the actual nine row sums, the evaluations of D at
all four pure points (origin and three copies) as literal coordinate
vectors, and A₀'s four physical rows as the integrals of D. It separately
enumerates 85 rooted stage vectors through size seven, verifies all
four sites' true purity and exact decoding for every tree through size
six. Run `python3 -B bank.py /tmp/changed-bank.json` with SymPy and
compare to the archived file. The earlier scalar/cubic setting is in
[the order-eleven bridge packet](../dirk13-seventeen-one-exception-bridge/README.md).
