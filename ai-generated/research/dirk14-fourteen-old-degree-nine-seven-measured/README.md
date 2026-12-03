# A literal fourteen-old degree-nine decoder with seven measured copies

This is a real **old-only** construction for a new
\(14+6\) twenty-slot experiment. Start with each
embedding of the independently verified
[thirteen-old six-measured degree-eight bank](../dirk14-thirteen-old-degree-eight-pure-inlet/README.md).
Append one actual old stage, leaving all earlier rows
unchanged. The result has seven different measured
physical old copies, exact \(F_6,F_7,F_8\) ranks \(4,5,7\),
and a full degree-nine decoder with kernel the original
space \(F_6\). Its actual \(D(d),D(cd),D(c^2d)\) generate
\(B_7P_2\) at grade nine. No new rows, weights, or order
fourteen tableau are asserted.

## Literal appended row and original rooted profiles

Use the unscaled clock \(T\) of the pinned bank and its
physical scale \(c=\lambda T\). Set \(T_{14}=4/5\).
Take the eight actual old stage selectors from the prior
thirteenth row: six coordinate evaluations (including
the old row 13) and the actual two signed \(\beta,\nu\)
selectors. Extend them by zero into physical column 14
and add the actual self coordinate as the ninth selector.
Solve the nine scalar primitive equations on \(P_8(T)\)
for their coefficients. The detector determinant is in
\((7.99,8.01)\,10^{-11}\) on both embeddings. This constructs
one real lower triangular physical row by multiplying the
unscaled row by \(\lambda\); its physical self lies in
\((-.0610,-.0607)\). The appended reflected clock is in
\((.5162,.5164)\), and all seven measured site separations
exceed \(.025\).

The first eight selectors kill the actual earlier \(F_6\)
and \(d=c^3(Ac^2-c^3/3)\), and earlier \(F_7=F_6+\langle
d\rangle\), by the pinned proof. The ninth selector
does not create any low defect: prove size at most
eight purity at row 14 by induction on the rooted
tree. For a child of size at most seven, earlier
original deviations lie in \(F_7\), and the child's
deviation at row 14 is already zero by the induction.
The appended row therefore applies the true scalar
primitive (at degree at most six for these children)
on each such actual input. Products at the root give
the next pure stage profile. In particular \(F_j\)
for \(j\le8\) is the earlier \(F_j\) with an extra
zero coordinate, so its rank is unchanged. Row 14
also pays the two larger scalar primitives \(P_7,P_8\)
individual powers by its defining nine-tap solve,
without assuming all size-nine profiles pure.

Indeed the actual size-nine tree with two unary
roots over a six-leaf corolla, of tree factor \(504\),
has strictly **positive** defect at row 14 in
\((1.60,1.65)\,10^{-6}\):
\[
     (A^2c^6)_{14}-c_{14}^8/56
      =\bigl(A(Ac^6-c^7/7)\bigr)_{14},
\]
where the last identity uses the actual paid
row-14 \(Ac^7=c^8/8\). The independent outward replay
checks all 486 original shapes through nine, with
all 595 required original through-seven measured
evaluations, all 200 through-eight comparisons
at each of the two appended rows, and the strict
literal ninth failure at row 14. It also checks
the literal nonzero size-nine print \(A(cd)\) there.

## Full decoder and unchanged three original marks

The actual \(14\)-column square
\((P_9(c)\mid F_6)\) has guarded pivots. Its determinant
is in \((2.2\,10^{-34},8.1\,10^{-33})\) for each
embedding, with the same ordering of the four
earlier \(F_6\) basis columns as in their replay.
Thus its inverse returns the plain degree-nine
polynomial and has kernel \(F_6\). Since all \(F_6\)
vectors vanish at the seven measured rows, the decoder
on any actual old input agrees individually with
that input at those coordinates.

The three genuine profiles \(d,cd,c^2d\) vanish at
all seven measured rows; the corresponding decoded
polynomials each have their seven-site hull \(B_7\)
as a factor. The determinant of their coefficient
columns at degrees \(7,8,9\) is strictly negative
and nonzero, in \((-3.5\,10^{-6},-1.6\,10^{-7})\).
Therefore these original size-seven, eight, nine
profiles give \(B_7P_2\), not a proposed extra
fifth or sixth independent output direction. The
degree-nine coefficient of the actual \(D(d)\) is
\(>1.24\) on both embeddings, so future leading
coefficient remainder directions cannot simply be
discarded. Neither this old-only realization nor
the strict old-row defect is a full method's
output order claim.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
