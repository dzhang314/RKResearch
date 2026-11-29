# A rational-function eight-row DIRK prefix with two independently movable copy clocks

This is an interval-free **actual forward-prefix** theorem, not an
order-13 tableau or a change of stage bound. For every real a≠0
and r=b/a outside the exact exceptional set below, the prefix has
three genuine exact-copy clocks 0,a,b, an eight-input degree-five
polynomial decoder, and the precise deleted Hermite mode required by
the eight-plus-nine construction.

`generic-eight.json` gives all normalized physical entries and decoder
coefficients over Q(r), as [numerator coefficients, denominator
coefficients] in ascending powers of r. A zero numerator is the empty
array. The normalized clocks in chronological order are

    0, 1/4, 1/2, 3/4, 1, 1, −1, r.

Scale the matrix and clocks by a, and decoder row j by a^(−j), to
obtain arbitrary nonzero first copy a and second copy b=ar.
Rows 0,5,7 (zero-based) are the copies; row 4, at the repeated clock
1, is dirty. All entries above the diagonal are exactly zero.
The first diagonal is zero and the second after scaling is a/8.

## Sharp domain of these displayed rational coefficients

The poles of the literal A,D entries are **exactly** the real zeros of

    r (r+1) (r−1) (3r−2) (16r−5)
      (5r²−5r+1) (32r²−32r+7).

At each such root some reduced rational coefficient has a pole.
This does not rule out a different prefix at a singular ratio.
All required assertions including the full size-seven rank hold at
*every* other real ratio. In particular −5/3 and the two roots of
170r²−165r+36 are **not** excluded. They only annul the first chosen
rank minor. An alternate 4×4 minor on rooted catalog indices
0,2,7,28 is nonzero there by exact polynomial remainders.

## Construction and proof

Keep the six Boole rows in the earlier literal. Write h=A c²−c³/3.
On its dirty rows (A c³−c⁴/4)/h and Ah/h are affine in c;
(A c⁴−c⁵/5)/h and A(ch)/h are quadratic in c. These identities
are determined by exact fitting at the six physical rows and checked
against them. Add a dirty row at −1 whose four higher reads follow
the same fitted polynomials; solve its seven taps against
1,c,c²,c³,c⁴,h,ch. Choose its cubic defect eta by adjoining the
desired primitive at r to the nine feature rows 1,c,...,c⁵,h,ch,c²h
on eight inputs. The 9×9 augmented determinant is affine in eta;
solving it gives

    eta = −(3r²+8r+5)/(288r²−282r+60).

The eight-row dual feature matrix of 1,c,...,c⁵,h,ch is invertible;
its determinant (at physical scale 1) is

    −15 r(r−1)(r+1)(5r²−5r+1)(32r²−32r+7)
       / [4194304(3r−2)(16r−5)].

Use the unique row at r that integrates degrees 0–5 and kills h,ch;
the augmented equation certifies that it also kills c²h. The first
six columns of the inverse feature matrix give the dense decoder D.
`old.py` exhaustively checks the following in the rational function
field, without picking a numerical r:

* At i=0,5,7 both evaluation of D and integration of D equal the
  corresponding literal coordinate and literal tableau row,
  respectively; every row has the specified true row sum.
* For all 85 rooted stage profiles through size 7, all three copies
  have the exact monomial (n/gamma)c^(n−1).
* Decoding is exact for size ≤5. For every size-6 tree the missing
  monomial is in the one-dimensional span of sigma=(B²)', with
  B=X(X−1)(X−r). One nonzero coefficient is
  −1/[12(32r²−32r+7)]; the line really occurs.
* At size 7, the 48 decoded residual polynomials are all in B P3,
  and their quotients actually span P3. The two explicit minors
  cover the full nonsingular domain.

Scaling gives sigma=[X²(X−a)²(X−b)²]' and the same span statements.
To reproduce with Python 3 and SymPy, with the prior Boole JSON
alongside this folder, run `python -B old.py`. The output is the
receipt in `old.txt` and the exact symbolic tableau/decoder in
`generic-eight.json`. The older `bad_monic_irreducible_factors`
key includes the two zeros of **the first minor only**; the later
`true_literal_poles_only` key is the sharp domain just proved.
