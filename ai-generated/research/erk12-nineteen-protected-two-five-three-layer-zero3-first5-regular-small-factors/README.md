# All smaller regular zero-old3 fibres are excluded

**Result.** Retain the real strict width-nineteen ordinary
rooted ERK12 protected two/five three-layer no-shared-marker
singleton chart, with original old3 at zero, first clean5,
genuine nonsilence and regular actual repeats at clean9
and clean10, as in the
[exact finite regular projection](../erk12-nineteen-protected-two-five-three-layer-zero3-first5-regular-projection/README.md).
The smaller factors
\(2r-3,\ 6r-5,\ 3r^2-2r-2,\ H_{12}(r)\)
of its original normalized second clock \(r\) are
all impossible. The degree-228 factor is not
handled in this packet.

Use \(s\) for the original raw8/clean9 repeated
clock and \(x\) for actual clean10, whose physical
clean labels are distinct. Let original \(t\ne0\)
be the first clean clock before normalization.
All actual candidates satisfy the genuine polynomial
necessities \(P_2(r,s), K_2(r,s,x), F_1(r,s,t)\),
and \(G_1(r,s,x,t)\) of the regular projection.
In particular \(F_1,G_1\) arise from the original
marker with both actual regular \(g_S\)-head coefficients,
not an assumption about a quotient tableau.

Write \(R_t=\operatorname{Res}_t(F_1,G_1)\) with
the original padded degree-five sizes.
Whenever we use a residue-field test in \(x\),
the exact replay evaluates this polynomial by
16-point interpolation at that prime: its
degree is at most fifteen in \(x\), since \(F_1\)
is independent of \(x\) and \(G_1\) has
\(x\)-degree at most three. Each sample is the
padded ten-by-ten Sylvester determinant, including
any specialized lower \(t\)-degree.
Thus this is exact interpolation of the
coefficient reduction, not a search for
finite-field points.

## 1. The two rational fibres

At \(r=3/2\), \(P_2=(s-2)(7s-9)/2\).
The \(s=2\) choice is the
[already excluded singular9 chart](../erk12-nineteen-protected-two-five-three-layer-zero3-first5-singular-repeat-exit/README.md).
At \(s=9/7\) the actual regular \(K_2\) is quadratic
and has gcd 1 with \(R_t\) over the rationals.

At \(r=5/6\), \(P_2=-s(57s-55)/18\).
The actual \(s\ne0\), so \(s=55/57\), where the
regular \(K_2\) again has degree two and exact
gcd 1 with \(R_t\).
No singular-old-stage assumption is used to
exclude either of these regular alternatives.

## 2. The quadratic degree-drop fibre

If \(3r^2-2r-2=0\), the leading coefficient
of \(P_2\) in \(s\) drops exactly as allowed
in the projection. Its affine equation solves
\(s=(21r+106)/109\). Its pivot is a unit at
61, where the quadratic in \(r\) has preserved
degree and is irreducible. This provides one
exact characteristic-zero number field for both
actual conjugates, and its full residue field
at 61. The replay checks that the specialized
\(K_2\) has degree two there, \(F_1\) has degree
five and the padded \(R_t\) polynomial in \(x\)
has degree fifteen. The gcd of \(K_2,R_t\)
in that field is 1. Because the degrees are
preserved, their characteristic-zero resultant
cannot vanish at an actual conjugate.
There is no attempt to reduce an uncontrolled
real \(x\) or \(t\).

## 3. The two actual finite \(s\)-fibres of \(H_{12}\)

The exact degree-12 polynomial from the
[singular-clean10 proof](../erk12-nineteen-protected-two-five-three-layer-zero3-first5-singular-clean10/README.md)
retains irreducible degree twelve at 181.
Work in its exact field and use that full
residue field.
In this field the earlier genuine
\(P_2(r,s)\) is quadratic with unit leading
coefficient at the place; the \(P_8(r,s)\) of
the singular-clean10 proof also has exact
degree two (its leading coefficient is a nonzero
polynomial of degree below twelve).
Their exact resultant is zero there, so they
have a finite common root. The leading-coefficient
difference of the two polynomials gives their
common affine constraint with a unit leading
coefficient at 181. Hence the common root is
the uniquely recovered \(s_0=-B/A\) of that proof.
The other possible actual \(s\) from \(P_2\)
is \(s_1=-[s]P_2/[s^2]P_2-s_0\), with that
division also a unit.

On the \(s_0\)-fibre the exact singular scalar
clock \(x_0\) of the earlier proof is a genuine
factor of \(K_2(r,s_0,X)\): the constant and
linear \(W\)-coefficients of its defining
\(g_S\) equation both vanish there by \(P_8=0\).
The padded \(W\)-determinant consequently
vanishes there, with the scalar factors divided
in its definition all nonzero at \(x_0\).
Indeed the replay checks \(x_0\notin\{0,1,r,s_0\}\)
by nonzero differences in the full 181 field,
so the true rational argument introduces no
undefined collision ratio. This explains the
exact characteristic-zero factor, not just a
linear common factor observed modulo 181.
The actual regular clean10 cannot be \(x_0\)
by the previously proved original singular
exclusion. Thus divide \(K_2(r,s_0,X)\) by
the exact monic factor \(X-x_0\).
That quotient retains degree one, and its
gcd with \(R_t\) is 1 in the full 181 field.
On the \(s_1\)-fibre no factor is removed;
the quadratic \(K_2(r,s_1,X)\) and \(R_t\)
also have gcd 1 there with both degrees preserved.
Both are exact resultant contradictions in
the original coefficient field, and they
exclude all its real embeddings.

Run `python -B replay.py` with SymPy and python-flint.
The arithmetic is standalone and replays the
true prior marker polynomials and all four
smaller regular factors. No native Lean or
unrestricted stage-count improvement is claimed.
