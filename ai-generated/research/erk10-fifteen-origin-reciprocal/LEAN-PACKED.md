# Independent packed integer receipt

The four standard-axiom Lean proofs in
`RKCert.OriginReciprocalPacked`
evaluate the actual determinant on the two polynomial Cramer
vectors, their sum and their difference. At the packed inputs
this uses integer arithmetic only and is independent of SymPy.

Replace each moment \(I_y\) by its integer scaling \(L I_y\),
\(L=27720\), which is divisible by every actual moment
denominator \(1,\ldots,11\). The Cramer vectors are then scaled
by \(L^2\). The first two head rows acquire a factor \(L\),
and the last row a factor \(L^2\), in addition to the common
Cramer-vector scaling. These scalings preserve the zero tests.

Let \(\ell_1\) be the sum of the absolute values of the
integer polynomial coefficients. It is submultiplicative;
multiplying a moment by \(L\) raises its input bound by at
most \(2^{15}\). For polynomials in the formal \(y,c,R,\tau\):
\(B\) has norm at most \(4\), \(P\) has norm at most \(745\),
and \(V\) has norm at most \(6707\).
The two scaled outer moments on a monomial \(T\) have norm
less than \(2^{19}\) and \(2^{28}\), respectively.
A coefficient of a scaled Cramer vector is a difference
of two such products, of norm less than \(2^{48}\);
there are at most three nonzero coefficients per vector.
The tested \(T\)'s (including sum and difference) consequently
have norm less than \(2^{51}\).

For each of the four tests, direct multiplication of the
displayed row formulas now bounds the three scaled head rows
entrywise by \(2^{84}\), \(2^{92}\) and \(2^{112}\).
For the last row, \(F_1 V-E_1 T\) is bounded by \(2^{83}\)
and the scaled \(I(B(F_1 V-E_1T)P y^j)\) by \(2^{110}\);
the two terms of \(\Theta\) are smaller. Thus every determinant
coefficient has absolute value below \(2^{291}\).

The \(c,R,\tau\) degree limits of those rows are, respectively,
\((13,3,1),(14,2,1),(15,3,1)\). This follows from the scaled
outer cuts, whose Cramer vectors have degrees at most \((7,2,0)\),
and the affine \(\tau\)-dependence of \(P\).
Consequently determinant monomials have degrees at most
\((42,8,3)\). Substituting \(c=C,\ R=C^{64},\
\tau=C^{1024}\) makes the exponents \(i+64j+1024k\)
pairwise distinct. With \(C=2^{384}\), a polynomial whose
signed coefficients all have absolute value below \(C/2\)
cannot evaluate to zero unless every coefficient is zero:
reduce by \(C\) and repeatedly remove its low digit.
The four integer equalities therefore independently certify
the entire symbolic polynomial identity, not just one
arithmetic sampling. The mathematical degree and norm
argument is separate from the Lean kernel's integer checks.

Run from ai-generated/lean:

    lean RKCert/ReviewedNative/ERK10OriginReciprocalPacked.lean

The same source passed Lean 4.34.1, 4.35.0, 4.36.0, and
4.37.0-rc1. It does not assert the original conditional full
tableau order or a rational spectrum point.
