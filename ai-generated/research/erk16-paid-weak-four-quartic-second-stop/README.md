# Weak-four quartic: all paid fields from the second distinct reverse stop

Let \(K\) be a field with \(16!\ne0\), let \(Q\) and \(Z\) be quartics,
and let \(a,c\) be distinct nonzero roots of \(Z\), with \(Q(a)\ne0\).
Suppose \(QZ\) annihilates scalar degrees zero through six for the
weight \(X\). The following three stopped moments are inconsistent:
\[
 I_{0,a}(XQ)=I_{0,a}(X^2Q)=0,\qquad
 I_{0,c}(X(X-a)Q)=0 .
\]
This is a sign-free scalar exclusion, in characteristic zero and in
every positive characteristic greater than 16. Its extra scalar
test, compared to the earlier two-moment companion comparison, is
paid at an actual original row even with repeats.

## The genuine second read (including repeated physical rows)

In the original four-numerical-label contrast branch of the
[paid physical ingress](../erk16-paid-physical-weak-ingress/README.md),
\(a\) is the clock of the physically latest active contrast row.
Choose the physically latest active contrast row with clock
different from \(a\); its clock is \(c\). It exists because there are
four numerical contrast labels. Every active contrast row *later*
than this second row has clock \(a\). Earlier rows, the current row
and inactive rows do not contribute to the strict transpose read.
Thus \(N((y-a)V)\) is zero at this second row. Apply the actual
stopped-port identity in §3 of the paid ingress with \(R=X-a\),
of degree one: it gives \(b_i I_{0,c}(X(X-a)Q)=0\).
The physical row in contrast has \(b_i\ne0\) and \(c\ne0\).
This uses the same \(Q\) and same real row trace as the two
first-stop moments, and asserts no sorting of the numerical labels.

## The simultaneous compound kernel earns the factor \(Q\)

Use the weak-four pencil \(S+\mu J\) and normalized monic polynomial
\(T_a(aY)/d(a)\) from the
[companion construction](../erk16-weak-pencil-exterior-power-exits/README.md).
There \(d(a)=a^7 J(a)\operatorname{lc}(S)\ne0\). Scale \(Q\) to monic;
its normalized polynomial \(\widehat Q(Y)=a^{-4}Q(aY)\) is a degree-four
factor of that degree-seven polynomial. Let \(E_i\) be the coefficient
of \(Z^i\) in the compound operator \(\bigwedge^4(I+ZC)\) for its
monic companion \(C\). This family commutes: \(\bigwedge^4\) is
multiplicative, and the matrices \(I+ZC\) commute for two formal
parameters; compare their independent coefficients.

Over an algebraic closure, the diagonal tuple for the four roots
of \(\widehat Q\), counted with multiplicity, consists of their four
elementary symmetric values. Its two first stopped moments make the
corresponding diagonal entry zero in each of \(M_0,M_1\), the two
weighted sums of the \(E_i\). It also makes each of \(M_0+M_1\) and
\(M_0-M_1\) singular. Consequently the four determinant polynomials
with the companion columns cleared vanish at \(a\). Their exact
degrees are 280. The certified CRT construction is identical to the
[cubic comparison](../erk16-paid-weak-five-cubic-reflected-exit/README.md),
now with coefficient bounds of at most 1037 bits and CRT modulus
1047 bits. Two exact integer resultants suffice: those of the first
determinant with the second and with the sum determinant. After
removing paid factors, the gcd is the stated product of three
positive moduli with 8, 12 and 687 decimal digits. Every possible
characteristic must divide one of them; no factorization of the
last modulus is needed.

A matching diagonal tuple really occurs on a simultaneous
eigenvector, not necessarily on the original standard wedge basis.
To see this, work over the (infinite) algebraic closure and choose
one linear combination of the commuting \(E_i\) that distinguishes
their finitely many different diagonal tuples. Its generalized
eigenspace for the selected value is nonzero. Each \(E_i\) preserves
it, with that tuple's sole eigenvalue. This last assertion follows
from the common triangular filtration, by intersecting with the
generalized eigenspace: only the diagonal factors for the selected
value remain. The shifted operators on that generalized eigenspace
are commuting nilpotents, so successively taking their nonzero,
invariant kernels produces a common nonzero eigenvector. For the
actual \(\widehat Q\) this vector lies in
\(\ker M_0\cap\ker M_1\).
Thus whenever that intersection is one-dimensional, the entire
quartic \(\widehat Q\) is forced by the eigenvalues on the line.
No simple-root assumption on the companion is involved.

## Exact composite-modulus replay

For each of the three moduli, unit Euclidean division of the four
first-stop determinant polynomials gives a monic linear gcd,
fixing \(a\) at a single residue value. The value is nonzero and
\(J(a)\ne0\) at all prime factors, verified by unit tests. The
replay reconstructs the normalized companion at that value.
Row reduction of the stacked unscaled \(M_0,M_1\) uses only unit
pivots and leaves exactly one free coefficient (matrix width 35).
Hence the same one-dimensional kernel claim holds in every
residue field and any algebraic extension. Evaluating each \(E_i\)
on the normalized common eigenline recovers \(\widehat Q\) as
the monic elementary-symmetric polynomial, with coefficients in
the composite residue ring. Exact monic division supplies the
complementary cubic \(\widehat R\).

Since \(c\ne a\) and \(Z(c)=0\), the true second coordinate
\(\xi=c/a\) is a root of \(\widehat R\), whether or not a repeated
root elsewhere occurs. Dividing the third stopped test by a
nonzero power of \(a\) makes it the evaluation of the anchored
primitive of \(Y(Y-1)\widehat Q\) at \(\xi\). These last primitive
denominators are paid. The complementary cubic and this primitive
have unit Euclidean gcd 1 on all three moduli. This excludes
\(\xi\) after specialization at every prime in question, not just
in the corresponding prime field. In characteristic zero the first
of the two exact resultants is already nonzero.

Run **python3 replay.py** with NumPy, SymPy and python-flint and
the pinned two comparison packets as adjacent folders. Neither a
native Lean result nor a complete arbitrary-ring ERK16 bound is
asserted here; the weak-five quartic is separate.
