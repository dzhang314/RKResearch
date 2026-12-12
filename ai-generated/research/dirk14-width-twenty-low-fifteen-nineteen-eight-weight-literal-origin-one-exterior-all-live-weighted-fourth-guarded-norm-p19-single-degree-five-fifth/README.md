# Fifth companion at the sole simple-good degree-five residue factor

**Unrun source-only pilot.** This is just the real DIRK14 normalized
width-twenty seven-pair chart with ranks \((12,15,19,20)\), eight
ordinary nonzero weights, literal weighted origin, one ordinarily
weighted exterior singleton, noninvariant \(F_6^0\), three live
early proper heads, first physically weighted nonorigin raw at the
fourth proper debut, and all five ghosts before the third proper raw.
It treats only one residue factor at 19, not all simple-good
degree strata or all real parameters.

## 1. Recover that one factor without a parameter-field scan

The [structural norm receipt](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division/OUTCOME.md)
gives the full degree-6360 \(\overline{\mathcal N_\sharp}\),
with a characteristic-zero 19-unit leading coefficient. The
[census](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-residue-degree-census/OUTCOME.md) counts exactly one
irreducible factor of degree five. It occurs with multiplicity
one and with a nonzero square-free residue clock hull. Its
individual polynomial has not yet been extracted in this pilot.

Let \(n\) be the checked monic normalization of the input,
\(d=\gcd(n,n')\), \(w=n/d\), and \(s=w/\gcd(w,d)\).
A multiplicity-one factor occurs in \(s\) once. A factor of
multiplicity \(m\ge2\) with \(19\nmid m\) occurs once in
\(w\) and at least once in \(d\), so it is removed. If \(19\mid m\),
it is already absent from \(w\). Thus \(s\) is exactly the
multiplicity-one layer, without requiring a decomposition of
the other layers. Set \(b=\gcd(s,C_0\mathcal D)\) for the
same reduced zero-clock and discriminant polynomials and put
\(g=s/b\). The script checks the verified degree 4788 of
\(g\), squarefreeness, and coprimality with \(C_0\mathcal D\).
These are selections for the pilot, not exclusions of
factors not selected.

In that fixed ground modulus compute the fifth Frobenius
value by five steps. Extract
\[
             f_5=\frac{\gcd(g,T^{19^5}-T)}
                             {\gcd(g,T^{19}-T)}.
\]
The exact quotient has degree five and is monic. Its degree
five, complete Frobenius identity, and no linear factor test
certify irreducibility independently, since five is prime.
The script verifies \(f_5\mid n\) and \(f_5\nmid d\).
No other parameter residue factor is split or enumerated.

## 2. Integral clocks and the roles at the chosen place

An actual parameter in the chart is a root of the
nonzero characteristic-zero \(\mathcal N_\sharp\), with
coefficients integral at 19 and a 19-unit leader. It is
therefore algebraic and integral at every place above 19:
if the parameter has negative valuation, the leading term
is uniquely of least valuation. At a place where the
parameter reduces to a root of \(f_5\), all actual hull
roots are integral in an extension, by the monic integral
hull. The reduction \(W_{\bar\theta}\) is of degree seven
with seven distinct nonzero roots, since \(f_5\) is good.
Reducing the actual monic factorization therefore gives a
bijection between actual and residue root slots. There is no
coalescent clock or hull root at infinity in this pilot.

Split this one septic over the degree-five parameter field.
If the relative factor degrees have least common multiple
\(m\), then the partition of seven gives \(m\le12\).
In a field of absolute degree \(5m\), choose one root
of \(f_5\), verify its complete 19-Frobenius orbit, and
recover all seven hull roots and their relative Frobenius
cycles. Verify the factorizations, including all root
multiplicities. All five choices of \(\bar\theta\)
are conjugate over the ground field, and the polynomial
tests commute with that conjugation. There is no
identification of original stages and no claim of
ordered-real-field Galois transport.

Check exactly \(7\cdot6\binom52=420\) roles
\((r,u;\{a,b\})\), with distinct role indices. The distinguished
third is \(u\), fourth \(r\), and first two are unordered
for these particular tests. The original actual role is
among these choices, and the fifth proper debut uses one
of the three remaining hull root slots as proved in the
[calibration used by the fifth-companion packet](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-pilot/README.md#3-fifth-linear-test-with-exact-clearing-before-any-specialization).
Each role uses the homogeneous \(M,F\) from the
[two-cubic proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight/README.md),
and the finite gcd/infinity test is checked against its
actual padded \(6\times6\) Sylvester determinant.

**Why one projective point is expected, and why an extra
one is an audit failure.** Work over the formal parameter
neighborhood of the chosen root of \(f_5\). Every simple hull
root lifts over its splitting field by formal Hensel lifting,
and every divisor \(B_\sharp\) is a unit at the residue
roles. The reduced \(\mathcal N_\sharp\) is the product of
all 420 local role quotients \(R/B_\sharp\), each a
power series. It has a simple zero there because \(f_5\)
has multiplicity one and is separable. Exactly one role
resultant vanishes, of order exactly one. Frobenius
fixes that role, so fixes \(r,u\) individually and the
unordered pair as a set. The code still inspects all 420
rather than skipping any by invariance.

For that role the specialized Sylvester matrix has corank one:
a matrix of corank \(k\) at specialization has determinant
vanishing to order at least \(k\), by row and column elimination
over the power-series ring. For two nonzero binary cubics,
the corank is the degree of their homogeneous common divisor:
if that divisor has degree \(k\), the relations between
the cubics with quadratic multipliers are the relatively
prime complementary factors times polynomials of degree
\(k-1\). If either cubic is identically zero the corank is
at least three. Thus the common divisor has degree one,
and gives exactly one common projective point. This accounts
for both a finite linear gcd and a constant finite gcd
with both cubic leaders zero (infinity). The code records
the whole pair census and requires exactly this count and
projective classification; a mismatch stops as a diagnostic,
not as an exclusion.

## 3. Check only that point with the exact fifth companion

The [earlier fifth-companion proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-pilot/README.md#3-fifth-linear-test-with-exact-clearing-before-any-specialization)
gives the genuine linear fifth test through the original
trees, the denominator-cleared Hermite expression and the
exact monic clock-factor division before specializing.
Use its unmodified coefficient functions. For each of the
three omitted root slots \(e\), the cleared necessary
equation is affine in \(D\). Their product is the cubic
\(K\) for that four-role. Compute it as the determinant on
the degree-three complementary quotient algebra and
independently as the product of the exact three individual
affine expressions. The two complete polynomials must agree.
The normalizations of \(M,F\) and of their guard are
independently checked at this role using only the now
proved nonzero and distinct clock factors. The exponent,
sign and quotient conventions are the same as that packet.

There is **no** assumption of diagonal integrality.
At an actual tableau with this place the necessary
polynomial equations imply the existence of a common
projective residue \([d_0:d_1]\) after extending the place:
use primitive integral projective coordinates for its
actual \(D\). The lifted hull is algebraic and the simple
residue pair ensures that at least one of its characteristic-zero
cubics is nonzero, so the actual diagonal (if one exists)
is algebraic over the hull field. Polynomial equations
are homogenized to degree three first, then reduced.
For finite \(D\) check \(K(D)\) and the product of the
three affine evaluations at the linear gcd root.
For infinity check the homogeneous cubic leader, independently
the product of the three affine leading coefficients
(zero if the corresponding affine expression is constant or
identically zero). If the single point satisfies the fifth
equation, record its full field, roles and equations, including
guard status. If it does not, all roles are excluded by the
necessary equations at the single factor \(f_5\).
No conclusion about any other factor follows.

In particular a reduced guard zero alone never excludes a
point, and a finite surviving point, or an infinity survivor,
does not prove existence of a lift or a tableau. This pilot
does not change the unrestricted real stage interval.
The separate [resource plan](LIMITS.md) gives the full
bounds; the script is unrun.

~~~sh
sha256sum -c SHA256SUMS
bash fifth5.sh
~~~
