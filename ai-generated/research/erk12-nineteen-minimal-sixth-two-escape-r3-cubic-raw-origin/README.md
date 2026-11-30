# The raw-origin four-live cubic cannot occur in the ERK12 three-head two-escape case

**Result.** In the strict real width-nineteen ordinary
order-twelve two-escape geometry with \((f_5,f_6)=(5,6)\),
\(r=3\), and at least seven active \(\ell\)-labels,
take the [remaining cubic whole-head fit](../erk12-nineteen-minimal-sixth-two-escape-r3-quadratic/README.md)
of nonzero constant term. If there are exactly four
quiet living labels and the physical origin has zero
ordinary weight, the tableau is impossible.
Both actual grade-three entrances and both true fifth
adjoint ranks are admitted. The real interval stays
**19–21**.

## 1. Three true oriented constraints and the original model

Use grades equal to rooted size minus one.
The actual head \(h,Ch\in F_4\) and \(C^2h\in F_5\)
fit the numerical cubic \(G\) on the actual
\(\ell\)-active sites. There are five effective quiet
labels and four are living. Since \(G(0)\ne0\)
and \(h_1=0\), original row one is quiet and
effective. If a different living quiet peer existed
at its zero clock, \(U_0\) would contain the raw
literal \(e_1\), because it is the full coordinate
plane of all other quiet peers on a living quiet
fibre. This is impossible for a true pure subspace.
Thus \(0\) is the sole raw-only effective quiet label.

The
[actual quiet correction](../erk12-nineteen-minimal-sixth-two-escape-low-degree/README.md#1-the-genuine-quiet-correction-and-the-first-strict-primitive)
with multiplier \(M=X\) makes the first two inputs
supported only on quiet living rows. Their correction
is genuine grade-five \(U\), and its clock mark
stays in \(U\) by true invariance. The head powers
used are \(Ch\in F_4,C^2h\in F_5\); their scalar
terms are \(XG,X^2G\) of degrees at most five.
At the first living quiet row, of nonzero clock \(x\),
both advances are exact by strictness and the
true \(F_6\)-silence of the row. The
[original grade-four reverse \(qA\) test](../erk12-nineteen-minimal-sixth-two-escape-r3-quadratic/README.md#1-one-universally-paid-upper-primitive)
gives the upper law at the last living quiet row
of clock \(y\). The necessary equations are
\[
            \int_0^x XG=\int_0^x X^2G=0,\qquad
            \int_y^1 G=0 .
\]
The two clocks are physically and numerically
distinct. None of these tests assumes a numerical
ordering or a full reverse RK tableau.

For \(S_4\) the hull of the four quiet living
labels, the true degree-eight ordinary \(G\) quadrature
gives \(G S_4\perp P_4\) under the constant weight
on \([0,1]\). Thus the degree-seven parent
\[
                P=G S_4 \ \in\
             \langle\mathscr L_5,\mathscr L_6,\mathscr L_7\rangle
\]
for the ordinary shifted Legendre polynomials.
Both \(x,y\) are omitted by \(G\), because \(G\)
is nonzero at actual quiet living rows.

## 2. Exact lower projection and a finite integral model

Monically normalize \(G\).
Rescaling the first interval by \(X=xZ\) is valid
because \(x\ne0\), even for negative \(x\).
The two lower moments give the one-parameter cubic
\[
 G(X)=X^3+a xX^2-\frac{6a+6}{5}x^2X
                             +\frac{3a+4}{10}x^3 .
\]
For instance the coefficients of the last two terms
are obtained by solving the two linear primitive
equations after retaining the scaled \(Z^2\)
coefficient \(a\).
Use four rows in the three coordinates of
\(\mathscr L_5,\mathscr L_6,\mathscr L_7\):
row 0 evaluates at \(X=x\);
rows 1,2,3 take the \(X^2,X,1\) coefficients
of the remainder by monic \(G\).
The actual polynomial \(P\) is a nonzero kernel
vector. All four maximal minors therefore vanish.
Strip only integer constant content and explicit
powers \(x^0,x^1,x^2,x^0\) respectively from
minors on row triples \(012,013,023,123\).
These are legitimate at an actual \(x\ne0\).
The four remaining \(D_0,\ldots,D_3\) each have
degree five in \(a\), fifteen in \(x\).

Two exact resultants in \(a\),
\(\operatorname{Res}(D_0,D_1)\) and
\(\operatorname{Res}(D_0,D_2)\),
have degree 150. Their primitive common divisor
is \(x^{25}F(x)\), with \(F\) primitive degree 75
(the rational factorization has degrees 15 and 60).
Consequently the original \(x\) is a root of \(F\).
No irreducibility of \(F\) over the rationals is
needed below.

At prime 17 the degree of \(F\) is preserved.
Thus its leading coefficient is a unit, and for
any actual algebraic \(x\) the original \(x\) is
integral over \(\mathbb Z_{(17)}\).
Choose any place of its number field over 17;
its reduction is a root of one of the nine
irreducible factors of \(\bar F\).
Their degrees are \(1,1,1,3,3,4,4,7,51\),
verified by the finite Frobenius tests.
On **each** factor the leading coefficient
of \(D_0\) in \(a\) is a unit in the residue field
(the replay obtains degree five in every field).
So \(D_0(x,a)=0\) gives a monic relation for
the original scaled \(a\) over the localized ring.
In particular it is algebraic and integral
at that place and reduces after extending the place;
we are not taking for granted a reduction of a
possibly unbounded scaled coefficient.
The original \(y\) is also algebraic and integral
at the extended place, since
\(\int_y^1 G=0\) has leading coefficient
\(-1/4\) in \(y\), a prime unit.
No residue division by the original \(x\)
is used in the finite steps, even if its
residue is zero.

## 3. Exhaustive algebraic residue fields, retaining \(y=1\)

In each residue field the four projected
\(a\)-polynomials have a monic linear gcd, so
their actual \(a\) residue is forced in that
field (not just in a real-root search).
The cross product of rows 0 and 1 has nonzero
third coefficient there, and the leading
coefficient of \(\mathscr L_7\) is a unit.
Thus the same rows are independent over
characteristic zero and their cross product
is proportional to the genuine degree-seven
parent \(P\). Its reduction still has degree seven.

The actual parent is divisible by
\(G(X)(X-x)\) because \(x\) is an omitted root.
This monic product retains degrees \(3+1\)
under reduction. In four residue fields the
cross-product parent's division by it has a
nonzero degree-three remainder: these are
immediately impossible. A possible coincidence
of roots mod 17 does not invalidate the product
test, which is an exact divisibility before
specialization.

In the remaining five fields the quotient is
cubic with its leading coefficient preserved.
The full upper primitive, of degree four with
lead \(-1/4\), must vanish with that quotient
at \(y\). Indeed \(y\) is a second omitted
root, distinct from \(x\) in characteristic
zero. Their finite gcd is 1 in all five
fields. This excludes any common root,
including one in a larger finite extension.
The test uses the **whole** upper primitive,
not its quotient by \(X-1\), so \(y=1\) is
covered with no separate exclusion. No
finite field reasoning infers numerical
inequalities for the real clocks.

The replay's finite inventory (ordered as its
verified factorization) is:

| Factor degree | Test at the forced \(a\) residue |
|---:|:---|
| 1 | Nonzero division remainder |
| 1 | Cubic/upper quartic coprime |
| 1 | Cubic/upper quartic coprime |
| 3 | Cubic/upper quartic coprime |
| 3 | Nonzero division remainder |
| 4 | Cubic/upper quartic coprime |
| 4 | Nonzero division remainder |
| 7 | Nonzero division remainder |
| 51 | Cubic/upper quartic coprime |

All nine keep degree five for \(D_0\) and
use the same rank-two row pair \((0,1)\).
Thus every possible algebraic reduction of
any real candidate is excluded.

Run \(\texttt{python3 replay.py}\) for both exact
projections and all nine finite-field gates.
[RawOriginCubicBudget.lean](RawOriginCubicBudget.lean)
independently checks the cleared lower moments,
degree/prime-unit checks and true grade arithmetic
on stock Lean. The original tableau, integrality
and field argument is written.
