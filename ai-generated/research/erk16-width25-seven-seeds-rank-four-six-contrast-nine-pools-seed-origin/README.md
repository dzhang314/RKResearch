# Exactly seven seed labels, rank four, nine output pools and a seed origin

Let an original strictly explicit 25-stage tableau have ordinary
order sixteen over characteristic zero or \(103\). Use original
pure ranks \(f_7=7,f_8=10\) at rooted grade (size minus one).
Assume exactly seven numerical reflected seed labels, blind
rank four, six numerical contrasts, nine nonzero signed \(yb\)
pools, and a physical origin that is a seed. This chart is
impossible. In combination with the
[eight-pool exit](../erk16-width25-seven-seeds-rank-four-six-contrast-eight-pools/README.md),
no seed-origin rank-four six-contrast chart survives in
these two domains. A true origin in contrast with nine
pools is not asserted excluded here.

## 1. The original nine pools and a forward test free of blind leakage

Write \(c=A\mathbf1,\ y=1-c,\ C=\operatorname{diag}(c)\),
\(d=2A^{\mathsf T}(yb)-y^2b\). The
[original census](../erk16-width25-full-eighth-lower-middle-census/README.md)
gives \(f_5=5,f_6=6\), the live zero-seed unit-clock
terminal and full grade-eight band, and the actual
base pair \((Q,P)\) at degrees \((4,3)\) with its
literal first clock mark. Its true contrast is
\(V=ybQ(y)-dP(y)\). The original physical count
\(14+4+6+1=25\) is exact, so there are fourteen
seed rows and six physically distinct contrasts.
Each contrast is a nonzero \(yb\) pool: its unique
off-seed contributor is live, and any raw seed
contribution at that numerical label sums to zero
by the genuine seed relation and the zero \(d\)-pool.

The other three nonzero pools are seed-only and
are roots of \(Q\) by the same seed relation.
These exhaust the possible seed roots of \(Q\).
Indeed the [seventh-seven clock span](../erk16-width25-seven-seeds-seventh-seven-blind-outside/README.md)
has dimension eight and seed read rank \(\min(5,s)\),
where \(s\) is the number of nonzero seed labels of \(Q\).
Its seed kernel is contained in the rank-four blind
carrier, so \(s\ge4\) and at most three of the seven
relative seed labels are roots. Since the physical
origin is seed, \(Q(1)=0\) by purity there, and
label \(1\) is therefore one of the three seed-only
pools. Put \(Q=(1-Y)L\) with \(L\ne0,\ \deg L\le3\).
The two other seed-only roots divide \(L\).

Remove the endpoint \(1\) from the monic nine-pool hull.
The remaining monic polynomial \(F\) of degree eight
has zero \(Y(1-Y)\) moments through degree five, from
the actual ordinary \(yb\)-moments. Its eight distinct
roots outside \(\{0,1\}\) are the six true contrast
labels and the two seed-only roots of \(L\).
By the paid beta Gram,
\[
                   F\in\operatorname{span}(A,B,YB),
                          \qquad A=J_6,\ B=J_7 ,
\]
where \(J_n\) is the monic degree-\(n\) Jacobi polynomial
for \(Y(1-Y)\). The replay uses its rational Rodrigues
construction, which reduces directly at \(103\).

We also need a genuine contrast equation without
postulating zero blind leakage. Let \(U=F_5\cap\mathcal H=
F_6\cap\mathcal H\), the rank-three clock-invariant
kernel from the positive single advance. The actual
\(F_5\) lift \(w\) of \(Q\) has \(Cw\in F_5\): the
true \(YQ\) lift differs from \(yw\in F_6\) by a vector
with zero original seed read, hence by an element of \(U\).
Thus \(C^2w\in F_6\). The blind quotient \(\mathcal H/U\)
has dimension one; write \(\lambda\) for the forward
clock eigenvalue on it.
Write \(q(X)=Q(1-X)\), \(\theta=q(c)-w\).
Its blind values have a compensated representative
\(g\in\mathcal H\), so \(\theta-g\) is supported on
the true contrasts and possibly terminal. The physical
origin is seed and is not an extra supported row.
The two actual masks \(X-\lambda\) and \(X(X-\lambda)\)
send \(g\) into \(U\), whose actual advance is in
\(F_6\) and vanishes at every live zero-seed contrast.
At the first contrast the other supported rows are
later, so these masks give two true zero primitive reads.
The primitive corrections are in \(F_7\) because
\(w,Cw\in F_5,\ C^2w\in F_6\) and \(\deg q\le4\).

In reflected orientation define
\(D_j(x)=I_{x,1}(Y^j Q(Y))\), \(0\le j\le2\).
The two equations at that first actual contrast are
equivalently the masks \(Y-\eta,Y(Y-\eta)\),
where \(\eta=1-\lambda\). Consequently
\[
                     D_0(x)D_2(x)-D_1(x)^2=0
\]
at that actual contrast clock. This elimination is
valid even when \(D_0=0\). It removes the unknown
blind eigenvalue rather than setting a physical tap
to zero. As a polynomial in \(x\), the expression
has exact factor divisibility by \((x-1)^6\):
translate \(Y\) to \(Y-1\) in its moment determinant,
and use \(Q(1)=0\), which gives orders at least
two, three, four at \(x=1\). The first contrast
is not at the stripped endpoint.

## 2. Reverse local fit and the independent Jacobi evaluations

Let \(a,b\) be the last and prior reflected contrast
clocks, and put \(r=b/a\). They are distinct and
outside \(\{0,1\}\). The actual
[full grade-eight reverse identity](../erk16-paid-physical-weak-ingress/README.md),
applied to the true \(Q,P,V\), gives two last unmasked
primitives and the prior \(Y-a\) masked primitive.
After the scalar substitution \(Q=(1-Y)L\),
these give the
[three local rows on the cubic \(L(aX)\)](../erk16-width25-five-contrast-root-one-reverse-only/README.md),
Section 1. Their signed cofactors divide exactly
by \((r-1)^2\), a nonzero original factor; call the
resulting cubic, rescaled back to the reflected variable, \(L^\sharp\).
It represents the true projective fit at rank three
and vanishes at lower rank.

If \(B(a),B(b)\) are not both zero, the two evaluation
rows on \((A,B,YB)\) are linearly independent, by
coprimality and distinctness. Their cross product gives
a normalized representative
\[
 F^\sharp=B(a)B(b)A(Y)+(\mu+\nu Y)B(Y),\quad
 \mu=\frac{aB(a)A(b)-bA(a)B(b)}{b-a},\quad
 \nu=\frac{A(a)B(b)-A(b)B(a)}{b-a}.
\]
Here \(\mu,\nu\) are polynomials, and actual degree
eight gives \(\nu\ne0\). The polynomial
\(W=F^\sharp/((Y-a)(Y-b))\) has degree six at a
solution and contains the two seed-only roots and the
first true contrast root.

The following four forms vanish at every true
independent-outer solution, including local rank loss:

* \(R_0,R_1\), the constant and linear coefficients
  in \(T\) of \(\operatorname{Res}_Y(W,L^\sharp+T)\):
  \(W\) and the true \(L\) share two distinct
  seed-only roots. The replay uses seven exact
  interpolation values of \(T\).
* \(\Delta\), the \(5\)-by-\(5\) Hankel determinant
  from the five original global moments of
  \(Y(1-Y)L Z_6\) through multiplier degree four,
  dividing the six-contrast hull by \((Y-a)(Y-b)\).
* \(G\), the resultant of \(W\) and the forward
  moment determinant of Section 1, after its exact
  factor at \(x=1\) is removed. The first true
  contrast supplies a common finite root.

For the cofactor forms their bidegrees are
\((72,36),(66,33),(40,20),(144,72)\) in \((a,r)\).
If \(L^\sharp\) collapses, each form is still zero;
such a pair must be checked on the original local
rows, not with the zero cofactor.

## 3. Exact axis reduction and geometric checks

Over characteristic \(103\), use fixed \(r\)-resultants
of \((R_0,\Delta),(R_1,\Delta),(\Delta,G)\).
Their degrees are \(2400,2194,4800\) and the monic gcd
has degree \(645\), with factors \(a,a-1,A_6(a)\), where
\[
 A_6=60a^6-672a^5+2828a^4-6000a^3+6935a^2-4200a+1050 .
\]
All possible \(a\ne0,1\) hence reduce to the six
geometric roots of \(A_6\), which lie in \(\mathbb F_{103^4}\).

For characteristic zero the first two resultants
are computed exactly by fixed-degree integer
interpolation after clearing rational denominators.
The replay also checks the rational forms reduce
coefficientwise to the directly modular ones.
Their respective exact degrees \(2400,2194\) and
primitive gcd degree \(1485\) are checked.
Saturating that exact gcd by \(a,a-1,A_6\) removes
degrees \(445,50,150\), leaving degree \(840\) and
leading coefficient \(58\) modulo \(103\).
Its reduction is coprime to the third modular
projection, so it cannot share any rational factor
with the exact third resultant: its unit leading
coefficient makes every nonconstant monic factor
integral at \(103\) and preserves its degree there.
Thus a true characteristic-zero \(a\) also satisfies
\(A_6(a)=0\), and at a place over \(103\) is integral
with \(a\ne0,1\) on reduction. All resultant identities
use fixed Sylvester determinants, so finite shared
roots force zero also at specialized leading loss.

At each of the six reduced \(a\)'s the polynomial
\(\Delta(a,r)\) retains degree 20 in \(r\).
Thus for a characteristic-zero solution \(r\) is
also integral, from its true root condition with
unit leading coefficient. The gcd in \(r\) of the
four specialized forms has just one root,
of multiplicity five, in each fibre. These roots
satisfy \(r\ne0,1,\ ar\ne1,\ \nu\ne0\) directly
on reduction. The six residual \(W\)'s have
degree six and are squarefree, with splitting
degrees \(12,12,20,20,20,20\) over the prime
field. The original three local rows have a
two-dimensional cubic kernel there. On each of
the fifteen possible distinct missing-root pairs,
the two evaluation rows on that cubic plane
are independent. All \(90\) choices therefore
forbid a nonzero cubic.

For the characteristic-zero argument one may
choose an algebraic solution of the rational
necessary scalar equations if any exists, by
the weak Nullstellensatz, encoding nonzero
guards by inverses and using projective charts
for the polynomial fit. The true two missing
roots of \(W\) are integral at the chosen place,
since \(W\)'s leading coefficient remains nonzero
in its normalized cross product. They remain
distinct on reduction by squarefreeness of the
corresponding \(W\). The cubic vector can be
scaled to integral projective coordinates with
a unit entry. The zero conditions at the two
missing roots then survive and are excluded by
the just verified finite fibres. This does not
assume integrality of an original tableau.

If both outer nodes are roots of \(B\), the
actual hull has form \(B(Y)(Y-\lambda)\).
Of the two seed-only roots at least one is a
third distinct \(B\)-root. Impose its zero
evaluation on the original three local cubic
rows. All 210 ordered geometric triples give
rank four at \(103\) (splitting degree four),
and also at split \(1033\). The ordered-root
finite free good-place argument of the
[fixed grid](../erk16-width25-seven-seeds-eighth-trace-grid/README.md)
transfers that last finite test to characteristic
zero. This covers the dependent evaluation case
without interchanging it with \(\nu\ne0\).

Run the exact saturation and geometric replay using
Python and python-flint:

    python3 replay.py

For the purely modular calculation alone:

    python3 replay.py --mod-only
