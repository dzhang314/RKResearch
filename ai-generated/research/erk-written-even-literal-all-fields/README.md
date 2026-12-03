# The literal midpoint double rank jump at orders twelve to twenty over every field

Let \(q\in\{6,7,8,9,10\}\). Over **any field**, a strictly
explicit original RK tableau with ordinary rooted order \(2q\)
and original last living coordinate \(e_t\in E_q\) satisfies
\[
                         \dim F_q\ge\dim F_{q-1}+2 .
\]
Grades are rooted sizes minus one. No width, field order,
backward alignment, head shape, or zero-weight count is assumed.
This is a written structural theorem with exact arithmetic,
not a new unconditional stage-count bound or a ring theorem.

Characteristic zero is the previously published
[rank-jump theorem](../erk-written-even-literal-midpoint-rank-jump/README.md).
For positive characteristic \(p\), ordinary order pays
\((2q)!\), so \(p>2q\). We use the
[finite-characteristic transfer](../erk-written-even-literal-finite-characteristic/README.md)
and show that every exceptional scalar gate is either
unnecessary or covered by a sparse or diagonal-only repair.
The exact same
[ERK12 matrix-pattern comparison](../erk-written-erk12-literal-midpoint-all-fields/README.md)
then applies at the other four orders. Its two case proofs
use only \(n=q-1\ge5\); their references to counts
of four other sites or three remaining sites mean,
respectively, at least \(n-1\ge4\) and \(n-2\ge3\).

## 1. The terminal primitive gate is not needed

At an interior common root \(\gamma\) in the nonzero-numerator
comparison, the genuine grade-\((q-1)\) localized input has scalar
\(f=XD/(X-\gamma)\) and head coefficient \(-Q/(X-\gamma)\).
Its reduced numerator is zero, and all its physical rows
away from \(\gamma,t\) can be cleared by an actual \(U\)
correction. If the common scalar axis never becomes detectable
on the measured nonterminal prefix, the remaining reads at
\(\gamma\) also clear. This includes the case of a
numerator-only first read with no second detector.
After one simultaneous \(U\) correction, the vector is thus
supported only at the physical last \(t\), and \(A\) kills it
**on the whole tableau**.

On the other hand the genuine advance has scalar model
\(Jf\) and pure part in \(F_q\), by the paid primitive
defect and pure advance identities. Hence \((Jf)(c)\in F_q\).
The true anchored degree-\(q\) scalar separation from \(F_q\)
forces \(Jf=0\) as a polynomial. Its derivative is the
nonzero \(f\), a contradiction.
Thus every common axis eventually has a scalar removal,
regardless of the numerical endpoint of its primitive.
In the standard case where the diagonal primitive is
nonzero, this also excludes any numerator-only first read:
the later independent detector would force the nonzero
diagonal scalar output to vanish. The original proof
used the terminal evaluation to earn this same eventual
read, not as an additional condition elsewhere.
All coefficient divisions here are paid by order \(2q\).

## 2. Exact classification of the possible zero entries

Write \(d=L_q'\in\mathbb Z[X]\), \(s=\operatorname{lcm}(1,\ldots,2q)\),
\(O_Y=(d(X)-d(Y))/(X-Y)\), and
\(V(X,Y)=sJ_X[XO_Y(X)]\).
Use \(Y\) for source and \(X\) for target.
For \(p>2q\), \(d\) has unit leading coefficient at \(p\)
and simple nonzero roots avoiding 1, as shown in the finite
transfer. Thus in a splitting extension the zeros of the
actual model primitive matrix are exactly \(V(x,y)=0\)
on the ordered grid, including diagonal pairs.
All normalizations and \(s\) are units. Also the exact
[norm refinement](../erk-written-even-literal-finite-norm-resultants/README.md)
proves that no prime above \(2q\) makes an interior mass
test vanish for these five orders.

Let \(A\) be the exact matrix resultant
\(\operatorname{Res}_Y(d(Y),\operatorname{Res}_X(d(X),V))\);
let \(D_0=\operatorname{Res}_Y(d(Y),V(Y,Y))\).
Strip all prime factors \(\le 2q\) from the nonzero integer
resultants and take absolute values, denoted by \(A_*,D_{0*}\).
Then \(D_{0*}\) divides \(A_*\), by the norm product formula.
The replay independently checks
\(\gcd(D_{0*},A_*/D_{0*})=1\) for every \(q\).
Consequently no admissible prime can produce both a zero
diagonal entry and a zero off-diagonal entry. This conclusion
depends only on unit scaling and exact product determinants,
even if the degree of a second resultant polynomial drops.

Next consider \(R(Y,Z)=\operatorname{Res}_X(d(X),V(X,Y)+Z)\).
For any root \(Y=\gamma\) in a splitting extension, at least
two zero entries in that source column require both
\(R(\gamma,0)=0\) and \(\partial_Z R(\gamma,0)=0\):
up to a unit, the product over target roots has at least
two \(Z\) factors. The same test works with source and target
interchanged. Consequently any such concentration prime must
divide both the matrix norm and the corresponding norm of
the first \(Z\) coefficient.
The replay computes both integer gcds after stripping paid
primes. They are 1 in all cases except the *candidate*
source prime \(67\) at \(q=8\).
At 67 the actual simultaneous polynomial gcd
\(\gcd(d(Y),R(Y,0),\partial_Z R(Y,0))\) is 1 in the
prime field, so there is no corresponding root even in
a splitting extension. It follows that every admissible
characteristic admits at most one zero per source column
and per target row.

For every actual diagonal-bad prime, we finally rule out
the necessary affine relation between \(u=X^2d'\)
and \(V(X,\gamma)\) off the offending fixed root \(\gamma\).
In \(\mathbb F_p[Y]/G\), where
\(G=\gcd(d(Y),V(Y,Y))\), reduce the four polynomials
\[
                     u,\quad Xu,\quad V,\quad XV
\]
as polynomials in \(X\), modulo the monic form of \(O_Y(X)\).
This divisor is monic of degree \(n-1\) and reduces at
each root \(Y=\gamma\) to the simple omitted-root polynomial.
Divisibility of an affine relation by it is precisely its
vanishing at every other model. The replay takes the
determinant of the first four coefficient rows of the four
reduced columns, and its gcd with \(G\) is 1 at every
one of the stated diagonal primes. Thus the columns have
rank four at every offending model root, not merely at
one chosen embedding. Nonzero normalizations of the two
pairs of columns do not affect rank. The replay factors
the diagonal norm with fixed certified primes, verifying
the complete products by trial primality checks.

## 3. Use the two written repairs with their exact hypotheses

The fixed integral matrix is invertible by the degree and
double-origin test, irrespective of its zero pattern. If
its diagonal is nonzero, the first repair in the written
[ERK12 comparison](../erk-written-erk12-literal-midpoint-all-fields/README.md)
uses at most one zero per row or column. Its missing-support
\(P_1\) branch needs three supporting models for the commutator
or at least three outside ones for the short coordinate space;
both bounds hold since \(n\ge5\). The one-free with one
missing coordinate uses at least \(n-2\ge3\) other models
and the genuine highest primitive slot. All two-free and
higher-axis fallbacks, including the
[three-to-two common opening](../erk-written-even-literal-three-to-two-opening/README.md),
use the same inequalities for every \(n\ge5\).
The initial mixed-removal argument uses the new global
terminal reasoning in Section 1, not the old scalar
terminal guard.

If some diagonal vanishes, all off-diagonal entries are
nonzero and the affine rank test above applies at every bad
diagonal. The second repair in the same earlier comparison
uses just those assumptions. A nonmixed scalar removal
must be the final free one; its possible earlier own-clock
mark retains the axis. The two special cuts reduce either
to two affine ratios off that node, or to
\(\mathcal J e_\gamma\) proportional to \(u\); the latter
is a constant affine relation and is also excluded.
All other cuts use the same \(P_1,P_2\), one-free and
two-opening tests. These scalar tests use only integers
paid by \(p>2q\), as audited in the finite transfer and
the independent
[algebraic Cauchy-switch companion](../erk-written-even-literal-cauchy-switch-identities/README.md).
The only order-sensitive count is \(n-1\ge4\), already met.

Thus neither zero nor nonzero numerator can occur for
physical-last one-increment flags over any allowed field.
To deduce the statement for the last living coordinate,
restrict through that original stage, keeping all earlier
physical rows. The ordinary order and true rooted grades
restrict, and the relative pure rank cannot increase.
If it were at most one, the genuine paid outgoing invariant
gain would exclude a clock-stable lower pure space, because
it costs at least \(\lfloor q/2\rfloor\ge3\).
The genuine clock image then pays the entire single
increment, and the ordinary field-general linear-algebra
one-escape theorem earns the invariant-core marked-head
flags. This is exactly the finite paid ingress, with no
characteristic-zero flat-head theorem or extra global
rank assumption. The physical-last contradiction applies
to the surviving literal coordinate.
