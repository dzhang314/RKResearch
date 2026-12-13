# Held exact common-fiber checker for the ordinary moving all-proper hull

**Scope and execution status.** This is one unrun exact checker for
the branch \(L\ne0\) of the
[guarded rational hull](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-moving-all-proper-guarded-rational-hull/README.md).
The separately checked \(L=0\) branch is not tested again. The moving
weighted-origin allocation and other rank tuples are outside scope.
The checker keeps compatible positive algebraic fibers **OPEN**;
these fibers are not tableaux.

## 1. Use two smaller residuals and cancel their quartic term

Retain \(a,S,B,D,K_a,k_i,L,N\) and the \(B=0\) coefficient notation
\(U_0,U_1,P_2\) of the hull. Write \(E_j(B)=E_{j0}+B E_{j1}+B^2E_{j2}\)
for the \(X^j\) coefficient of \(D P-K_a\), \(j=2,1,0\).
In particular the three quadratic coefficients are
\(-k_6,-\alpha k_6,-\alpha_0 k_6\). Thus the exact combinations
\(E_1-\alpha E_2,\ E_0-\alpha_0 E_2\) have degree at most one
in \(B\). At \(B=N/L\) clear just one factor of \(L\):
\[
 \begin{aligned}
 A_1&=L(E_{10}-\alpha E_{20})+N(E_{11}-\alpha E_{21}),\\
 A_0&=L(E_{00}-\alpha_0 E_{20})+N(E_{01}-\alpha_0 E_{21}).
 \end{aligned}
\]
They satisfy \(LA_1=F_1-\alpha F_2,\ LA_0=F_0-\alpha_0 F_2\)
with the original three cleared equations \(F_j\).

The \((a,S)\) bidegree bounds are \((18,4),(19,4)\).
Indeed for \(A_1\) the constant and linear \(B\) residual
bounds are \((11,3),(9,1)\); for \(A_0\) they are
\((12,3),(10,1)\). Multiply by \(L,N\) of bounds
\((7,1),(9,3)\). As \(L,N\) have \(S\)-leaders \(2k_6,k_6\),
the coefficients of \(S^4\) in the two equations are exactly
\[
 [S^4]A_1=(\alpha^2-\alpha_0+\beta)k_6^2
                 =-3a^2k_6^2/50,\qquad
 [S^4]A_0=(\alpha_0\alpha+\beta_0)k_6^2
                 =a^3k_6^2/25 .
\]
Consequently \(C=3A_0+2aA_1\) has bidegree at most
\((19,3)\). The \(S^6\) coefficient of \(F_2\) is \(k_6^3\):
only \(LN E_{21}\) and \(-k_6N^2\) reach degree six.
Thus \(F_2\) has bidegree at most \((24,6)\).
On the original ordinary guard \(L\ne0\), the common
zeros of \(A_1,C,F_2\) are precisely those of \(F_0,F_1,F_2\).
The checker independently multiplies the padded quartic
by \(X^2-SX+B\) for the factor-coefficient table, then
verifies both cancellations as full polynomial identities.

## 2. One small source specialization, not a residue-exclusion argument

At \(a=1\), divide the kernel coefficients by \(k_6=-6864\);
their ascending values are
\[
 (1/429,-9/143,75/143,-25/13,45/13,-3,1).
\]
This follows by exact division of \(H-2L_7\) by \(X-1\);
the coefficients before scaling are
\((-16,432,-3600,13200,-23760,20592,-6864)\).
The value \(k_6\) is a unit at 17. Normalize \(A_1,C\)
by \(k_6^2\) and \(F_2\) by \(k_6^3\), then reduce at 17.
Their ascending polynomials in \(S\) are
\[
        (16,5,12,11,3),\qquad (13,5,11,8),\qquad
        (15,13,11,3,6,15,1).
\tag{1}
\]
All three generic \(S\) degrees \(4,3,6\) are preserved.

Here is an exact Euclidean crosscheck for nonidentity.
The monic versions of the first two polynomials of (1)
are \((11,13,4,15,1)\) and \((8,7,12,1)\).
The monic remainder is \((6,10,1)\), then the next
remainder is \(15S+13\), whose root \(-2\) gives value
\(7\) in the quadratic. For the first and third polynomials,
first reduce the sextic by the monic quartic, giving
\((10,4,9,11)\) or \((4,5,7,1)\) after making it monic.
The monic quadratic remainder is \((12,8,1)\), then
the next remainder is \(S-1\), whose root gives value
\(4\) in that quadratic. Both gcds are units.

Therefore the two padded resultants
\(\operatorname{Res}_S(A_1,C)\), \(\operatorname{Res}_S(A_1,F_2)\)
are nonzero over \(\mathbb Q[a]\), and neither pair has a
common nonvertical factor. This fixed preflight is only
a nonidentity proof, **not** an exclusion at the residue
place or an inference that every actual coefficient has
integral reduction there.

## 3. Exact determinants and a common-fiber check

Remove exact shared vertical content from the three polynomials,
and the individual contents of \(A_1,F_2\). These are guarded:
the radical of the content of \(A_1\) divides \(aH(a)\),
and that of \(F_2\) divides \(H(a)\), by their exact
\(S\)-leaders; the shared content divides both.
All these divisibilities are checked over \(\mathbb Q[a]\)
and multiplied back. No other content of \(C\) is silently
removed. The resulting two determinants are computed directly
as Sylvester determinants of orders 7 and 10 over \(\mathbb Q[a]\),
by fraction-free Bareiss with each division checked exactly.
Their \(a\) degrees are at most \(4\cdot19+3\cdot18=130\)
and \(4\cdot24+6\cdot18=204\), respectively.
Independent exact scalar determinants at four fixed \(a\)
values check the padded specialization of both outputs,
also when a degree drops; they are checks on the direct
determinants, not an interpolation substitution for them.

Take the exact common univariate gcd of both resultant
polynomials, with verified Bézout identity and quotient
multiply-backs. Take its squarefree support and strip
only the exact vertical guard \(aH(a)L_7(a)=0\) via gcd.
All admissible common finite \(S\) roots annihilate both
padded determinants, even if a leading coefficient drops
at that \(a\). However the two determinants could vanish
at different \(S\)'s; a common \(a\) value alone is **not**
a compatible point.

Over the squarefree remaining \(a\)-block \(U\), specialize
all **three** equations jointly in \(\mathbb Q[a]/(U)[S]\).
During Euclid, if a nonzero leading coefficient is not a
unit, split \(U\) by its exact gcd with that coefficient
and restart those two coprime proper blocks. Verify quotient,
coprimality and complete block degree; unit inverses are
verified by Bézout. This computes the same monic joint gcd
over each relevant product of fields without factoring a
full candidate list. The quartic and sextic leaders of the
stripped anchors remain nonzero on the paid \(a\) guard,
and the joint \(S\) gcd has degree at most four.
Check all \(S\)-division and two joint Bézout identities.

The remaining exact guard polynomial is
\[
       L N\,(S^2L-4N)\bigl((a^2-aS)L+N\bigr),
\]
of \(S\) degree at most ten, from \(B=N/L\), the distinct
proper roots, and \(D(a)\ne0\). To test a positive joint
gcd, take its gcd with this guard raised to the degree
of the joint gcd, with exact division and Bézout
verification. All roots removed then violate an exact
guard. Any positive **unguarded** residual is retained
as OPEN, with the entire raw gcd recorded. There is no
numeric real-root test or inference from a negative
discriminant. A unit joint gcd, or an exactly all-guarded
one, rejects the corresponding block.

## Fixed held contract

Verify the local source and the pinned proof and prior
exceptional-result records, then, only after approval,
invoke \(\mathtt{check\_ordinary.py}\) once with the
already available Python-FLINT library and a 60-second
external wall cap. There are no input parameters, fallback
primes, other branches or automatic retries. The \(a\)
intersection is tested as polynomials and coprime blocks,
not enumerated as real or complex roots. There are at
most 130 terminal blocks and 259 block visits, and the
per-block guard-power degree is at most 40. Each exact
check must pass before any outcome is printed.

The JSON gives the verified degree and coefficient
digests of both exact resultants, preflight data,
the uncut common \(a\)-gcd, exact vertical guard and
surviving squarefree block, all coefficient splits,
all joint \(S\) gcds and their outcome, and the checked
Bézout digests. The checker was not executed in preparing
this packet.
