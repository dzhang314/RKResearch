# Real DIRK14 M6 (1,2): all proper-clock, quadratic leading, and double-root degenerations of the paid fourth law are impossible

**Scope.** Original real ordinary order-14 width-19 DIRK,
full \(E_{11}\), original M6 \((1,2)\), nonzero numerical
\(q\)-pools, actual nonlocal cubic \(d\), zero \(bw\)-pools,
true \(F_4=U_f,\ h=e=2\) with two genuine proper mismatches,
and the actual both-late nongrid chart. All three proper weighted
predecessors of the second signed copy \(p\) occur before the
first copy \(j\) in reverse; the sole exterior is between \(j,p\).
Use the **regular** \(R(U,z)=0\) branch of the
[paid local fourth norm](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-local-norm-with-debit/README.md).
Normalize the first proper clock to 1 and the next actual
proper clocks to \(b,c\) in physical order. Write \(U,V\)
for their genuine signed rates and \(z\) for the actual pair
clock. We prove the *polynomial* \(R(U,s)\) at any actual
rate has nonzero degree-two leading coefficient, nonzero
discriminant, and no roots at \(1,b,c\). Along with the
earlier guarded zero-clock result, only two simple nonzero
roots avoiding the proper labels can remain. There is no
exclusion of the remaining values or any larger stage result.

## 1. Exact rate equations and what each solves for

Write \(R(U,s)=r_2(U)s^2+r_1(U)s+r_0(U)\).
The pinned clock-law coefficient table is exact; for example
its \(U^3\) coefficient is
\[
 216(s-1)\bigl((c^2-4c+1)s+c^2+c\bigr).
\]
Consequently \(r_2\) has \(U\)-degree at most 3,
\(R(U,1)\) at most 2, and the discriminant
\(r_1^2-4r_2r_0\) has degree at most 6, with leading
coefficient \(216^2(2c^2-3c+1)^2\).
Also \(R(U,b)\) is exactly divisible by \(U\ne0\).
The exact factor
\(L_*(b,c,U)=b(2b-c)(b-c)-6(c-1)(c-2)U\)
of \(R(U,c)\) cannot vanish by the
[two artificial contact rate exclusions](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-interposed-two-artificial-contact-rates/README.md).
The quotient has degree at most two in \(U\). All divisions
are polynomial identities over the original coefficient
field. There is no reduction-based deletion of a root.

Use these exact \(U\)-polynomials separately to cover
the possible degenerations. The relevant polynomial has
a unit leading coefficient in every checked place.
* If \(r_2=0\), the other coefficient \(r_1\) is a unit
  in the complete monic cubic \(U\)-algebra. Thus the
  actual \(z=-r_0/r_1\).
* If \(R(U,t)=0\) for \(t=1,b,c\), use respectively
  \(R(U,1),R(U,b)/U,R(U,c)/L_*\). The appropriate quadratic
  \(U\)-algebra has \(r_2\) a unit. Its exact root \(t\)
  of \(R(U,s)\) is not an actual pair clock. Hence
  \(z=-r_1/r_2-t\), including if the two algebraic
  roots are the same (which cannot give an actual
  distinct clock).
* If \(r_1^2-4r_2r_0=0\), retain all six degrees of its
  \(U\)-equation. The actual leading \(r_2\ne0\) follows
  already from the first case and is a unit throughout
  this algebra. Completing the square gives
  \(z=-r_1/(2r_2)\). Do not discard any discriminant
  root with multiplicity in the \(U\)-algebra.

In every branch the true third equation \(F_n(U,V)=0\)
has degree at most two in \(V\); its quadratic leading
coefficient is a unit at every complete possible \(U\) place.
Retain the **whole** degree-two algebra in \(V\), not a
particular factor or chosen root.

## 2. Both actual exterior probes, no exterior clock residue

The actual fourth low filter pays \(W=-M_0/B_z\) from
the original low signed equation, both \(M_0,B_z\ne0\).
At the exterior, actual \(N((y-X)d)\) gives the signed
cubic \(B(X)=0\) from all four actual weighted donors
through \(j\), killing the exterior diagonal. Independently
the actual degree-five scalar hull \(q_5=y\prod_{t=1,b,c,z}(y-t)\)
has cubic defect \(J_3\) vanishing at \(X\) and \(z\);
the latter uses the sum of the two physical copy equations,
including cancellation of the opposite local terms.
Thus \(Q=J_3/(y-z)\) is a degree-at-most-two polynomial
with root \(X\), as paid in the
[local-term-corrected exceptional proof §3](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-interposed-exceptional-local-debit-repair/README.md).
A padded \((2,3)\) determinant of \(Q,B\) must be zero,
even if a leading coefficient in \(X\) drops. We use
neither a pure exterior mean nor the higher quartic to
obtain these five exclusions.

At each complete split prime the six fixed proper roots
are simple and nonendpoint; every one of the 120 ordered
triples is retained. The replays give nonzero norms of
the defining rate-polynomial leading coefficient and the
paid pivots \(r_1\) or \(r_2\), and of the leading \(F_n\)
coefficient. Hence every characteristic-zero candidate
\(U\) and then \(V\) is integral at the selected places
by successive monic normalizations; no modular lift to
a real tableau is assumed. Normalized \(z\) is integral
by its literal formula and a unit denominator. Over
the full resulting \(U,V\)-algebra, all true differences
and ratios needed to compute \(Q,B\), and the true
fourth pivot, are units. The padded determinant is a
unit everywhere, contradicting its necessary exact
vanishing, independently of integrality of \(X\).

In each prime the degree-counted \(U\) places are 360
for the leading degeneration, 240 for each of the
three fake proper-clock branches, and 720 for the
discriminant, each with two full \(V\) degrees. Both
modes use complete quotient algebras (FLINT resultant
arithmetic versus independent standard-library Bézout
and norm arithmetic) and separate cardinal/Gaussian
moments and determinant expansions. No factorization,
native compiler, or numerical fit is used.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

