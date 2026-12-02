# Real DIRK14 M6 (1,2): all real stage-15 ghost clocks lie in a symmetric cubic locus

**Exact scope.** Take the original real order-14 width-19 M6
\((k,z_{\rm rank})=(1,2)\) zero-pooled \(bw\), actual
\(F_4=U_f\) chart of the
[literal raw-15 two-cubic gate](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-raw15-fixed-exclusion/README.md).
It includes full \(E_{11}\), the no-late third proper cut,
\(h=e=2\) with two proper mismatches or an origin share
and a proper mismatch, and the actual reverse core clock
\(\theta\) distinct from the two shared roots. The additional
physical forward raw 15 has **original zero ordinary
weight**, nonzero actual \(d^\sharp\), and three higher
physical proper ordinary rows plus the literal terminal.
Here \(a,b,c\) are those three (positive) reflected proper
abscissae in true reverse order; \(z=1-\theta\) is its
reflected clock. Neither their numerical ordering nor a
sign of the individual \(d^\sharp\) entries is assumed.

The required \(z\) is one of a rigorously isolated set of
22 real non-grid candidates across all twenty unordered
triples \(\{a,b,c\}\). For each such \(z\) and each
physical ordering there are at most three possible
\(D_b=d^\sharp_b/v_b\) still satisfying the two original
signed cubics. This is a **finite necessary locus**,
not an exclusion of the nongrid case, the remaining cut
geometries, or a stronger unrestricted stage bound.

## 1. Exact two-cubic determinant over the characteristic-zero coefficient field

Use the actual \(P,Q\) of the cited gate, computed from
\(Nd^\sharp\) at the third true weighted proper row and
\(N((Y-z)d^\sharp)\) at the actual extra raw. Both are paid
at \(M_4,M_5\), with the local \(\ell\) term absent.
Their derivations already paid \(D_a,D_b,D_c\ne0\),
the exact primitive \(\xi_t=-I(Y(Y-a)(Y-b)(Y-c))(t)\ne0\)
at the three marks, and \(z\notin\{a,b,c\}\).
The pivot \(D=A D_b+B\) in their formulas is nonzero
from the actual \(J(z)=0\) relation. No additional
condition on an unobserved later proper diagonal is used.

Divide all reflected clocks and all \(N\) entries by
\(a>0\), leaving ordinary weights unchanged. The two
moment equations are homogeneous in this change:
\(D_b\) scales by \(a^{-3}\), the affine \(L_4,H\) by
\(a^{-1}\), the quadratic \(L_5,K_2\) by \(a^{-2}\).
In the next identity write \(a=1\), and use \(b,c,z,X\)
for the normalized variables (\(X=D_b\) after this
scaling). Put
\[
\begin{split}
 F_a&=10bc-5b-5c+3,\\
 F_b&=3b^2-5bc-5b+10c,\\
 F_c&=5bc-10b-3c^2+5c .
\end{split}
\]
These are the three original nonzero primitives times
checked powers and signs: \(\xi_1=F_a/60\),
\(\xi_b=b^3F_b/60\), \(\xi_c=-c^3F_c/60\).

Clear original rational coefficients by
\[
\begin{split}
 P_0&=259200\,b(b-1)^3(b-c)(c-1)\,P,\\
 Q_0&=\frac{43200\,b(b-1)^3(b-c)^2(c-1)^2}
 {(z-1)(z-b)(z-c)^2}\,Q .
\end{split}
\]
Every divisor is an earned nonzero true clock or
clock difference. The \(z\)-factors of \(Q\) here are
removed only on the physical no-alias branch already
proved, not removed from a reduction modulo a prime.
The check expands both expressions exactly into
\(\mathbb Z[X,b,c,z]\). Their \(X\)-degrees are at
most three after all specializations.

Let \(s=a+b+c,\ t=ab+ac+bc,\ u=abc\), and define
the following homogeneous symmetric expression (the
cubic in \(z\) has total degree nine):
\[
\begin{split}
 R(a,b,c;z)={}&3stu^2
  +u(5st^2-18s^2u-18tu)z\\
 &+(st-18u)(2t^2-9su)z^2\\
 &+(-18s^3u+3s^2t^2+108stu-16t^3-324u^2)z^3 .
\end{split}
\]
The padded, degree-three by degree-three
Sylvester determinant in \(X\) is exactly
\[
 \det\operatorname{Syl}_{3,3}(P_0,Q_0)=
 60466176\,F_a F_b F_c^4\,
 (z-1)^6(b-z)^6(b-1)^9 b^{17}c^{20}
 R(1,b,c;z)^2 .
\]
The standard replay checks the complete 7,698-term
integer identity with the FLINT resultant. Direct
mode computes the same padded \(6\)-row determinant
by division-free signed subset expansion in the
standard-library integer sparse ring, with explicitly
guarded exponent packing. It also verifies that every
scaled proper tap used to construct \(P_0\) solves
the three original weighted moments.

A common actual real \(X\) makes this determinant
zero even when the specialized \(P_0\) degree drops:
the nonzero column \((X^5,\ldots,1)^{\mathsf T}\)
is in the Sylvester matrix kernel.
The other factors are precisely the paid primitives,
the paid no-alias guards and nonzero distinct proper
labels (including the normalized difference of b from 1).
Therefore \(R(1,b,c;z)=0\), or \(R(a,b,c;z)=0\) with the
original values by homogeneity. No modular lift for
the unknown clock or cubic amplitude is used.
Furthermore
\[
 [X^3]Q_0=-216 F_a(c-1)^2c^3(b-z)^3
\]
is nonzero on the original no-alias chart, establishing
the finite bound on \(X\) even if \(P_0\) loses degree.
No assumption that their common root is simple is needed.

## 2. Complete real isolation for the symmetric clock locus

The six proper reflected clocks are exactly the six roots
of
\(1-27x+225x^2-825x^3+1485x^4-1287x^5+429x^6\).
Six disjoint rational intervals of width \(10^{-18}\),
each with exact opposite endpoint signs, certify all
six distinct roots in \((0,1)\). The same intervals
verify both directions of the doubled-clock guard
for each distinct pair. For each of the twenty possible
sets the leading coefficient of \(R\) is strictly negative
and its constant coefficient strictly positive. The cubic
discriminant is negative for nineteen sets and positive
for the last set (the three numerically largest proper
roots). Thus the real root counts are one and three,
respectively, with no multiple real roots or leading
degree loss. The exact replay checks every discriminant
sign with directed rational interval arithmetic: standard
uses a separately verified factorization and direct mode
uses the expanded discriminant expression in the four
coefficient intervals.

The raw output lists all \(22\) enclosing intervals,
each of the form \((r/10^6,(r+1)/10^6)\) and checked
by a sign change at those two exact rational values
for every triple in its interval box. All bracket
labels are distinct, and each is disjoint from the eight
fixed Lobatto labels. Two clock brackets above one are
retained, since no global forward or reverse clock-range
premise is available. This is independent of the order
in which the set of three proper clocks physically
occurs; that order still matters for \(P_0,Q_0\) and
all later tests.

## 3. A genuinely later check, not certified by the determinant

In this original raw-15 scope the actual fourth
weighted proper reverse row \(r\) follows the ghost.
Its only earlier reverse rows are the literal terminal,
the three measured propers, and the now-actual ghost.
That ghost has ordinary weight zero. With \(D_r\) its
actual normalized cubic, the four scalar tests on
\(Y,Y^2,Y^3,Y^4\) determine the normalized proper-to-row
taps on the four distinct nonzero labels \(a,b,c,r\)
as affine functions of \(D_r\). The original signed
\(N((Y-z)d^\sharp)\) still kills the ghost donor;
placing this same computed **quadratic** comparator
at \(r\) gives an additional polynomial of degree
at most two in \(D_r\). Its leading coefficient, any
zero \(D_r\), all real fibres, and the true remaining
sign/chronology tests must be treated separately.
The new determinant does not use this fourth-row
contact or assert that it fails. Advances that do
not kill the ghost donor cannot be substituted for
this one without its actual tap. No continuation of
the pure reverse prefix beyond this row is assumed.

## Replay

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Requires SymPy for clearing the exact rational expressions;
standard mode additionally uses python-flint. The direct mode
switches SymPy's ground arithmetic to Python and does not
import FLINT for its determinant. Both modes verify the
canonical two-cubic source and run its matching full replay.
No compiler is used.
