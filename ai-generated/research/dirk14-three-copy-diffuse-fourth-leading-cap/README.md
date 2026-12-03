# No fourth eliminant degree drop after a regular third contact

Retain the real all-distinct eight-old, twelve-new restored
three-copy fold of the
[actual generic calculation](../dirk14-three-copy-diffuse-generic-regular-sixth-cap/README.md).
The five candidate reverse labels are \(0,1,r,u,v\) off the
old copies. The first four scalar weights are live.
Assume the genuine third leading coefficient \(a_2\ne0\).
Then the **leading coefficient \(a_4\) of the divided fourth
eliminant cannot vanish** in an order-fourteen tableau.
The fourth weight may be live or erased. Neither its scalar
pivot nor its height at a pole is assumed. This removes
one regular guard in the preceding chart; it does not by
itself classify a fourth double pole or give an unrestricted
stage bound.

## The exact coefficients of the divided elimination

Use the same original raw laws and notation as the generic
proof. In particular \(t=g_r\ne0\), \(k=g_u\ne0\) are the
two actual normalized heights. The genuine monic third
height quadratic is used as a quotient relation for \(k\).
This is legitimate under the original \(a_2\ne0\), with
specialization by polynomial remainder. The earlier proper
live guards mean \(r,u,r-1,u-1,r-u\ne0\).

The divided fourth elimination is
\(a_4 z^2+b_4 z+c_4=0\), with zero discriminant by the
previous exact calculation. Its necessity extends to an
erased \(v\): the raw combined mark and blind scalar then
give \(S_0(v)=\mathcal S(F_4)(v)=0\) because \(G_v\ne0\).
The original undivided elimination contains both of those
factors and gives the same zero. If \(a_4=0\) then the
discriminant makes \(b_4=0\), and a separated actual
candidate would require \(c_4=0\).

Define the two cleared elements \(A=k^2a_4,\ C=k^2c_4\)
of the quadratic quotient. Their two coefficients in
\(1,k\) have denominators made solely from
\(r,t,u,r-1,u-1,r-u\) and
\(D_{10}=12t(r-1)\mathcal S(F_3)(u)\), as checked exact.
No norm of the *other* third root is inverted. Thus
\(A=C=0\) on an actual root implies both of their
quadratic norms, and the cross-multiplication
\(A_0 C_1-A_1 C_0\), vanish there. This last implication
is simply the determinant of two affine equations
on that same actual \(k\).

Put \(L_j=r^j-6t\) for \(j=1,2,3\), and
\(P_{13}=r^3+r^2u-6t(u+1)\).
The exact two cleared norm numerators and the cross
numerator, up to nonzero rational constants, are
\[
 \begin{array}{c|l}
 \operatorname{Nm}(A) & L_1 L_2^2 L_3^3 P_1^2 u^8\\
 \operatorname{Nm}(C) & L_1 L_2^4 L_3^5 P_{13}^2 u^{10}\\
 A_0C_1-A_1C_0 & L_1 L_2^2 L_3^3
          (r^3-r^2u+6t(u-1))\,P_8 u^7 .
 \end{array}
\]
Here \(P_1,P_8\) are the exact degree-seven and
degree-eight factors, respectively, identified by
the executable in the original formulas. Their
polynomial reductions are given below; their full
expansions are not needed as separate assumptions.

## Nonmatched branch

If none of \(L_1,L_2,L_3\) vanishes, the first two
tests force \(P_1=P_{13}=0\). The extra cross factor
then equals \(2(r^3-6t)\ne0\), so \(P_8=0\) too.
Since \(L_2\ne0\), we may substitute
\(u=(6t-r^3)/(r^2-6t)\). After removing the already
live \(L_3\), the two residual polynomials in \(t\)
have degrees four and two. The latter is, up to
nonzero scale,
\[
                    r^4-2r^3t-8r^2t-2rt+36t^2 .
\]
The exact resultant of the two is a nonzero rational
constant times \(r^{12}(r-1)^8\). Neither root is
physical here. The resultant is used as a
divisibility condition, so no case involving an
infinite root or leading term convention is assumed.
Thus \(A=C=0\) is impossible in this branch.

## Matched branches and the true departing solution

If \(L_m=0\), the first two proper heights equal
\(Y^m/6\). At a first departure on the third
proper row the actual self must be \(u/(m+1)\):
the true lowest marked ratio gives
\(A(G-wY^m/6)=Y(G-wY^m/6)/(m+1)\).
If that third row remains matched instead, the
actual next marked ratio gives
\(A(Y(G-wY^m/6))=Y^2(G-wY^m/6)/(m+2)\).
There can be no later first departure at a proper
distinct clock because the two actual selves disagree.
Without a departure \(G\in wP_6\), violating the
preanchor rank. Thus use the genuinely departing
third with its just-derived self; since \(a_2\ne0\)
its literal \(F_3\) scalar solve fixes \(g_u\).

On these exact departing branches the constant
term of the divided eliminant has numerator,
up to a nonzero rational constant,
\[
    (r+3u+1)u^2(r+1)^5,\qquad r^3u^3,\qquad
    (r+1)r^2u^3
\]
for \(m=1,2,3\) respectively. The calculation
uses neither \(a_4\) nor any fourth scalar pole
as a divisor. The first displayed linear factor
\(r+3u+1\) in the \(m=1\) case is live because its
zero is precisely the nondeparture \(g_u=u/6\).
At \(r=-1\), the \(m=1\) departure has
\(g_u=u^3/6\), so actually stays matched to
\(Y^3/6\) from the first proper row; the \(m=3\)
departure likewise stays matched to \(Y/6\).
Both were just excluded by the no-departure
argument for the second monomial. Thus every
admissible departing branch has a live constant
term.

This excludes the fourth degree drop, including
an erased fourth. All identities use the original
calibrations before the fourth receiver, and
real specialization introduces only the earlier
physical denominators. The
[distinct third-pole theorem](../dirk14-three-copy-diffuse-third-pole-cap/README.md)
handles the independent case \(a_2=0\).
Under \(a_2\ne0\) the genuine remaining fourth
poles still require their own original tests.

## Exact replay

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
