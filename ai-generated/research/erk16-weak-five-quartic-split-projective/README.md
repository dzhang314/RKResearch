# The complete weak-five scalar port over characteristic zero

Let \(K\) be any field of characteristic zero, or any field of
characteristic \(103\). Suppose \(Q\ne0\), \(\deg Q\le4\), with
four distinct numerical marks \(u,a,h,z\), all different from
0 and 1, and put
\[
 Z=(X-u)(X-a)(X-h)(X-z).
\]
Assume the weak-five packet's six global equations
\[
       I_{0,1}\bigl(X(1-X)QZ X^j\bigr)=0\quad(0\le j\le5)
\]
and its two actual first-stop equations at each end:
\[
 I_{0,u}(XQ)=I_{0,u}(X^2Q)=0,\qquad
 I_{z,1}((1-X)Q)=I_{z,1}((1-X)^2Q)=0 .
\]
Here \(I\) evaluates the paid formal primitive difference.
These equations are inconsistent. In particular the quartic
weak-five scalar case needs no ordered root selection, and
the two extra interior stopped moments are not needed.
This conclusion is about the specified scalar packet, not
the transfer of actual width-24 ERK dispatch to these fields.

## 1. The integer filter without a real-root selection

Set \(v=1-z\), so \(u,v\ne0,1\). Write
\(Q=\sum_{i=0}^4 q_iX^i\) and put \(Z_2=(X-a)(X-h)\).
Changing variables \(X=uY\) and \(X=1-vY\) in the local
equations gives \(Mq=0\), where the 4 by 5 matrix has rows
\[
 M_{j,i}=\frac{u^i}{i+j+2},\qquad
 M_{2+j,i}=\sum_{k=0}^{i}\binom{i}{k}
                         \frac{(-v)^k}{k+j+2}\quad(j=0,1).
\]
For \(\beta_j=1/[(j+2)(j+3)]\), form
\[
 D_j(q)=\sum_i q_i\bigl(
 \beta_{i+j+2}-(u+z)\beta_{i+j+1}+uz\beta_{i+j}\bigr).
\]
The global equations say that the 6 by 3 Hankel matrix
\(H(q)=(D_{j+k}(q))_{0\le j<6,\,0\le k<3}\) kills
the nonzero coefficient vector of \(Z_2\). In particular
all its three-row minors vanish.

The signed cofactor row \(C_i=(-1)^i\det(M\setminus i)/(uv)\)
is defined polynomially (the differentiation-free exact
division is checked by the replay). When \(M\) has rank four,
\(q\) is proportional to \(C\). When it has lower rank, \(C=0\),
so the minors of \(H(C)\) still vanish. Thus no rank-drop fibre
is lost by the cofactor filter. Clear denominators and divide
each of these twenty minors by its integer content separately.
For each \(j=2,3,5\) take the combination with integer weights
\((i+1)^j\), where \(i=0,\ldots,19\) is the lexicographic
row-triple index. Call the three resulting polynomials
\(F_2,F_3,F_5\). Their degrees in each variable are at most 21.
All clearing and content scales are verified to be units at
103 as well as in characteristic zero.

The two fixed-degree-21 Sylvester resultants in \(v\) of
\((F_2,F_3)\) and \((F_2,F_5)\) must both vanish at \(u\);
a common finite root makes the nominal Sylvester matrix singular
even at leading-coefficient degree loss. The independent exact
integer reconstruction in the replay gives both degrees 630 and
both factorization forms \(B\cdot R_i\), where
\[
 \begin{split}
 T(X)&=432X^6-1440X^5-160X^4+4840X^3-6300X^2+3250X-625,\\
 B(X)&=(X-1)^{36}(8X-5)^9 T(X)^9 .
 \end{split}
\]
Both quotient polynomials have integer coefficients and degree
531. They are coprime modulo 2003 and 2011, with degree
preserved there, hence coprime over the rationals. They are
also coprime modulo 103. Consequently in each coefficient
domain under consideration \(B(u)=0\). Reflection
\(X\mapsto1-X\) interchanges the two local pairs and leaves the
global weight unchanged, so \(B(v)=0\) as well. This derivation
uses no sign: \(u,v\) each belong to the full set consisting of
\(5/8\) and the roots of \(T\), excluding only the disallowed
value 1. The integer filter is adapted from the pinned earlier
exact elimination, checking instead all its possible fibres.

## 2. All projective fibres at one completely split place

Over \(\mathbb F_{103}\), \(T\) has the six distinct simple
roots \(19,32,36,59,64,68\). Moreover \(5/8=65\) there.
All seven values are different from 0 and 1. The probe uses
the original two matrix requirements \(Mq=0,\ H(q)Z_2=0\),
not the cofactors. At each of the 49 ordered pairs of these
seven values, row reduction finds the \(q\)-kernel dimension
one or two. In the 42 one-dimensional cases every nonzero
kernel vector gives \(H(q)\) of rank three. In the seven
two-dimensional cases, write \(q\) as \(q_0+\lambda q_1\)
on the finite affine chart; the gcd of its 20 cubic minors
is 1. The projective point \(q=q_1\) separately gives rank
three. The replay checks all these facts over the prime field.
They rule out a projective solution even over its algebraic
closure: ranks are unchanged on extension, and a constant
polynomial gcd excludes every algebraic value of \(\lambda\).

In characteristic 103, this directly excludes all allowed
\(u,v\), even if the original field is a larger extension.

In characteristic zero, the filter makes \(u,v\) algebraic.
If \(q,Z_2\) existed in a characteristic-zero extension, the
polynomial equations on a projective chart with one coordinate
of each vector nonzero would have a solution over an algebraic
closure of \(\mathbb Q(u,v)\), by the weak Nullstellensatz.
Choose a number field containing these finitely many coordinates
and a place above 103. The parameters are integral there since
the leading coefficient \(432\) and denominator 8 are units.
Their residues therefore belong to the seven split values.
Independently scale each of the two projective vectors by a
power of the local uniformizer so it is integral with nonzero
reduction. All denominators in the matrix equations divide
powers of \(16!\), and the equations are homogeneous in the
two vectors. Thus their reductions would give a projective
solution at one of the excluded 49 pairs, contradiction.
This checks every algebraic conjugate pair, not just a root
selected by an order. The normalized projective vectors need
not retain their original leading coefficients.

The two scripts provide exact integer filtering and exhaustive
projective fibre receipts. No Lean theorem is claimed here.
The chart hypotheses must still be earned for the original
unordered tableau, and no exclusion in other positive
characteristics is asserted by this packet.
