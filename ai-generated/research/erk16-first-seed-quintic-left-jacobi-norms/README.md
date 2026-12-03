# Two left stops exclude the weight-X quintic three-mark chart

Let \(K\) be any characteristic-zero field. Let \(q\ne0\)
have degree at most five, and let \(u,a,z\) be pairwise
distinct with \(u\ne0\). Put \(Z_3(X)=(X-u)(X-a)(X-z)\).
The following system has no solution:
\[
              \int_0^1 X q(X) Z_3(X)X^j\,dX=0
                                  \quad(0\le j\le6),\qquad
              \int_0^u Xq(X)\,dX=\int_0^u X^2q(X)\,dX=0.      \tag{1}
\]
Integrals are coefficientwise polynomial primitives.
No assumption about the numerical order or location
of the three labels is used. This is an exact scalar
obstruction, not a direct claim in characteristic \(103\)
for the full quintic case.

## 1. The weight-\(X\) pencil and its two-root quotient

Write \(A,B\) for the monic degree-seven and degree-eight
Jacobi polynomials for weight \(X\) on \([0,1]\). They are
obtained by normalizing
\[
        X^{-1}\left(\frac{d}{dX}\right)^n
                                 \bigl(X^{n+1}(1-X)^n\bigr)
                                        \qquad(n=7,8).
\]
The division is exact and integration by parts gives
the defining orthogonality. The replay verifies the full
rational moments, squarefreeness of \(A\), and coprimality
of \(A,B\) at the good prime \(1009\).
The weight-\(X\) Gram through degree six is nonsingular
by the Cauchy formula. Thus orthogonality in (1) puts
\(qZ_3\) in the span of \(A,B\).

If \(\deg q\le4\), then \(qZ_3\) is proportional to \(A\).
In the degree-four splitting extension at \(1009\) the
exact replay checks all \(105\) choices of a root \(u\)
and an unordered pair of other distinct roots \(a,z\):
the first primitive of \(A/Z_3\) at \(u\) is nonzero.
To transfer this, adjoin the three successive distinct
roots via monic division over \(\mathbb Z_{(1009)}\).
The algebra is finite free, and after reduction and
base change to the splitting field it is the product
over the ordered distinct triples.
The primitive is a unit there and hence in the local
finite free algebra by its multiplication determinant.
It is nonzero at every characteristic-zero triple.

Now \(\deg q=5\). Since \(qZ_3\) has degree eight and
vanishes at \(u\), coprimality gives \(A(u)\ne0\), and
\(qZ_3\) is proportional to
\[
        F_u(X)=A(u)B(X)-B(u)A(X),\qquad
        W_u(X)=F_u(X)/(X-u).
\]
The second expression is polynomial, of degree seven
in \(X\), with leading coefficient \(A(u)\).
For a pair of roots \(r,s\) of \(W_u\), let
\(Q_{r,s}\) be the quotient of \(W_u\) by
\((X-r)(X-s)\), choosing two occurrences from its roots
with multiplicity. If \(Q_{r,s}=\sum_{j=0}^5 q_j X^j\), define
\[
                 \Lambda_k(u;r,s)
                    =\sum_{j=0}^5\frac{q_j u^j}{j+k+1}
                                      \qquad (k=1,2).
\]
It is the \(k\)-th left primitive divided by \(u^{k+1}\).
For the actual pair \(a,z\), (1) forces both normalized
values to vanish.

## 2. The pair norms have degree 210 after exact deflation

Let \(N_k(u)\) be the product of \(\Lambda_k(u;r,s)\)
over the 21 unordered pairs of the seven roots, with
multiplicities. To calculate it without ordering roots,
take the companion \(C\) of \(W_u/A(u)\).
On the second exterior power let \(S\) be induced by
\(C\otimes I+I\otimes C\) and \(P=\bigwedge^2 C\).
Their simultaneous triangular diagonals are \(r+s\)
and \(rs\): triangularize \(C\) over an algebraic closure
and use the induced basis. This statement holds also
at a repeated root. If \(w_j=[X^j]W_u\), the matrices of
the quotient coefficients obey downward monic division
\[
        Q_{j-2}=w_j I+S Q_{j-1}-P Q_j \quad (j=7,\ldots,2),
                           \qquad Q_6=Q_7=0.
\]
The determinant of
\(\sum_{j=0}^5 Q_j u^j/(j+k+1)\) is exactly \(N_k(u)\).
In particular an actual pair of distinct roots with
\(\Lambda_k=0\) makes this determinant zero.

This construction gives a rational function of \(u\)
with possible finite poles only at zeros of \(A\).
At a root \(u_0\) of \(A\), its zero is simple and
\(B(u_0)\ne0\). The coefficient of \(X^6\) in the
specialized \(W_{u_0}\) is \(-B(u_0)\), a unit at
this local place. The reciprocal polynomial therefore
has one simple root reducing to zero; its constant term
has order one. Exactly one \(W_u\)-root escapes with
valuation \(-1\), and the other six are integral.
Quotienting by two finite roots is monic division with
integral coefficients. For an escaping root \(r\) and
one finite root \(s\), first divide out \(X-s\); the
result still has integral coefficients. Then division
by \(X-r\) makes every quotient coefficient of order
at least one, by the formal expansion
\[
                    (X-r)^{-1}=-r^{-1}\sum_{j\ge0}(X/r)^j .
\]
Thus all 21 factors of the norm are integral at the
place, and the six pairs meeting the escaping root
each contribute at least one zero. This proves \(N_k\)
is polynomial and divisible by \(A^6\), with **no**
other assumed factor.

At infinity \(W_u/A(u)\) tends coefficientwise to \(A(X)\):
expand \(1/(X-u)\) formally, with
\(A(u)\sim u^7,\ B(u)\sim u^8\).
Its monic roots stay bounded there. All pair-quotient
coefficients are \(O(u^7)\), and their leading
coefficient in \(X\) is \(A(u)\).
Hence \(\Lambda_k\) has highest \(u\)-term
\(u^{12}/(k+6)\), independently of the pair.
So \(N_k\) has degree 252 and highest coefficient
\((k+6)^{-21}\). Its exact deflation \(P_k=N_k/A^6\)
has degree 210 with the same leading coefficient.

This deflation is integral at the good prime \(1009\).
The determinant construction is over
\(\mathbb Z_{(1009)}[u,A(u)^{-1}]\); the rational
coefficients of the Jacobi polynomials and the primitive
denominators are units where divided by. Since
\(P_k\in\mathbb Q[u]\) and \(A\) is monic,
monic long division puts \(P_k\) in
\(\mathbb Z_{(1009)}[u]\).
The same checks apply at \(1033\).

## 3. Exact modular interpolation excludes both norms

The replay evaluates the deflated determinants at 211
distinct good points modulo \(1009\), never dividing by
\(A(u)=0\). It interpolates the two polynomials of the
proved degree 210, checks their predicted nonzero
leading coefficients, and independently checks eight
further values. Their modular gcd is one. The same
calculation at \(1033\) is an additional check.
Since both leading coefficients are units, the integer-
localized resultant is nonzero modulo \(1009\),
hence nonzero over \(\mathbb Q\). Consequently \(P_1,P_2\)
have no common root over any characteristic-zero field.
An actual pair \(a,z\) in (1) would make both vanish at
\(u\), where \(A(u)\ne0\), a contradiction.

    python3 replay.py
