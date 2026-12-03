# The weight-X quintic two-left-stop obstruction also holds at 103

Let \(K\) be any field of characteristic \(103\).
Let \(q\ne0\) have degree at most five, let \(u,a,z\)
be distinct with \(u\ne0\), and put
\(Z_3=(X-u)(X-a)(X-z)\). Then
\[
 \int_0^1 XqZ_3X^j\,dX=0\quad(0\le j\le6),\qquad
 \int_0^u Xq\,dX=\int_0^u X^2q\,dX=0
\]
is impossible. Integrals are formal polynomial primitives.
This is a **direct** characteristic-\(103\) scalar theorem;
it does not specialize a characteristic-zero real tableau.

## 1. Pencil and coefficient-degree drop

Use the monic Jacobi polynomials \(A=J_7,\ B=J_8\)
for weight \(X\) on \([0,1]\), as in the
[characteristic-zero two-left proof](../erk16-first-seed-quintic-left-jacobi-norms/README.md).
Their Rodrigues normalizations and all displayed
moments use paid denominators. The weight-\(X\)
Cauchy Gram through degree six is nonsingular, so
\(qZ_3\) lies in the span of \(A,B\). The replay
checks that \(A\) is simple and coprime to \(B\)
at \(103\). It splits over the degree-twelve
field (factor degrees three and four); all seven
roots are nonzero.

If \(\deg q\le4\), then \(qZ_3\) is proportional
to \(A\). The replay checks that the first true
left primitive of \(A/Z_3\) at \(u\) is nonzero
at every one of the 105 marked triples
(\(u\) distinguished, the other two unordered).
The check is over the splitting field, so
applies over every extension of the prime field.

## 2. Direct finite-characteristic degree and multiplicity guards

If \(\deg q=5\), coprimality and the actual root
\(u\) give \(A(u)\ne0\); thus \(qZ_3\) is
proportional to \(A(u)B(X)-B(u)A(X)\).
Let
\[
                  W_u(X)=\frac{A(u)B(X)-B(u)A(X)}{X-u}.
\]
It is polynomial of degree seven in \(X\),
with leading coefficient \(A(u)\). An actual
pair of remaining roots \(a,z\) gives a
monically divided degree-five quotient.
For any two root occurrences \(r,s\) of
\(W_u\), denote this quotient by \(Q_{r,s}\)
and put
\[
 H_k(u;r,s)
    =\sum_{j=0}^{5}[X^j]Q_{r,s}(X)\frac{u^j}{j+k+1},
                      \qquad k=1,2 .
\]
The true primitives are these values times
the nonzero powers \(u^{k+1}\). Define \(N_k\)
as the product of \(H_k\) over all 21 unordered
pairs of occurrences, with multiplicities.
The companion and second exterior-power
construction is exactly that in the pinned
characteristic-zero proof: its two commuting
operators have simultaneous triangular
diagonals \(r+s\) and \(rs\), and ordinary
downward division by \(X^2-(r+s)X+rs\)
produces the entries in the norms. This
does not require \(W_u\) to be simple at
any actual value of \(u\). An actual
distinct pair with both stopped primitives
zero forces both norms to vanish.

The degree bounds also hold directly over
the characteristic-\(103\) function field.
The only possible finite poles of these
companion expressions are at zeros of \(A\).
At such a zero, simple by the exact check,
the specialized \(X^6\) coefficient of
\(W_u\) is \(-B(u)\ne0\). In the reciprocal
polynomial there is thus one simple root
reducing to zero, of valuation one; exactly
one \(W_u\)-root escapes with valuation
minus one, and the other six are integral.
For a division by two finite roots every
quotient coefficient is integral. For a
division by the escaping root and one finite
root, first divide by the finite root; then
the expansion of \((X-r)^{-1}\) shows that
each quotient coefficient has valuation
at least one. The six pairs meeting the
escaping root contribute at least six
orders of vanishing. This proves that
\(P_k=N_k/A^6\) is a polynomial over the
prime field, no additional deflation assumed.

At infinity the monic \(W_u/A(u)\) tends
coefficientwise to \(A(X)\) by division by
\(X-u\); its roots are bounded there.
Every quotient coefficient is \(O(u^7)\)
and the degree-five coefficient is exactly
\(A(u)\). Thus \(N_k\) has degree \(252\)
with leading coefficient \((k+6)^{-21}\);
\(P_k\) has degree exactly \(210\) with
that leading coefficient. The units used
in these valuations and leading terms
are nonzero at \(103\), not inferred from
arithmetic at a different prime.

## 3. Exact interpolation and gcd

The replay represents the quadratic field
\(\mathbb F_{103}[z]/(z^2+1)\) by pairs of
prime-field components, and computes the
21-by-21 compound matrices in those two
components. There are 211 interpolation
points and eight further independent
checks, all with \(A(u)\ne0\).
The quotient norms recover exactly
polynomials over the prime field:
the imaginary coefficient polynomials
are zero, the degrees are both 210,
and the leading coefficients are
\(79,30\), the expected
\(7^{-21},8^{-21}\).
Their prime-field gcd is one. At a putative
actual \(u\), which has \(A(u)\ne0\),
both \(P_k(u)\) would therefore vanish,
a contradiction in any field extension.

Run with Python and python-flint:

    python3 replay.py
