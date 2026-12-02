# An actual even-order polynomial terminal marker must have the Lobatto shape

## Hypotheses and two different conclusions

Let \(q\ge2\). Work over any characteristic-zero field \(K\)
with a strict ordinary order-\(2q\) explicit RK tableau.
Use original physical coordinates and true pure grade \(F_r\),
where grade is rooted size minus one. Assume a nonzero-weight
original stage \(t\) has \(c_t=1\). Suppose an actual polynomial
marker satisfies
\[
 P(c)=e_t+u,\qquad \deg P\le q,\quad
 u\in F_r,\quad r\le q,\quad u_t=0 .
\]
The field needs no order, measure, actual real nodes, or
positivity. The condition \(u_t=0\) follows either from
physical rawness of \(u\), or from the actual grade-\(q\)
axis \(e_t\in E_q\) when \(r\le q-1\), by the genuinely
paid product \(b^T(u\odot e_t)=0\).

The necessary scalar polynomial and endpoint weight are
\[
 P(X)=\frac{X L'_q(X)}{q(q+1)},\qquad
 b_t=\frac1{q(q+1)},\qquad
 L_q(X)=\frac1{q!}\frac{d^q}{dX^q}
                  [X^q(X-1)^q].
\]
Here \(L_q\) is shifted Legendre, and all coefficients are
interpreted from the rational subfield of \(K\).
This part requires no assumption that \(u\) is physically raw.

Only **if** \(u\in\ker\operatorname{diag}(b)\) does the
marker then force the actual signed clock support: \(P\) has
exactly \(q\) distinct roots in \(K\), all of them are
nonunit original living labels with nonzero pooled mass,
and the original physical \(t\) is the sole living unit
stage. There are exactly \(q+1\) original living numerical
labels. This says nothing about extra raw labels or the
number of individual living stages at any nonunit clock.

## 1. The measured marker pays a rational orthogonality condition

Let the formal polynomial functional \(\ell\) satisfy
\(\ell(X^j)=1/(j+1)\). Rooted scalar order gives
\(b^TQ(c)=\ell(Q)\) through degree \(2q-1\).
For \(0\le j\le q-1\), \(C^ju\) is pure of
grade at most \(r+j\le2q-1\), so the actual marker gives
\[
 \ell(X^jP)=b^TC^j(e_t+u)=b_t.
\]
At the strict original origin \(o\), \(c_o=0\), all
true pure reads vanish, and \(t\ne o\) because \(c_t=1\).
Thus \(P(0)=0\). At \(t\), the marker and \(u_t=0\)
give \(P(1)=1\). Put \(P=XQ\), with \(\deg Q\le q-1\).
Subtract consecutive displayed moments to obtain
\[
 \ell\bigl(X(1-X)Q\,R\bigr)=0
              \qquad (\deg R\le q-2).
\]

The Gram matrix for \(1,X,\ldots,X^{q-2}\) in this last
pairing has entries \(1/(i+j+2)-1/(i+j+3)\).
It is rational and nonsingular: over the reals it is
positive definite by the integral of \(x(1-x)R(x)^2\)
for a nonzero polynomial. Its determinant is therefore
a nonzero rational, and remains nonzero over every
characteristic-zero field. This argument uses positivity
only to prove a rational constant is nonzero, not to
impose any order on \(K\). It shows that the admissible
\(Q\) form a one-dimensional space, since subtracting
multiples to kill their top coefficient leaves a vector
in the invertible Gram pairing.

## 2. Identify and normalize the polynomial

The identity \(\ell(f')=f(1)-f(0)\) holds algebraically.
In the Rodrigues expression the un-differentiated
product has zeros of multiplicity \(q\) at both ends.
Repeated integration by parts, expressed in \(\ell\), makes
\(L_q\) orthogonal to all polynomials of degree below
\(q\). For \(\deg R\le q-2\),
\[
 \ell\bigl(X(1-X)R L_q'\bigr)
     =-\ell\bigl((X(1-X)R)'L_q\bigr)=0.
\]
The derivative on the right has degree at most \(q-1\);
the boundary term on the left is zero.
Expanding \(X^q(X-1)^q\) at \(X=1\) gives
\(L_q(1)=1\) and \(L_q'(1)=q(q+1)\).
Therefore \(L_q'/[q(q+1)]\) is exactly the admissible
\(Q\) with \(Q(1)=1\). The endpoint mass follows:
\[
 b_t=\ell(P)
     =\frac{[XL_q]_0^1-\ell(L_q)}{q(q+1)}
     =\frac1{q(q+1)} .
\]
In particular for \(q=6\), \(P=XD\) with
\(D=132X^5-330X^4+300X^3-120X^2+20X-1\).

## 3. Physical rawness pays the full signed grid

If \(u\) is physically raw, each nonterminal living site
satisfies \(P(c_i)=0\). Since \(P(1)=1\), there is no
other living unit site. The
[native reflected score floor](../erk-native-physical-reflected-scores/README.md)
gives at least \(q\) distinct nonzero reflected labels with
nonzero signed pooled weight. Reflection is a bijection
to nonunit original labels and preserves the corresponding
pools. These \(q\) scored labels already exhaust the roots
of the degree-\(q\) \(P\). Together with the original
unit terminal this yields the exact \(q+1\) score grid.
If \(u\) contains a nonzero living head read, however,
only the scalar shape and endpoint weight above follow:
no root support is claimed in that case.

The included Python replay checks the explicit rational expressions,
nonsingular Gram pivots, Jacobi-weight orthogonalities, and all
\(q\) endpoint moment identities for \(2\le q\le10\).
The proof is uniform; this finite exact replay is not a
substitute for the uniform algebra. No unrestricted
ERK stage bound follows.
