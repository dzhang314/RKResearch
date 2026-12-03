# The rank-one small seed band with the origin in contrast

This written packet closes the **origin in contrast** case of the
[small reflected band](../erk16-paid-reflected-rank-small-band-jacobi/README.md)
in every field with order sixteen paid. The hypotheses are the
full original width-24 frame (1) of that proof, at most fourteen
numerical seed sites, reflected fit rank one, and the literal
physical origin among the true nonzero contrast rows.
The other origin case has a
[separate all-paid proof](../erk16-paid-reflected-rank-one-seed-origin/README.md).
Neither proof is an unconditional width-24 exclusion.

## The paired reverse read at the actual last contrast

The small-band rank argument yields sixteen seed rows, four
blind rows, and three true contrast rows, together with the
actual terminal. The reflected polynomial \(Q\) is the monic
quintic for the five nonzero signed \(yb\) pools supported only
on the seed. The other three nonzero pooled labels are exactly
the contrast clocks, physically distinct and distinct as field
elements. Their union with those five labels is the fixed
degree-eight hull \(Z\) from the preceding two proofs:
\[
 Z(X)=(X-1)D(X),\qquad
 D(X)=\frac{(2X-1)
        (715X^6-2145X^5+2431X^4-1287X^3+319X^2-33X+1)}{1430}.
\]
The exact beta Gram determinant and discriminant transfer are
the same here and are checked in the replay. The literal origin
is one of the three contrasts and has reflected clock \(1\).
The physically latest contrast has another reflected clock \(a\)
and the remaining contrast has reflected clock \(b\). Thus
\(a,b\) are different roots of \(D\), and
\[
                       Q(X)=D(X)/((X-a)(X-b)).
\]

Write \(q(X)=Q(1-X)\). Choose an original \(w\in F_5\) with
that normalized fit and compensate with \(g\in\mathcal H\)
on the four blind rows as before. Here
\(\mathcal H=F_5\cap\mathcal H\). The actual column
\(\theta\coloneqq q(c)-w-g\) is of grade five with model \(q\);
it vanishes on the seed and blind rows and equals the scalar
\(q(c_i)\ne0\) at each true contrast row. Its only possible
additional support is the terminal. In particular the
physical signed contrast satisfies
\[
                              V_i=y_i b_i\theta_i
\]
at every original row: at the terminal both sides vanish;
at each contrast \(d_i=0\); and at every other row both
the contrast and \(\theta\) are zero.

Let \(i_a\) be the physically latest contrast row.
Take a scalar quadratic \(S(X)\) vanishing at the two other
contrast abscissae in the forward clock \(c\), and nonzero at
\(c_{i_a}\); their distinctness supplies the literal product.
For either choice \(R(Y)=1,Y\), strictness gives
\(N(R(y)V)=0\) at \(i_a\) and at the physical terminal,
where \(N=A^T\). The support of \(\theta S(c)\) is contained
in those two rows, so the true physical pairing is zero:
\[
 \sum_i \theta_i S(c_i)\,N(R(y)V)_i
       =\sum_i b_i y_i\theta_i R(y_i)\,
                       [A(\theta S(c))]_i=0.                 \tag{1}
\]
There is no claim that the whole reverse residual lies in a
smaller annihilator.

The actual advance on the right of (1) has model \(J(qS)\),
with its error in \(F_8\), where \(J\) is the anchored polynomial
primitive. The other factor \(y\theta R(y)\) has grade at most
seven and model \((1-X)q(X)R(1-X)\). Thus the original
order \(8+7+1=16\) instead reads (1) as
\[
       \int_0^1 (1-X)q(X)R(1-X)\,J(qS)(X)\,dX=0 .
\]
The symbol for integration here means a primitive evaluation
over the field, not an ordered-field integral. Put
\[
                 B(X)\coloneqq \int_X^1
                      (1-Y)q(Y)R(1-Y)\,dY .
\]
Formal integration by parts, using \(J(qS)(0)=B(1)=0\),
gives \(\int_0^1 q(X)S(X)B(X)\,dX=0\).
The differentiated product has degree at most fifteen, so its
formal primitive identity uses only the paid integers.
Since \(\deg(SB)\le10\), the genuine grade-five model of
\(\theta\) transports this integral back to
\[
                     \sum_i b_i\theta_i S(c_i)B(c_i)=0
\]
with order \(5+10+1=16\). The terminal term has \(B(c_t)=0\)
and the other two contrast rows have \(S(c_i)=0\).
At \(i_a\) all three factors \(b_i,\theta_i,S(c_i)\) are
nonzero. Therefore \(B(c_{i_a})=0\).
Literal reflection \(Y\mapsto1-Y\) gives the two actual
last stopped equations
\[
                         \int_0^a XQ(X)\,dX=0,\qquad
                         \int_0^a X^2Q(X)\,dX=0 .
\]
The second read is paid by the pairing and does not require
the unavailable degree-one direct reverse port.

## Exact joint norm

Fix \(a\), a root either of \(X-1/2\) or of the monic sextic
factor of \(D\). Form the actual monic synthetic quotient
\(F_a(X)=D(X)/(X-a)\) in that monic quotient algebra.
For a prospective other clock \(T\), define the two
polynomials
\[
 R_{a,k}(T)\coloneqq 840\int_0^a X^k
                 \frac{F_a(X)-F_a(T)}{X-T}\,dX,\qquad k=1,2 .
\]
There is no division by a clock difference: the divided
difference is a polynomial. The two stopped tests at the
same actual \(b\) imply
\(F_a(b)=R_{a,1}(b)=R_{a,2}(b)=0\).
All the denominator factors in \(Z\), the monic quotients,
and these paid primitive evaluations are paid primes. Hence
each of the two fixed-degree resultants of \(F_a\) and
\(R_{a,k}\) vanishes at such an \(a\), even if the degree of
a specialized second polynomial drops. Taking the exact
outer norm against the corresponding monic root factor
gives two rational constants with unit denominators in
every paid field.

The replay uses exact rational polynomial division to get
the original Sylvester resultants. The defining monic
quotient algebras over the paid integer localization are
free, so the exact identities specialize independently of
which rational Euclidean pivots were used. After paid
factors are stripped, the two numerator norms have
respectively **14 and 20** decimal digits in the half
class and **97 and 88** in the sextic class. The gcd is
exactly one in each class. Thus they cannot both vanish
in any paid field, including arbitrary extensions at
positive characteristic; there is no residue-field exception.

Run the exact python-flint replay and compare the expected output:

    python3 replay.py

This is a written original-row port and scalar exclusion, not
a native Lean result or a numerical width improvement.
