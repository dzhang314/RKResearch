# Exact scalar certificate at the four real mismatches

Use the genuine [four-mismatch ingress](README.md#3-the-divisible-fit-exactly-four-distinct-mismatches-are-the-only-harder-cell).
The scalar origin model is a multiple of
\(p_0=H\prod_{j=1}^4(X-x_j)\), in the weighted
Jacobi span \(\langle J_5,J_6\rangle\), with
\(H\) monic of degree one or two.
First and last mismatch clocks \(x,y\) are
distinct and nonzero, and \(G=(X-\eta)H\)
is nonzero at all four. The actual conditions
include \(\int_0^x XG=\int_0^x X^2G=0\) and
\(\int_y^1 G=0\). The additional paid
\(\int_y^1 XG=0\) is not needed for this
certificate. No numerical order is required.

The normalization is
\[
\begin{split}
 J_5&=462X^5-1260X^4+1260X^3-560X^2+105X-6,\\
 J_6&=1716X^6-5544X^5+6930X^4-4200X^3+1260X^2-168X+7 .
\end{split}
\]
They are exactly coprime, and \(J_5(1)=J_6(1)=1\).

## 1. Fixed factors and the endpoint branch

For \(H=X-u\), the parent has degree five and
is fixed \(J_5\). Eliminating \(\eta\) from
the two lower moments of \((X-\eta)H\) gives
the necessary determinant
\[
 \frac{x^6}{720}\bigl(10u^2-12ux+3x^2\bigr)=0.
\]
Here \(x,u\) are distinct roots of \(J_5\).
The five simple roots mod \(2267\) are
\(412,790,1234,1300,1419\), with leading coefficient
a unit. The product of the twenty ordered
tests of the parenthesized polynomial is
\(142\bmod2267\), excluding its vanishing
in characteristic zero.

If \(\deg H=2\) and \(y=1\), the parent is
fixed \(J_6-J_5\).
The remaining five roots, all different from 1,
are those of
\[
       (J_6-J_5)/(X-1)
        =1716X^5-4290X^4+3900X^3-1560X^2+260X-13 .
\]
The two roots of \(H\) and \(x\) are among these,
all different because \(H(x),H(1)\ne0\).
For \(H=(X-u)(X-v)\), write
\(L_j=\int_0^x X^j H\), \(j=1,2,3\).
The lower conditions imply \(L_1L_3-L_2^2=0\).
The remaining five roots split simply mod 43
as \(2,9,22,35,42\), with \(0,1\) distinct from them
and leading coefficient a unit. The product of
all thirty lower determinants mod 43 is 20.
The integral denominators (at most six) are units.
For both fixed tests the exhaustive product is a
symmetric polynomial of all roots over the
rationals with prime-unit denominators (including
the monic normalizing leading coefficient).
Thus these nonzero reductions exclude its
vanishing on any actual characteristic-zero
root selection. The upper moment at \(y=1\)
was not used.

## 2. Exact lower elimination, with all denominator guards

It remains \(\deg H=2\), \(y\ne1\), with
\(p_0\) of degree six.
Since actual \(x\ne0\) and \(p_0(x)=0\),
coprimeness forces \(J_5(x)\ne0\).
After the exact real substitution \(X=xZ\),
write \(a=\eta/x\) and \(H(xZ)/x^2=Z^2-u Z+v\).
The two lower conditions are
\[
     \int_0^1 Z^j(Z-a)(Z^2-uZ+v)\,dZ=0
                                      \quad (j=1,2);
\]
the orientation factors \(x^{j+4}\) are nonzero
even when \(x<0\). The determinant of their
matrix in \(u,v\) is \(\Delta(a)/720\) where
\(\Delta=10a^2-12a+3\). The first Cramer numerator
is \((12a^2-15a+4)/720\). If both vanished,
the combination
\(5(12a^2-15a+4)-6\Delta=2-3a\)
would force \(a=2/3\), where \(\Delta=-5/9\ne0\).
Thus the singular cell is impossible, and
\[
  u=\frac{12a^2-15a+4}{\Delta},\qquad
  v=\frac{15a^2-20a+6}{5\Delta}.
\]

Take the primitive constant-content integer
version of
\[
 T(x,Z)=
 \left.\frac{J_5(x)J_6(X)-J_6(x)J_5(X)}{X-x}
                  \right|_{X=xZ}.
\]
The actual division numerator has zero remainder
identically; its constant scalar normalization
does not affect roots. The quadratic \(Z^2-uZ+v\)
must divide \(T\), since \(p_0(x)=0\) and \(H(x)\ne0\).
Divide symbolically by that monic quadratic
using the exact formulas for \(u,v\).
The two remainder coefficients, with common
denominator \(25\Delta^4\) stripped, primitive
integer content removed and a single factor \(x\)
removed from the coefficient of \(Z\), give
\(E_0(x,a),E_1(x,a)\). In the replay their order
is the \(Z\)-coefficient first. Their bidegrees
in \(a,x\) are respectively \((8,9),(8,10)\).
All divisions used here are covered by
\(x\ne0,\Delta\ne0\).

The exact resultant in \(a\) has degree 152
and equals a nonzero rational scalar times
\[
                            x^{32}J_5(x)^8 A_{80}(x),
\]
where \(A_{80}\) is primitive of degree 80.
Thus any actual \(x\) here is a root of \(A_{80}\).

## 3. Irreducibility and an explicit lawful degree-one lift

The exact reductions of \(A_{80}\) have these
irreducible factor degrees, with preserved total
degree in each row. The replay verifies each
finite factorization and its irreducibility
by Frobenius tests.

| Prime | Irreducible factor degrees |
|---:|:---|
| 17 | \(1,1,1,1,1,1,1,73\) |
| 19 | \(2,2,2,5,6,63\) |
| 23 | \(7,7,9,11,21,25\) |
| 31 | \(1,24,55\) |

Any proper primitive rational factor would give
the same degree of a factor of each reduction
(the leading coefficients cannot drop when the
product's leading degree is preserved). Its
degree therefore belongs to all four subset-sum
sets in the table; their intersection is
\(\{0,80\}\). This proves irreducibility over
the rationals. Thus \(K=\mathbb Q[x]/(A_{80})\)
is a field, and every actual candidate \(x\)
embeds this field. The exact lower resultant
gives \(\operatorname{Res}_a(E_0,E_1)=0\) in \(K\).

Use the actual place \((p,x)=(29,22)\).
The degree of \(A_{80}\) is preserved mod 29
(leading coefficient 8), and 22 is a simple
root with derivative 20. Localize the ring
generated by \(x\) over \(\mathbb Z_{(29)}\)
at this evaluation; the resulting local ring
\(\mathcal O\subset K\) has reduction
\(x\mapsto22\). It is well-defined because the
leading coefficient of the primitive defining
polynomial is a unit, so division by it
respects \(\mathbb Z_{(29)}\).
Both \(E_0,E_1\) still have degree eight in \(a\)
at this place (leading coefficients 2 and 11).
Their reduced gcd is exactly \(a\).

For explicit control of the original \(a=\eta/x\)
there is **no need to assume it is integral at
this place**. Form the 16-column Sylvester coefficient
map with the columns
\(a^jE_0,a^jE_1\), \(0\le j\le7\)
(first all columns from \(E_0\)).
Over a field its rank is \(16-\deg\gcd(E_0,E_1)\).
At the finite place it has rank 15, and the
minor on coefficient rows \(a^1,\ldots,a^{15}\)
after omitting the first column is a unit:
its residue mod 29 is 20.
Thus its rank over \(K\) is 15 (the resultant
is zero), and the gcd has degree one.
Solve with those **same** fifteen columns over
\(\mathcal O\) to get coefficient 1 for \(a^1\)
and 0 for \(a^2,\ldots,a^{15}\).
The remaining constant is an element of
\(\mathcal O\). This constructs a **monic linear
polynomial \(a+c\)** in the ideal generated by
\(E_0,E_1\), with \(c\in\mathcal O\). Its finite
reduction is exactly \(a\), since it belongs to
the reduced ideal and is monic linear.
Every actual common root is this unique
\(-c\in\mathcal O\); in particular it cannot have
a pole in the original \(\eta/x\) parameter.
Its residue is \(a_0=0\) and
\(\Delta(a_0)=3\ne0\); \(a\) need not be zero
in characteristic zero. This unit minor argument
does not infer integrality by informally shrinking
a subresultant degree after specialization.

## 4. The upper primitive at the regular place

Over \(K\) with that unique \(a\), take \(Q(Z)\)
to be the cubic quotient of \(T\) by \(Z^2-uZ+v\).
The omitted last mismatch \(y\) would give
a root \(Z=y/x\) of \(Q\), since it differs
from \(x\) and is not a root of \(H\).
The true upper primitive at \(y\) gives a root
at the same \(Z\) of
\[
       V(Z)=
       \frac{\int_Z^{1/x}(t-a)(t^2-ut+v)\,dt}{Z-1/x}.
\]
This is a polynomial of degree three; only
\(y\ne1\), already retained, licenses passing
from the genuine upper zero to this quotient.
Rescaling introduces only the nonzero factor
\(x^4\). Both cubics have coefficients in
\(\mathcal O\) because \(x,\Delta(a)\), and the
primitive denominators \(1,\ldots,4\) are
units there. The quadratic is monic, and the
leading coefficients of both cubics survive
reduction. Their descending coefficient lists
mod 29 are
\[
       Q=[11,6,24,2],\qquad V=[7,22,24,9].
\]
Their modular resultant is 19, a unit. Thus
the actual degree-three Sylvester determinant
is nonzero over \(K\), so they cannot have a
common root in any field extension, including
the real candidate \(y/x\).
No assumption on the numerical order or
range of \(x,y,\eta\) is used.
