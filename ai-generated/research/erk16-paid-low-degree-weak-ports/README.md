# Paid-field obstructions for the low-degree ERK16 weak scalar ports

Over any field in which \(16!\ne0\), the following two systems
have no solution. The two names refer to the scalar equations in
the existing ordered ERK16 width-24 analysis, not to a transfer of
the actual ordered-field head dispatch.

* **Weak four, degree at most three.** Let \(Q\ne0\) have degree at
  most three, and \(Z\) be a monic quartic with a nonzero root \(a\).
  Require \(\int_0^1 X QZ X^j=0\) for \(0\le j\le6\) and
  \(\int_0^a XQ=\int_0^a X^2Q=0\).
* **Weak five, degree at most two.** Let \(Q\ne0\) have degree at
  most two, and \(Z\) be a monic quartic with a nonzero root \(a\).
  Require \(\int_0^1 X(1-X)QZ X^j=0\) for \(0\le j\le5\)
  and the same two local equations.

The original scalar packets imply these equations in the
corresponding degree. Integrals throughout mean evaluation of
formal primitives, including at the specified nonzero element of
the coefficient field. No sign, real-root placement, or requirement
that \(Q(a)\ne0\) is used.

## 1. Fixed global polynomials and the exact free coefficients

For weak four, the Gram with weight \(X\) on degrees at most six
is invertible: its entries are the anchored Cauchy matrix with
denominators \(i+j+2\le14\). Hence \(\deg Q\le2\) is impossible,
and \(F=QZ\) in degree seven is a nonzero multiple of
\[
 J=6435 X^7-24024 X^6+36036 X^5-27720 X^4
      +11550 X^3-2520 X^2+252 X-8.
\]
Indeed the exact seven moment identities for this polynomial are
replayed, and its leading coefficient is a unit. Thus \(Q\mid J\)
and \(J(a)=0\). Make \(Q\) monic and set \(X=aY\) in the
local equations, canceling only nonzero powers of \(a\).
Their unique solution in the two low coefficients is
\[
 Q=X^3+u aX^2-\frac65(u+1)a^2X+\frac{3u+4}{10}a^3
\]
for some \(u\) in the field. The linear determinant is a unit.

For weak five, the Gram with weight \(X(1-X)\) on degrees at
most five is invertible (the paid beta determinant costs index
\(1+1+2\cdot6-1=13\)). Thus \(\deg Q\le1\) is impossible,
and \(F\) in degree six is a multiple of
\[
 D=429X^6-1287X^5+1485X^4-825X^3+225X^2-27X+1 .
\]
The degree-six polynomial has unit leading coefficient and the
six exact moments checked in the replay. Therefore \(Q\mid D\)
and \(D(a)=0\). The two local equations normalized at \(a\)
now give the monic
\[
 Q=X^2-\frac65aX+\frac3{10}a^2 .
\]

## 2. Exact integral resultant checks

In the cubic case divide \(J\) by that actual monic \(Q\);
write its three remainder coefficients as \(r_0,r_1,r_2\)
after clearing their denominators by \(50,100,50\), respectively.
Thus \(r_i(a,u)\) are integer polynomials and a solution must
annihilate all three. For each of the three pairs form
\[
 T_{ij}(a)=\operatorname{Res}_u(r_i,r_j),\qquad
 N_{ij}=\operatorname{Res}_a(J(a),T_{ij}(a)).
\]
The three positive absolute norms are nonzero integers and their
gcd is
\[
                  2^{179}3^{118}5^{44}11^{60}13^{50}.
\]
In the quadratic case divide \(D\) by the monic \(Q\) and clear the
two remainder denominators by \(25000,12500\). The two norms
against \(D(a)\) have gcd \(3^6 11^4 13^2\). No primitive
content is removed from any remainder or resultant.

The resultant implications are valid in every field under
consideration. Monic division commutes with specialization.
If two polynomials have a common finite root after specialization,
the ordinary Sylvester matrix of the original stated degrees
has a nonzero kernel, by evaluation at that root. This remains
true if specialized leading coefficients drop. The same holds
at the outer resultant when \(a\) is a common root; thus each
relevant integer norm must vanish in the coefficient field.
The gcd factorizations contain only paid primes, so that is
impossible in characteristic zero or prime characteristic
above sixteen, also over arbitrary extensions.

Run the included SymPy script to replay the fixed moments, both
local solves, the monic divisions, and all the integer resultants.
This is a written/exact-arithmetic obstruction only. The quartic
weak-four and cubic or quartic weak-five cases, and an unordered
field derivation of the actual physical packets, are not closed here.
