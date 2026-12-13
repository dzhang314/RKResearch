# The fixed-H weighted-origin regular chart fails the true first-clean mask

**Exact scope.** Use the original real ordinary width-twenty DIRK14
[regular chart](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md)
with \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(\dim U=0\),
\(f_5=3\), strict cyclic support, hidden cubic, and \(m\) nonzero at
every actual \(R\) clock. This note excludes exactly the three
non-Gauss ordinarily weighted clean allocation with fixed
\(\lambda=0\) and a weighted literal origin. It does not cover the
moving \(\lambda\ne0\) allocations. No numerical test is used.

## 1. The actual earliest proper clean supplies the primitive

Let \(O\) be the literal weighted first zero row. Let \(a,t\)
be the clocks of the two other clean rows, ordered **physically**,
not numerically. Both are proper and distinct. The
[tied-clean theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-eighth-clean-tie/README.md)
applies to this regular allocation: \(a\) is physical raw 8,
\(A_{8,8}=A_{8,s}=0\) at its actual diagonal and the exterior
pure axis, raw 7 is a distinct actual \(R\) donor, and the other
proper clean \(t\) is physically later.

In the \(\lambda=0\) weighted-origin allocation, the true nominal
polynomial is \(M=L_6+L_7=XH\), with \(H=(L_6+L_7)/X\).
The clean hull is \(X(X-a)(X-t)\). Thus \(H(a)=H(t)=0\)
and the original regular numerator is proportional to
\[
                        G(X)=\frac{H(X)}{(X-a)(X-t)}.
\]
Here \(L_i(X)=P_i(2X-1)\) in the Legendre normalization of
the regular theorem, and the quotient defining \(G\) is polynomial.
That theorem supplies \(v\in F_4\), rescaled by one nonzero
factor so that \(m(C)v=G(c)\) on \(R\). Use the true mask
\[
                      U=(XG)(c)-m(C)Cv .
\]
The scalar \(XG\) has degree five and \(m(C)Cv\in F_6\):
it is a linear combination of \(Cv,C^2v\) by the affine
\(m\). Thus \(U\in E_6\), with exact scalar model \(XG\)
regardless of the coefficients of \(m\). Its genuine advance
has pure error in \(F_7\) after subtracting the scalar
primitive, and the actual clean at \(a\) has zero \(F_7\)
values.

The mask is zero on every actual \(R\) row by the profile,
including raw 7 even though its numerical clock is \(a\).
It is also literally zero at \(O\): \(XG(0)=0\) and the
initial pure value is zero. This uses no assumption that
the ordinary weight of \(O\) is zero. The only possible
remaining entries are \(s,a,t\); their taps in true row 8
are zero, respectively by the paid \(A_{8,s}=0\), the
explicit diagonal, and triangularity. Consequently the true
advance at raw 8 is zero, giving
\[
                  \int_0^a \frac{X H(X)}{(X-a)(X-t)}\,dX=0 .
\tag{1}
\]

## 2. A local 5-cycle acts on the six roots of \(H\)

Write \(H_0=H/2\). Expanding the shifted Legendre coefficients
\([X^j]L_i=(-1)^{i-j}\binom{i}{j}\binom{i+j}{j}\) gives
\[
 H_0(X)=1716X^6-5544X^5+6930X^4-4200X^3+1260X^2-168X+7 .
\]
It is Eisenstein at 7: the leader is \(1\) modulo 7, every
lower coefficient is divisible by 7, and the constant is
not divisible by 49. Its six roots are distinct, and the
Galois action on them is transitive.

At 5 its reduction is
\((X+1)(X+2)^5\), with unit leader. All six roots are
integral over \(\mathbb Q_5\) by the corresponding monic
polynomial, and its complete factorization reduces to
these multiplicities. The simple root at \(-1\) lifts to
\(\mathbb Q_5\) by Hensel's lemma; the other five roots
reduce to \(-2\).
The residues of the ascending coefficients modulo 25 are
\((7,7,10,0,5,6,16)\), giving
\(H_0(-2)\equiv945\equiv20\pmod {25}\).
Thus in \(H_0(Y-2)\) the constant has valuation exactly one
and the coefficients of \(Y^1,\ldots,Y^4\) have valuation
at least one, while \(Y^5,Y^6\) have unit coefficients.
For any root in the cluster with \(d=v_5(Y)>0\), compare
the constant and \(Y^5\) terms: the intermediate terms
have valuation strictly above one, and \(Y^6\) strictly
above \(5d\). Hence the minimum can tie only if \(5d=1\).
In particular the ramification index of the local splitting
field over \(\mathbb Q_5\) is divisible by five. That field
is finite Galois, so by Cauchy's theorem its group contains
an element of order five. It restricts injectively to the
global splitting field embedded at the given place, as it
fixes \(\mathbb Q_5\) and is determined by the roots.
On the six distinct roots this element is a 5-cycle.

A transitive permutation group on six points containing a
5-cycle is 2-transitive: the stabilizer of the remaining
point is transitive on the other five, and all point
stabilizers are conjugate. This proves the required ordered
action without any specified ordering of the roots.

## 3. Five scalar conjugates are impossible

Set \(Q_a(X)=H_0(X)/(X-a)\), a degree-five polynomial over
\(\mathbb Q(a)\) with leading coefficient \(1716\).
For an indeterminate \(Y\) define
\[
 P_a(Y)=\int_0^a X
           \frac{Q_a(X)-Q_a(Y)}{X-Y}\,dX .
\]
This is a polynomial in \(Y\), since the difference quotient
is polynomial before evaluation. It has degree exactly four:
the leading coefficient is \(1716\int_0^a X\,dX=858a^2\ne0\)
because \(a\) is proper. The root \(t\ne a\) has \(Q_a(t)=0\),
so (1) gives \(P_a(t)=0\). The stabilizer of \(a\) in the
splitting field of \(H_0\) is transitive on the other five
roots and fixes the coefficients of \(P_a\). Therefore the
single scalar algebraic equality would force all five to be
roots of \(P_a\), a contradiction. This acts only on the
scalar equality after all tableau variables have disappeared;
no conjugate real tableau is assumed.

## Verification

Only the two pinned written regular inputs and the explicit
polynomial calculations above are used. No new finite-role
computation, replay, or moving-parameter assertion is made.
