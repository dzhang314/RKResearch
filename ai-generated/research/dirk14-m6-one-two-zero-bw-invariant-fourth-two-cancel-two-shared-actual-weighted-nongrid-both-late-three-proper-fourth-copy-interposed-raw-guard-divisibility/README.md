# Real DIRK14 M6 (1,2): exact characteristic-zero removal of the 80 raw projection guard degrees

**Purpose.** Use the same regular fourth first-copy, sole interposed
exterior chart and the same cleared \(Q_0,B_0\), padded \(T_B\),
\(A_B\) as in the
[degree-182 monic projection](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-interposed-monic-rate-projection/README.md).
This packet proves an exact algebraic divisibility over
\(\mathbb Q(b,c)[U]\) before any residue gcd. None of its auxiliary
parameter choices is a proposed tableau, and the divisibility
does not require a pure mean for the exterior. It does not by
itself exclude the regular branch.

Write \(F=F_n\) for the exact third-row numerator,
\(R=R(U,z)\) for the exact local fourth clock law,
\[
 A_1(U,z)=\operatorname{Res}^{(2,11)}_V(F,T_B),\qquad
 A_B(U)=\operatorname{Res}^{(2,38)}_z(R,A_1).
\]
Set \(L=b^3(b-2)(c-1)-6(2b-1)(b-c)U\) and
\(L_*=b(2b-c)(b-c)-6(c-1)(c-2)U\), and use the
auxiliary cubic \(S_0\) of the
[corrected base-point proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-interposed-basepoint-local-debit-repair/README.md).
The exact degree-80 factor is
\[
\begin{split}
 G(U)={}&U^{22}L^4L_*^4\,[R(U,1)R(U,b)R(U,c)]^4\\
 &{}\cdot(6U-b^2)^4(6U-b^3)^6
       (6(c+1)U-b^2(b+c))^2 S_0(U)^2 .
\end{split}
\]

## 1. Exact factors before the last projection

**The artificial \(V=0\) root.** At \(V=0\) both cleared
polynomials \(Q_0,B_0\) vanish at \(x=1,b\) as exact
coefficient identities. This uses the un-divided positive
moment polynomials, not evaluation of an expression
with a \(V\) denominator. The two evaluation vectors on
\(1,b\) give rank loss at least two in the five-row
padded Sylvester matrix. Equivalently a constant
invertible row operation can make two rows vanish on
this divisor, so \(V^2\mid T_B\) exactly. The padded
quadratic norm identity therefore gives
\(F(U,0)^2\mid A_1\): the residual polynomial in \(V\)
after division by \(V^2\) is padded to degree 9, and
the norm of \(V\) is \(F(U,0)/[V^2]F\). Since
\(F(U,0)=c^4(b-1)U L_*/72\), this pays \(L_*^2\).

**Three artificial proper-clock roots.** At \(z=1,b\)
all four coefficients of \(B_0\) vanish identically.
At \(z=c\) they vanish modulo the true equation \(F\),
as checked by exact pseudo-division in \(V\) over
\(\mathbb Q(b,c,U)\). Hence at either generic algebraic
root of \(F\), the cleared \(B_0(x)\) is divisible by
\(z-t\) for each \(t=1,b,c\). The inner padded determinant
is degree two in the coefficients of \(B_0\), so it has
\((z-t)^2\) on each \(V\)-root. Taking the norm over
both gives \((z-t)^4\mid A_1\). These monic divisions
in \(z\) are exact in \(\mathbb Q(b,c)[U,z]\), since
\(A_1\) is polynomial there and the remainders vanish
over \(\mathbb Q(b,c,U)\).

**The genuine eleven powers at the artificial \(U=0\).**
The exact roots of \(F(0,V)\) are \(0\) and
\(c(b-c)(b-2c)/(6(b-1)(b-2))\), simple over the formal
coefficient field. At \(U=\varepsilon\) the two unique
formal branches exist by the simple-root recurrence.
The Laurent replay, keeping \(z\) independent, gives
orders at least 9 and 2 for the literal \(T_B\) on
those branches. Thus \(U^{11}\mid A_1\); no leading
coefficient of \(F\) has a pole there.

**The actual leading-coefficient drop \(L=0\).**
Let \(U_l\) be the exact root of \(L\) and put
\(U=U_l+\varepsilon\), \(w=\varepsilon V\).
The polynomial \(\varepsilon F(U_l+\varepsilon,w/\varepsilon)\)
has two simple roots in its constant term, one zero.
The zero formal branch gives finite \(V\), hence no
pole in \(T_B\). On its other branch,
\(\widehat Q=\varepsilon Q_0,\ \widehat B=\varepsilon^4 B_0\)
are power-series polynomials. Their leading terms
both vanish at \(x=c\), where the leading \(\widehat Q\)
has a nonzero derivative. Denoting the order-\(0,1\)
coefficients by subscripts, the exact identity
\[
  \widehat B_1(c)\widehat Q'_0(c)-
               \widehat Q_1(c)\widehat B'_0(c)=0
\]
is checked by the original scaled coefficient formulas.
Thus the unique formal root near \(c\) of \(\widehat Q\)
also kills \(\widehat B\) to order at least two.
The padded determinant of the two scaled polynomials
has that order, even if the other root lies in an
extension: once the monic factor at the simple root
is extracted, the remaining padded norm is a
power-series expression, with no pole. Undoing
the scaling, \(T_B\) has order at least
\(2-(3+8)=-9\) on the large branch. The leading factor
\([V^2]F^{\,11}\) has order 11. Thus \(L^2\mid A_1\).

The three \(U\)-only factors are pairwise coprime over
\(\mathbb Q(b,c)\), and their product is coprime to the
three literal monic-in-\(z\) factors. Therefore
\[
 U^{11}L^2L_*^2[(z-1)(z-b)(z-c)]^4 \mid A_1.
\]
The outer padded norm immediately pays
\(U^{22}L^4L_*^4[R(U,1)R(U,b)R(U,c)]^4\) in \(A_B\).
This counts any common \(U,L_*\) factors already
inside the three \(R(U,t)\) with their full multiplicity,
without treating them as coprime artificially.

## 2. Four additional independent auxiliary rate factors

At the artificial roots \(z=0,\ U=b^k/6,\ V=c^k/6\),
\(k=2,3\), the exact \(F\)- and \(R\)-roots are simple
and both leading coefficients are nonzero over the
formal proper field. Put \(U=b^k/6+\varepsilon\)
and follow those actual formal polynomial branches
(not physical stages). The replay checks every cleared
coefficient of \(B_0\) to order at least 2 for \(k=2\)
and 3 for \(k=3\). Therefore those particular factors
of the double norm have orders at least 4 and 6.
The other factors have no poles at these finite
points; this earns \((6U-b^2)^4(6U-b^3)^6\).

The exact auxiliary zero-clock fibre
\[
 z=0,\quad U=b^2(b+c)/(6(c+1)),\quad V=c^2(b+c)/(6(b+1))
\]
has \(F=R=0\), the needed finite simple roots, and
every \(B_0\) coefficient zero. Hence it similarly
earns \((6(c+1)U-b^2(b+c))^2\).

For the auxiliary \(S_0\) use the three exact roots
\(s\) of the cubic \(\chi\) from the corrected
base-point proof. Their exact mapped \(U_0(s)\) are
three distinct roots of \(S_0\), with finite simple
designated \(V_0(s),z=s\) roots in \(F,R\);
the prior auxiliary arithmetic checks these
properties independent of any real tableau. At
all three such pairs the present scaled formulas
give every numerator coefficient of \(B_0\)
divisible by \(\chi\): the exact fourth band \(D\)
and pure numerator \(M_0\) vanish on the branch.
The \(B_0\) coefficient check is replayed directly
rather than assuming another raw. Formal continuation
in \(U-U_0(s)\) therefore gives order at least two
in its double norm. Distinctness of those three
images proves \(S_0^2\mid A_B\).

The four new rate factors are pairwise coprime and
coprime to the product from §1 over \(\mathbb Q(b,c)\).
This is a generic nonidentity check: a single
complete-degree rational-parameter specialization
modulo 202751 gives the required nonzero resultants.
It is not a specialization of a possible tableau
or a replacement of any exact divisibility above.
Thus the full product \(G\) divides \(A_B\)
in characteristic zero.

For applying this identity at a fixed proper triple,
use ordinary polynomial division after normalizing
the leading coefficient of \(G\). All defining
coefficient operations involve only the literal
proper clock units and that leading coefficient.
A later check of those units is enough to specialize
the exact quotient, including at coalesced auxiliary
rate values. The formal series required only the
generic fraction field to prove the polynomial
identity, and are not assumed nondegenerate at an
unverified coefficient specialization. This is
not an argument from a modular multiplicity.

The two exact runs verify all coefficient identities
and the necessary truncated Laurent zeros, with
independent five-row/recursive quadratic-norm
computations where a determinant is used. No Lean
or numerical fit is used, and no stronger stage result
is claimed here.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

