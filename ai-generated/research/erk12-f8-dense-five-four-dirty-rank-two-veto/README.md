# Four or more dirty labels exclude a rank-two eight-row dense-five bank

This is a forward-bank obstruction, not an ordinary order-twelve
stage lower bound. Let \(A\) be a real strictly explicit \(8\times8\)
Runge–Kutta array, with clocks \(c=A\mathbf1\) and
\(C=\operatorname{diag}(c)\). Suppose there is a true polynomial
decoder \(D:\mathbb R^8\to\mathcal P_4\) through rooted size five.
Suppose also that the literal eighth stage is truthful through
rooted size six at its own clock. If the quadratic defect
\(d=Ac-c^2/2\) has at least four distinct dirty labels (values of
\(c_i\) at rows with \(d_i\ne0\)), then the true size-six source
space of \(D\) has dimension at least three. All clocks and
coefficients may be signed or exterior. Zero, a repeated clean
and dirty clock, and zero taps are not excluded unless a stated
consequence rules them out. Fewer than four dirty labels are
outside this certificate.

## Actual rank and chronology

Normalize the true rooted derivative profiles \(V_t\) to have
exact model \(X^{|t|-1}\). Let \(F_j\) be the span of the literal
differences \(V_t-c^{|t|-1}\) for \(|t|\le j\).
Multiplication by \(C\) and application of \(A\) take \(F_j\)
into \(F_{j+1}\): add a leaf or add a unary root to a genuine
nominal-zero combination. The latter has the common
normalizing factor in its degree. A root product of two
quadratic defects gives \(d^2\in F_5\). In particular
\[
 d,Cd,Ad,Ac^2-c^3/3\in F_4,\qquad
 C^2d,A(Cd),Ac^3-c^4/4\in F_5,\qquad
 C^3d,A(C^2d),Ac^4-c^5/5\in F_6 .
\]

The decoder sends \(c^j\) to \(X^j\) for \(0\le j\le4\),
annihilates \(F_5\), and hence has a three-dimensional kernel.
The distinct dirties give
\(F_5=d\,\mathcal P_2(C)\) by Vandermonde. Similarly a source
space of dimension at most two would give
\(F_6=d\,\mathcal P_3(C)\). Indeed its bush source has a
nonzero degree-five term, and its differences from that
source span \(D(F_6)\), because the sources are
\(X^5-DV_t\) at \(|t|=6\). Thus
\(\dim F_6=\dim F_5+\dim D(F_6)\le4\).
This proves the equality by the four actual distinct labels.

The scalar \(c^0,\ldots,c^4\) and \(F_5\) are independent and
together span the full space. In particular no two rows
have identical profiles through size five. This excludes two
dirty rows with the same clock: from \(d^2\in F_5\) there is a
nonzero polynomial \(P_d\in\mathcal P_2\) such that
\(d_i=P_d(c_i)\) on all dirty rows, and all differences through
five are \(d\mathcal P_2(C)\). Every clean row, where \(d_i=0\),
is truthful through six by the equality for \(F_6\). Its true
incoming row therefore reads \(J_x f=\int_0^x f(T)\,dT\) on
each genuine input through size five with nominal model \(f\),
by the actual unary extension. Its through-five profile at
a fixed clock is unique.

There are at least three clean clocks: otherwise a nonzero
\(U\in\mathcal P_2\) zero on the at most two clean clocks with
\(P_d\ne0\) would give the same original column for
\(P_dU(c)\) and \(U(C)d\), but the decoder sends the first to
the nonzero polynomial \(P_dU\) and the second to zero.
There cannot be four clean rows. The first seven literal
rows have a nonzero through-five profile combination
vanishing on them, since the eight profiles span as just
shown. Its nominal polynomial \(f\in\mathcal P_4\) is
nonzero, since its read at the truthful eighth row is nonzero.
If there were four clean rows, the first seven would include
the true origin and two distinct nonzero clean clocks. At
each of those two reads we have both \(f(x)=0\) and \(J_xf=0\)
by strictness and actual local order. That supplies three
distinct double zeros of the nonzero primitive \(Jf\) of
degree at most five, impossible.

Consequently there are exactly five distinct dirty physical
rows. The first nonzero clean row \(h\) must be physical six
or later: its genuine tall-size-six read is nonzero, and the
tall-size-five input is zero on the first four physical
predecessor positions. Its previous rows are all dirty apart
from the origin. Rescale by this nonzero \(h\), so its clock
is one. Its actual \(A(Cd)\) and \(A(C^2d)\) reads vanish,
so at this row the identical earlier data of \(XP_d\) and
\(X^2P_d\) show
\[
 I_1(XP_d)=I_1(X^2P_d)=0,\qquad
 P_d=\kappa P,\quad P=X^2-\frac65X+\frac3{10},
 \quad\kappa\ne0 .
\]
The two lower coefficients are uniquely determined against the
quadratic coefficient by the invertible two-by-two moment
matrix. This normalization does not require positive clocks.

## The two literal high contradictions

Write \(J\) for polynomial integration from zero to its
argument, \(J_1=J(XP)\), \(J_2=J(X^2P)\).
At all dirty rows, the true \(A(Cd)\) and \(A(C^2d)\) readouts
give polynomial relations
\[
 \begin{split}
 R&=Q P-J_1,\quad Q\in\mathcal P_2,\\
 S&=\widetilde QP-J_2,\quad \widetilde Q\in\mathcal P_3,\\
 R(c_i)&=S(c_i)=-P(1)a_{ih}.
 \end{split}
\]
To obtain the first relation, \(Cd/\kappa\) is the
physical \(XP(c)\) minus the clean-column adjustments
\(P(1)e_h\) and \(\theta P(\theta)e_8\), where \(\theta=c_8\).
The origin adjustment is zero. The terminal column of
\(A\) is zero. The actual polynomial primitive on \(XP\) is
\(J_1(c)\) plus a member of \(d\mathcal P_2(C)\) by
\(Ac^j-J(X^j)(c)\) for \(j\le3\). The same reasoning with
\(C^2d/\kappa\) uses the original degree-four primitive and
\(d\mathcal P_3(C)\). The signs displayed above include the
actual incoming tap into \(h\).

The nonzero \(R\) has degree at most four: \(P,J_1\) are
coprime. It must vanish at every earlier distinct dirty
clock. So there are exactly four predecessors of \(h\)
besides the origin, physical \(h=6\), and the last dirty row
has physical index seven and clock \(q\) distinct from those
four. In particular \(R(q)\ne0\), \(\deg R=4\), and
\(S=L R\) for an affine \(L\). Reduction modulo \(P\)
calculates \(L\) exactly:
\[
 L\equiv J_2/J_1\pmod P,\qquad L(X)=(8X-2)/5.
\]
The genuine equal tap read on row seven forces \(L(q)=1\),
so \(q=7/8\). The computation holds also if a dirty clock
coincides with a clean one; it does not assume distinctness
between those two classes.

Finally use the *true degree-four polynomial* \(R\) as a
primitive input. Since \(Ad\in F_4\), and
\(Ac^2-c^3/3\in F_4\subset d\mathcal P_2(C)\), write
\[
 P(0)a_{i1}+P(1)a_{ih}=JP(c_i)+U(c_i)P(c_i)
\]
on every dirty row for some polynomial \(U\) of degree at
most two. This is just \(Ad\) applied to
\(d/\kappa=P(c)-P(0)e_1-P(1)e_h-P(\theta)e_8\),
using the literal first and second scalar primitives.

The actual degree-four primitive defect
\(AR(c)-JR(c)\) belongs to \(d\mathcal P_3(C)\); write it
on all dirties as \(ZP\) with \(Z\in\mathcal P_3\).
At the first four dirties the only possible nonzero input
\(R(c_j)\) is at the origin, with \(R(0)=Q(0)P(0)\).
Therefore
\[
 Q(0)JP-JR+(Q(0)U-Z)P=\phi R
\]
for an affine \(\phi\): the left polynomial has degree at
most five and vanishes at all four distinct roots of \(R\).
At \(q\), row seven also sees the clean \(h\), so its true
primitive condition adds
\((R(1)-Q(0)P(1))a_{7h}\) to this last formula.
Here \(J_1(1)=0\), and \(a_{7h}=-R(q)/P(1)\),
so necessarily \(\phi(q)=Q(1)-Q(0)\).
This is the actual row-seven degree-four payment; it is not
an assumption that the two earlier marked payments suffice.

Modulo \(P\), use \(JR=J(QP)-JJ_1\) and
\(JJ_1=XJ_1-J_2\). With \(Q=Q_0+Q_1X+Q_2X^2\),
\[
 \phi(X)=Q_1+(Q_2+1)L(X)-X .
\]
Both sides are affine and the division by \(J_1\) is valid
in the polynomial quotient. The actual \(L(q)=1\) then
gives \(\phi(q)=Q(1)-Q(0)+1-q\), forcing \(q=1\).
This contradicts \(q=7/8\). Nonzero divisors used here
are the rank pivots furnished by the dirty labels,
\(P(0)=3/10\), \(P(1)=1/10\), \(\kappa,h\),
the unit \(J_1\bmod P\), and \(R(q)\); no weight or
earlier tap is divided by.

Run **python3 -B verify.py** and **sha256sum -c MANIFEST.sha256**.
The verifier checks exact rational polynomial identities; the
arguments about original ranked inputs and chronological
support are the mathematical proof above. No Lean, numerical
optimization result, or new ordinary-order bound is claimed.
