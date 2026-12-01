# The mixed-adjoint fit reduces the variable cubic to four exact forms

**Result.** In the protected real width-nineteen aligned
full-spread \((f_5,f_6)=(5,7)\) chart with true
\(\dim L_4=4,\dim L_5=5,\ r=6,\ q=5,\ Bw\ne0\),
suppose \(d=Ac-c^2/2\in U\) and that the true cubic
\(v=Ad=w R(c)\) has a nonconstant multiplier. The genuine
row \(h\odot v\) forces a scalar fit with at most one
pole. Exact original honest primitives exclude all but
the following four forms:
\[
\begin{array}{c|c|c|c|l}
 &\deg R&\text{fitted degree}&\text{common degree}
          &\text{additional guard}\\ \hline
 {\rm I}&1&\deg P=4&\deg\gcd(P,R)=1& L\text{ constant, no missed label}\\
 {\rm II}&2&\deg P=3&\deg\gcd(P,R)=1& \text{one actual nonzero missed label}\\
 {\rm III}&2&\deg P=3&\deg\gcd(P,R)=2& \text{no missed label}\\
 {\rm IV}&2&\deg H=4&\deg\gcd(H,R/L)=1&
                  \text{genuine simple pole, not head-occupied}.
\end{array}
\]
Here the regular fit is \(H=LP\); \(L\) is the nonzero
affine multiplier of the actual second adjoint \(h\).
For I, II and IV the corrected scalar model is
\(G=(X-\eta)Z\) up to scale, with \(Z\) a cubic divisor of
the fixed Jacobi factor \(D\) and \(\eta\) outside all seven
fixed Lobatto sites. Both interior sites outside \(Z\) are
original honest rows, and the earlier of them is the
first original nonzero honest row. Case I has exactly
four honest rows and fourteen distinct living-head
physical rows; raw physical 2 is the only zero weight.
This is a **reduction**, not a width-nineteen exclusion.
The constant cubic and nonzero quadratic-head cases
are separate.

Use grade rooted size minus one and the original
\(C=\operatorname{diag}(c),Y=I-C,B=\operatorname{diag}(b)\).
The
[coupled six-head inlet](../erk12-nineteen-aligned-five-seven-six-head-coupled-quadratic/README.md#5-distinct-surviving-solitary-quadratic-the-actual-cubic-inlet)
gives the literal raw axis \(U=\mathbb R e_2\),
a normalized forward generator \(w\) with \(w_2=0\), and
\[
 F_6=U+wP_5(C),\quad W=\operatorname{Ann}(E_6)=sP_4(C),
 \quad s=B w,\quad v=wR(c),\quad v^2=wS(c).
\]
There are at least eleven distinct actual living \(w\)-active
labels. The gauge and \(s=Bw\) make every active row living,
because the only possible raw rows were the actual origin and
physical 2 and both have \(w=0\). The literal terminal
\(\tau=e_{19}\) has actual model \(F=XD\) and terminal weight
\(1/42\). Here \(D(X)=132X^5-330X^4+300X^3-120X^2+20X-1\)
has five distinct real interior roots \(\Xi\). The genuine
model read is \(F(c)=\tau+u_0+wQ(c)\), \(Q\in P_5\), and
\(FR^2=QS\) is exact, with \(0\ne R\in P_2,\ S\in P_5\).
Call an original row **honest** if \(w_i=0\) and \(i\ne2\);
all \(F_6\) reads are zero there. The honest clocks belong to
\(\mathcal N=\{0,1\}\cup\Xi\) by the model read; physical
origin and terminal are both honest.

## 1. Genuine mixed row and regular/pole alternatives

The
[constant-cubic closure](../erk12-nineteen-aligned-five-seven-constant-cubic-closure/README.md)
proves \(h=sL(c)\) with \(0\ne L\in P_1\), and
\(h\odot v\in W\). For clarity, \(h=2bYA-bY^2\in L_2\)
is nonzero at actual physical 18 since \(b_{18}Y_{18}\ne0\)
and the only successor is unit. The row \(hC^3\) is in \(W\),
so on the at least eleven distinct active labels its multiplier
forces \(\deg L\le1\). Also \(h\) kills \(E_9\) at cost
\(2+9=11\), and multiplication of the true cubic \(v\) by
any \(E_6\) column gives a genuine \(E_9\) column, hence
\(h\odot v\) kills \(E_6\). Thus for some \(H\in P_4\)
\[
      L(c_i)v_i=H(c_i),\qquad
      R(c_i)v_i=S(c_i)\qquad (w_i\ne0).
\]
The second equality uses the actual square \(v^2=wS(c)\).
Consequently \(RH=LS\) identically: it holds at at
least eleven distinct labels in degree at most six.
Also \(H\ne0\) because \(v\ne0\) at at least nine
of these labels, whereas \(L\) has at most one root.

**Regular.** If \(L\mid H\), let \(P=H/L\); then
\(S=RP\) and cancellation of nonzero \(R\) gives \(FR=QP\).
Set \(r_0=\deg R\in\{1,2\}\), \(n=\deg P\); the degree of
\(Q\) and these identities give
\[
            r_0+1\le n,\qquad n+r_0\le5,\qquad
            n+\deg L\le4.
\]
Write \(A_0=\gcd(P,R)\), up to nonzero factors, of degree
\(a\), and \(P=A_0P_0\). Then \(P_0\mid F\), by cancelling
\(A_0\) and using coprimality with \(R/A_0\).
At every head-active physical row, \(v_i=P(c_i)\) unless
both \(L(c_i)=R(c_i)=0\). If the actual read differs there,
\(v_i=0,\ P(c_i)\ne0\), so \(Q(c_i)=0\) by \(FR=QP\),
and \(F(c_i)=0\) by the actual marker relation. Ignore any
missed zero **only when a separate zero mark is present**.
Let \(B_0\) be the monic hull of the missed **nonzero**
active labels. Its degree \(\ell\) is at most one and at most
\(r_0-a\). Its roots are in \(\Xi\) and are disjoint from
the roots of \(P\). Put \(Z=B_0P_0\), which is a fixed divisor
of \(F\), and \(G=B_0P=A_0Z\). For all nonzero
head-active clocks the actual vector
\[
                      B_0(C)\,[P(c)-v]
\]
vanishes. It has true grade at most
\(g=\max(n+\ell,3+\ell)\) and model \(G\).
At an active zero clock the two readings can differ only
if \(P(0)\ne0\); if \(G(0)=0\), then \(P(0)=0\) since all
roots of \(B_0\) are nonzero, so this vector also clears
that active zero without a mark.

**Pole.** Otherwise \(L\) is nonconstant with a real root
\(\lambda\) and \(H(\lambda)\ne0\). Then \(L\mid R\);
this follows from \(RH=LS\). No head-active row has
clock \(\lambda\), by the literal read \(L(c_i)v_i=H(c_i)\).
Write \(R=L R_1\), \(H=A_0 Z\) with \(A_0=\gcd(H,R_1)\)
of degree \(a\le r_0-1\). Cancellation gives
\(F R L=QH\) and therefore \(Z\mid F\):
after cancelling \(A_0\), the factor \(Z\) is coprime
to both \(L\) and \(R_1/A_0\). The degree of \(Q\)
gives \(\deg H\ge r_0+2\) and \(\deg H\le4\).
Use the actual head-cleared input
\[
                       H(c)-L(C)v
\]
of true grade at most \(g=\max(\deg H,4)=4\), with
model \(G=H=A_0Z\). It clears all actual head rows,
including any zero, by the mixed-row identity.

## 2. Strict first honest primitives and the exhausted degrees

In either case, denote the indicated input by \(V\)
and its model by \(G\). On every honest row the read
is \(G(c_i)\). For a nonnegative integer \(j\), use
\(C^j V\) and subtract its read at raw physical 2
times the genuine \(e_2\in F_2\). This does not
change the scalar model. If \(g+j\le5\) and either
\(j\ge1\) or \(G(0)=0\), the resulting actual
vector vanishes at every head row, every zero clock
other than the already cleared raw 2, and at
every strict predecessor of the first nonzero
honest row \(i\) with \(G(c_i)\ne0\).
Such a row exists: \(j=1\) is always affordable
in both branches; if there were no such row, this
marked input would be numerically zero with the
nonzero model \(XG\) at genuine grade at most
five, contrary to anchored scalar separation.
Write \(x=c_i\in\Xi\cup\{1\}\). Its actual advance
on every such test is zero by strictness, while
the grade-at-most-six pure error is zero at this
honest row. Thus
\[
                          J[X^j G](x)=0
\]
for the stated marks. This also gives the same
identity at any earlier nonzero honest row at
which \(G\) happens to be zero, since all its
strict predecessor reads were still zero.

For a monic divisor \(Z_0\mid F\) of degree at most
\(4-2m\), where \(m=0,1,2\), and
\(x\in\Xi\cup\{1\},\ Z_0(x)\ne0\), the exact matrix
\[
                  \big(J[X^{1+i+j}Z_0](x)\big)_{i,j=0}^m
\]
is nonsingular. For \(m=0\) this is the 212-choice
[fixed divisor gate](../erk12-nineteen-aligned-five-seven-six-head-constant-cubic/README.md#1-the-raw-tap-is-literally-zero-at-each-honest-nonzero-receiver).
For \(m=1,2\), the new exact replay below includes
all 102 and 6 choices, with denominators cleared by
60. These gates are finite identities at fixed
roots, not numerical tests in the variable parameter.

If \(G(0)\ne0\) and \(\deg G\le4-a\), the marks
\(j=1,\ldots,a+1\) are all true through grade five.
In the regular branch the only possible extra
grade over \(\deg G\) comes from \(3+\ell\):
for \(a=0\), \(\ell\le1\); for \(a=1\),
\(\ell=1\) would force \(r_0=2,\ n=3\) and violate
the assumed degree; for \(a=2\), \(r_0=2,n=3\)
already violates it. In the pole branch the only case
in the given degree condition is \(a=0\), since
\(a=1\) requires \(r_0=2,\deg H=4\).
The moment matrix with \(m=a\) then contradicts
\(A_0\ne0\).

If \(G(0)=0\), write \(G=X\widehat A\,\widehat Z\),
taking the removed factor \(X\) from \(Z\) if it
divides \(Z\), and from \(A_0\) otherwise. Then
\(\widehat Z\mid F,\ m=\deg\widehat A\le a\), and
\(\deg\widehat Z\le4-2m\) because in both branches
\(\deg G\le5-a\). The marks \(j=0,\ldots,m\) are
affordable: \(\deg G+m\le5\); in the regular case
\(3+\ell+m\le5\) since \(\ell\le r_0-a\le2-a\);
in the pole case \(g=4,\ m\le1\). They are the
same forbidden moment system for \(\widehat A\).
This explicitly keeps a missed active zero and the
raw row, rather than treating either as a merged stage.

The regular branch thus requires \(\deg G>4-a\)
and \(G(0)\ne0\). With \(r_0=1\) this forces
\(a=1,n=4,\ell=0\) and \(L\) constant. With \(r_0=2\)
one has \(n=3\); the only surviving pairs are
\((a,\ell)=(1,1),(2,0)\). In the pole branch only
\(r_0=2,\ \deg H=4,\ a=1\) survives.
These are exactly the four forms in the statement.
No quadratic common factor in III is assumed to
have real roots.

## 3. Original honest scalar axes and the three linear residuals

Each honest axis \(e_i\) is in the actual \(E_6\):
all \(W=sP_4\) rows vanish there. No two honest
physical rows can share their numerical clock,
since they agree on \(P_6(c)+F_6=E_6\), incompatible
with their actual axes. This does not forbid a
head-active peer at the same label.

The actual scalar models of these axes are the
degree-six cardinal polynomials \(\Lambda_\xi\) on
the fixed seven nodes \(\mathcal N\). To see this,
the interpolation weights \(\omega_\xi=\int_0^1
\Lambda_\xi\) are exact through degree eleven:
division by \(X(X-1)D\) reduces to degree six,
because \(D\) is orthogonal to \(P_4\) with weight
\(X(1-X)\). All seven weights are positive. Use
\(X(1-X)(D(X)/(X-\xi))^2\) at an interior site
and \((1-X)D^2\) or \(XD^2\) at the endpoints:
each has positive integral, and only one nonzero
read on \(\mathcal N\).
If \(P_i\) is the genuine model of \(e_i\),
the six original ordinary marked tests give
\[
  \sum_{\xi\in\mathcal N}\omega_\xi P_i(\xi)\xi^j
            = b_i c_i^j,\qquad 0\le j\le5.
\]
For a nonorigin honest row \(P_i(0)=0\) by the
actual origin anchor. For physical origin
\(P_1(1)=0\) by the literal honest terminal read.
Thus in each case, after removing the right
point mass, the signed test has support on at
most six fixed sites and all six Vandermonde
moments are zero. Its individual coefficients
vanish. The actual honest stage evaluation is
\(P_i(c_i)=1\), giving \(P_i=\Lambda_{c_i}\) and
\(b_i=\omega_{c_i}>0\). In particular origin is
not raw. It follows that no higher-grade decoder is needed for an
honest-supported input: any genuine vector through grade six
supported on honest rows and possibly raw 2
has a model vanishing at each fixed site without
an original honest row. Raw 2 contributes just
its pure \(F_2\) axis.

In I, II and IV, \(G\) has degree four and, up to
scale, the form \(Z(X)(X-\eta)\) with \(Z\mid D\)
monic of degree three: \(G(0)\ne0\) eliminates
zero from the fixed factor. Clear raw 2 from
\(V\); in II the only missed label is the actual
nonzero root of the affine \(L\), so there is no
other missed zero. Thus the **unmarked** corrected
\(V\) is supported honestly in these three cases
(and in III as well). At the paid first \(x\),
the primitive equation is
\[
             J[X^2Z](x)-\eta J[XZ](x)=0.
\]
The denominator \(J[XZ](x)\) is nonzero by the
fixed-divisor gate since \(Z(x)\ne0\). The new
180-choice replay with \(\eta\in\mathcal N\) and
\(\eta\ne x\) shows \(\eta\notin\mathcal N\);
it includes cases where \(\eta\) is a root of
\(Z\) and creates a repeated factor. Therefore
both omitted interior sites of \(Z\) are genuine
honest rows, by the actual model support just
proved. The earlier of them, rather than unit,
is the first nonzero honest with \(G\ne0\).
There is no earlier nonzero honest with
\(G=0\) either. Such a distinct label \(y\)
would force the same ratio of primitives, but
the 150-choice replay includes every distinct
fixed \(x,y\) with \(Z(x)\ne0\), even if \(Z(y)=0\),
and verifies the nonzero two-row determinant.
Thus \(x\) is the first actual nonzero honest
row in original chronology.

In I, write \(R\) as a multiple of \(X-\eta\).
Then \(w\) is proportional to its fixed cubic
factor \(P_0=Z\) on all active rows: this follows
from \(v=wR=P\) away from \(\eta\), and from
\(F=P_0 Q\) and \(F(\eta)\ne0\) if the root is
actually active. The known actual \(s=bw\)
moments through ten and \(bw^2\) moments through
nine follow from \(sP_4\) applied to respectively
\(P_6(c)\) and \(wP_5(c)\). Since \(bw^2\) is a
constant multiple of \(sZ(c)\), its moments at
marks eight and nine extend the \(s\) moments
through twelve. Active peers at a common clock
would have identical \(1,w\) reads, hence give
a localized contrast in \(W=sP_4\), impossible
on its at least eleven active labels. So there
must be at least fourteen distinct active
physical rows by Vandermonde. The origin, the
two omitted interior sites, unit and raw 2
leave at most fourteen. This proves the sharp
physical count in I.

## 4. Exact arithmetic

[replay.py](replay.py) verifies nonzero Hankel
products \(96,59\bmod181\) for the 102 and 6
choices. For the linear residuals it verifies
the respective products \(172,309\bmod479\)
of the 180 and 150 gates. All scalar integrations
here have integrand of degree at most five, scaled
by 60. The split roots are \(52,81,91,101,130\)
modulo 181 and \(64,163,240,317,416\) modulo
479, with surviving leader \(132\).
In a place over the stated prime the roots of
\(D/132\) have pairwise distinct reductions, not
zero or one. Every allowed assignment of distinct
real fixed labels therefore reduces to a tested
assignment. An exact zero would give a zero
residue. [VariableCubicGates.lean](VariableCubicGates.lean)
checks the same integer arithmetic on stock Lean;
the tableau and chronological deductions are written.
