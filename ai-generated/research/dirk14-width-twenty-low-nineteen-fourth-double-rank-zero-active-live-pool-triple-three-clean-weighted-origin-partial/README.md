# A weighted literal origin and a live-pool triple: exact remaining placements

**Scope and result.** Take an original real ordinary width-twenty
lower triangular Runge–Kutta tableau of order fourteen with actual ranks
\[
(e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad \dim U=0,\quad f_5=3 .
\]
Use strict cyclic support \(R=\operatorname{supp}\xi\), hidden cubic
\(g|_R=0\), and true \(M_2\) generator \(\xi m(C)\) with an actual affine
zero at a clock \(\rho\) of \(R\). There are three physical pole raws
at \(\rho\), with live signed \(\xi\)-pool, and three ordinarily
weighted exterior cleans, including the literal first row.
Let \(a,t\) be the proper cleans, in physical order, and let
\(\omega\) be the one ordinarily weighted raw at \(\rho\).
Let \(n_d\) count the two unweighted pole raws strictly before a
physical row \(d\). Row comparisons in the table are physical;
equations with \(1\) refer to numerical clocks.

| Remaining physical order | Other necessary conditions |
| --- | --- |
| \(a<\omega<t\) | \(n_a=2\), numerical \(t=1\), \(\Lambda=2\), and \(A_{tt}=0\). |
| \(a<t<\omega\), \(n_a=2\) | \(\Lambda\ne-14\); \(\Lambda=0\) is not excluded here. |
| \(a<t<\omega\), \(n_a\le1\) | \(n_t=2\), \(\Lambda\notin\{0,-14\}\), and none of the proper nominal labels \(a,t,\rho\) is numerical one. |

The table gives disjoint necessary restrictions, not feasible
tableaux. It does not exclude the weighted-origin triple outright.

## 1. Actual nominal profile and pure bands

Use the [active-pole census, §§1–3, 5](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-active-pole-census/README.md)
and the [common hidden-cubic ingress, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md#1-common-hidden-cubic-and-raw-versus-pool-bounds).
Here grade is rooted size minus one, \(E_j,F_j\) are the true
stage and pure-error spaces, and \(M_j=\operatorname{Ann}E_{13-j}\).
Original \(C(2)\) gives \(c_1=A_{11}=0\), since
\(A_{11}c_1=c_1^2/2\). Thus the first row of \(A\) is zero,
and both positive-grade rooted columns and their scalar models
vanish there. Write \(O\) for this weighted exterior clean.
The exterior consists of \(O,a,t\) and the unweighted nonfirst
axis \(s\). The nonzero cubic \(g\in F_3\) spans
\(K_0=\mathbb R e_s\), hence \(e_s\in F_3\).

There are thirteen distinct off-pole singleton \(R\) clocks.
The pure \(v\in F_4\) agrees off the pole with a nonzero scalar
\(P\) of degree at most four. Put \(I=\{i\in R:c_i=\rho\}\).
The true bands are
\[
 Z=K_0+\mathbb R z_\rho,\qquad
 F_6=Z+v\mathcal P_2(C),\qquad F_7=Z+v\mathcal P_3(C).
\tag{1}
\]
The vector \(z_\rho\) is supported on exactly the two unweighted
pole raws and nonzero on each. The census pays one weighted
pole \(\omega\), \(P(\rho)\ne0\), \(\rho\ne0,a,t\), and
\(v_\omega=0\). Thus \(F_5,F_6,F_7\) vanish at actual \(\omega\)
by (1), without assigning its axis to \(E_7\). At each actual
clean, its axis in \(E_7\) and \(6+7=13\) give \(F_6\)
vanishing by its nonzero ordinary weight; then (1) gives
\(F_7\) vanishing. The proper clean labels are distinct.

The genuine ordinary mark
\(b\odot v=\xi T_3(C)\in M_4\), \(\deg T_3\le3\), has
\(T_3(\rho)=0\) by the unweighted pole raws.
Its contrast gives nominal moment (4) of the census with
ordinary budget \(4+9=13\) and signed budget \(3+9=12\).
In particular \(X(X-a)(X-t)(X-\rho)P\) lies in
\(\operatorname{span}(L_6,L_7,XL_7)\).
The literal clean at zero is non-Gauss, so the actual clean
reciprocity makes them all non-Gauss with the common ratio
\(L_6(d)/L_7(d)=\Lambda d-1\). Substitution at two distinct
cleans into \(uL_6+(v_0+v_1X)L_7\) gives
\(v_0=u,v_1=-u\Lambda\). Cancelling the literal \(X\) yields
\[
 (X-a)(X-t)(X-\rho)P\ \propto\ W_\Lambda,\qquad
 W_\Lambda=H-\Lambda L_7,\qquad H=(L_6+L_7)/X .
\tag{2}
\]
Here \(L_n\) is shifted Legendre on \([0,1]\), and \(\propto\)
uses a nonzero scalar. The polynomial \(W_\Lambda\) is orthogonal
to \(\mathcal P_5\) with positive weight \(X\) on \((0,1)\),
since \(XW_\Lambda=L_6+L_7-\Lambda XL_7\). A product of fewer
than six interior sign-change factors would contradict that
orthogonality. Degree six for \(\Lambda=0\), seven otherwise,
makes all its roots simple: six odd-multiplicity interior
roots leave room for neither an odd multiplicity of at least
three nor a repeated additional root. In particular \(P(a)P(t)P(\rho)\ne0\).
Rescale \(P,v\) together to make \(P\) monic.

A separate guard is \(P(0)\ne0\) without chronology.
The actual \(e_O\in E_7=\mathcal P_7(c)+F_7\) decomposes as
\(Q(c)+z+v q_3(C)\), \(z\in Z\), \(\deg Q\le7\), \(\deg q_3\le3\).
All thirteen off-pole singleton reads give \(Q+P q_3=0\),
a polynomial identity by the degree-seven bound. At the
literal origin the pure terms are zero and \(Q(0)=1\);
hence \(P(0)\ne0\). With \(H(0)=14,L_7(0)=-1\), (2)
excludes \(\Lambda=-14\).

## 2. Paid forward and paired reverse primitives

Let \(J f(x)=\int_0^x f\), \(\mathcal J f(x)=\int_x^1 f\).
Clear the actual \(s\) entry of \(P(c)-v\) by \(e_s\in F_3\)
and call the result \(M\). It is grade at most four with
model \(P\), supported only on the three cleans and pole raws.
At each clean \(d\) its value is \(P(d)\).
Multiplying by \(D(C)\), \(\deg D\le2\), then applying \(A\)
reads the exact \(J(DP)\) at each clean and at \(\omega\),
by grade at most seven and (1).

* If \(\omega<a\), use \(D=X(X-\rho)\) at \(\omega\).
  It kills the origin and the whole pole, and both proper
  cleans are later.
* If \(a<\omega,\ n_a\le1\), use \(D=X(X-a)\) at \(a\).
  It kills the origin and the receiver. If one unweighted
  pole raw is before \(a\), clear it by \(z_\rho\in F_6\);
  the other peer and \(\omega,t\) are physically later.

In either case the original input is zero through its
actual receiver \(r=\rho\) or \(a\), so
\[
                       J[X(X-r)P](r)=0 .
\tag{3}
\]
If both unweighted peer raws precede \(a<\omega\),
the one pure direction \(z_\rho\) cannot cancel both:
their actual \(\xi\)-weighted sum of \(P(c)-v\) is
\(-\xi_\omega P(\rho)\ne0\), by the local signed first
moment of the variation and \(v_\omega=0\).
The corresponding sum of \(z_\rho\) is zero, and the
factors of \(X(X-a)\) are nonzero at \(\rho\).

In reverse use the original covector
\[
                       h=b\odot P(c)-\xi T_3(C).
\tag{4}
\]
It is reverse grade four with scalar model \(P\).
Its only possible supports are the ordinarily weighted
\(O,a,t,\omega\): off-pole entries cancel, \(s\) has both
weights zero, and \(T_3(\rho)=0\) removes the signed
mark on all pole raws. In particular the unweighted pole
peers are absent. With \(B=A^\mathsf{T}\),
\(BD(C)h-b\odot\mathcal J(DP)(c)\in M_{5+\deg D}\) for
\(\deg D\le1\). Indeed for reverse grade \(j\) test on
\(E_{12-j}\). Both the scalar primitive pairing and the
transpose pairing are within grade thirteen; Fubini
identifies their scalar values. The correction advances
from \(M_j\) to \(M_{j+1}\) since \(AE_{12-j}\subset E_{13-j}\).
Likewise clock multiplication advances the reverse grade.

If \(\omega<t\), take \(D=X-t\), whose remaining actual
support is before \(t\). Upper triangular \(B\) gives zero
there, and the discrepancy \(M_6=\xi\mathcal P_5(C)\) is
zero at exterior \(t\). With \(b_t\ne0\), this pays
\(\mathcal J[(X-t)P](t)=0\).
If \(t<\omega\) and an unweighted pole peer lies after \(t\),
take \(D=X-\rho\); the remaining support is at \(O,a,t\).
At that after-\(t\) peer, both the true transpose output and
the scalar-weighted model vanish. Its \(\xi\) entry is
nonzero, so the \(M_6\) discrepancy polynomial vanishes
at \(\rho\), hence also at \(\omega\). The zero actual
read at \(\omega>t\) with \(b_\omega\ne0\) gives
\(\mathcal J[(X-\rho)P](\rho)=0\). The chosen peer need
not be after \(\omega\).

For \(\Lambda\ne0\) any such paid forward (3) and matching
reverse equation contradict the
[paired scalar gate, §3](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#3-the-last-origin-clean-case).
The receiver \(r\) is proper and \(H(r)=\Lambda L_7(r)\ne0\):
\(H,L_7\) have no common proper zero by the consecutive
Legendre recurrence. With omitted labels \(j,d\), the gate's
\(Q_r=L_7(r)W_\Lambda/(X-r)\), so
\(P\propto Q_r/[(X-j)(X-d)]\). Equation (3) and
\(\mathcal J[(X-d)P](d)=0\) are its exact two equations
up to nonzero constants. Only the numerical scalar theorem
is reused.

## 3. Stronger reverse read and fixed parameters

If \(\omega<t\), set \(D=I-C\) on covectors. The genuine
reverse gradings and scalar identity
\((1-x)\mathcal Jp-\mathcal J[(1-X)p]=\mathcal J^2p\)
give \((DB-BD-B^2)h\in M_6\).
At last support \(t\) its true entry equals \(-A_{tt}^2h_t\)
by upper triangularity; \(h_t=b_tP(t)\ne0\) and the
\(M_6\) error is zero at exterior \(t\). Thus \(A_{tt}=0\).
The true \(B\) reads of \(h,Dh\) at \(t\) then vanish and
so do their \(M_5,M_6\) error entries. Therefore
\[
                        \mathcal J P(t)
                 =\mathcal J[(1-X)P](t)=0 .
\tag{5}
\]
When \(\Lambda\ne0,t\ne1\), (2) gives the exact indexed
pair \(\{a,\rho\}\) and complementary monic quartic for the
[reverse degree-120 norms](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-reverse-after-both-mask-design/README.md#2-exact-degree-120-norm-for-tne1).
Here \(H(t)\ne0\) and the normalizing powers of \(1-t\)
are nonzero. The [full-degree p131 consequence](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-reverse-after-both-nonterminal-complete/README.md)
forbids the common real zero. It imports only the
numerical coprimality, not any physical double chronology.

For \(\Lambda=0\), either (3) or the first equation of
(5) is impossible. The integer polynomial
\[
 \tfrac12H(X)=1716X^6-5544X^5+6930X^4-4200X^3+
                         1260X^2-168X+7
\]
is Eisenstein at \(7\): all nonleading coefficients
are divisible by \(7\), the constant is not divisible
by \(49\), and \(1716\equiv1\bmod7\).
Its six roots are simple in \((0,1)\) by §1. Equation (2)
makes \(P\) the monic complementary cubic to the three
selected distinct roots. Each scalar identity now has
rational coefficients in these roots and no tableau
weights or entries. In the splitting field of \(H\),
irreducibility gives an automorphism sending the receiver
to any other root.
For (3), send \(r\) to the smallest: the conjugated
monic cubic is strictly negative on \((0,r)\), as is
\(X(X-r)\). For (5), send \(t\) to the largest: the
conjugated cubic is strictly positive on \((t,1)\).
Thus respectively the forward or reverse integral
cannot vanish. This conjugates a scalar algebraic
equation, never a tableau or a possibly transcendental
weight.

If (3) is paid and a proper nominal clock is numerical one,
the same allocation is impossible. If an omitted clock
\(d\ne r\) is one, the paired scalar gate applies with
its reverse integral from \(1\) to \(1\) zero numerically,
without a physical reverse read. Otherwise \(r=1\), so
\(\Lambda=2\) and \(W_2=(2/7)(1-X)L_7'\) by the
[shifted Legendre identity](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-reverse-after-both-mask-design/README.md#3-the-exact-terminal-one-fiber-and-why-it-is-not-covered).
Here \(P\) is the complementary monic quartic to two
distinct roots \(j,d\) of \(L_7'\), and (3) would require
\(\int_0^1 X(1-X)P(X)\,dX=0\).
For this positive weight the monic orthogonal polynomials
\(Q_6,Q_5\) are proportional to \(L_7',L_6'\), by
integration by parts. For a root \(u\) of \(Q_6\),
\[
 Q_5(u)\int_0^1 X(1-X)\frac{Q_6(X)}{X-u}\,dX
                      =\int_0^1 X(1-X)Q_5(X)^2\,dX>0 .
\]
Indeed the quotient is monic of degree five, and
subtracting \(Q_5(u)\) inside the inner product produces
a term orthogonal to \(Q_6\). Partial fractions of
\(P=Q_6/[(X-j)(X-d)]\) now make the zero integral
equivalent to \(Q_5(j)=Q_5(d)\).

These values are distinct. In \(Y=2X-1\) the squared
root values \(\tau=Y^2\) of \(Q_6\) solve
\(F=429\tau^3-495\tau^2+135\tau-5=0\), by differentiation
of the ordinary Legendre polynomial of degree seven.
This is Eisenstein at \(5\). The square of \(Q_5\) is
proportional to \(G(\tau)=\tau(33\tau^2-30\tau+5)^2\)
by the degree-six Legendre derivative.
The remainder of \(G\bmod F\) is not constant:
the leading coefficient \(429\) is a \(7\)-unit,
\(F\equiv2(\tau^3+\tau^2+\tau+1)\pmod7\), and modulo
that cubic \(G\equiv4\tau^7\equiv4\tau^3\equiv
3(\tau^2+\tau+1)\). Thus \(G(\tau)\) generates the
degree-three field \(\mathbb Q(\tau)\); its values on
distinct squared roots are distinct. At the same
squared root the two \(Y\) values are opposites and
\(Q_5\) is odd in \(Y\), with nonzero values by the
positive norm just proved. This rules out \(r=1\) in
(3) as well. The endpoint cut does not assert that all
\(\Lambda=2\) roles contain a nominal label equal to one.

## 4. Disjoint dispatch

If \(\omega<a\), (3) and the reverse at \(t\) are paid:
the fixed parameter is excluded by (3) and all others
by the paired gate. If \(a<\omega<t\), those same
two tests exclude \(n_a\le1\); without that guard (5)
kills the fixed parameter and, by the reverse norms,
every nonzero parameter with \(t\ne1\). This leaves
the first table row, where \(\Lambda=2\) follows from
(2). It is a numerical-one, not physical-terminal,
restriction. If \(a<t<\omega\), then \(n_a=2\)
implies both peers precede \(t\) and neither paid
first-forward nor paired-reverse test applies. When
\(n_a\le1\), (3) rules out the fixed parameter and
the numerical-one nominal roles; an unweighted peer
after \(t\) would supply the paired reverse at \(\rho\),
so both peers must precede \(t\).
These are precisely the three disjoint residual rows.
No new selector was executed, and the two-clean triple
and unrestricted real DIRK14 remain separate.
