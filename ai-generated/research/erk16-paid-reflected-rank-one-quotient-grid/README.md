# The physical rank-two quotient and fixed clock grid in the rank-one order-16 band

Work over a field \(K\) in which \(16!\ne0\). In this note a grade is
rooted size minus one. Assume one strictly explicit width-24 tableau of
ordinary order sixteen and all hypotheses in (1) of the
[reflected-rank reduction](../erk16-paid-reflected-rank-small-band-jacobi/README.md).
Thus the original last row \(t\) satisfies \(b_t\ne0,\ c_t=1,\ d_t=0\),
the physical origin \(o\) has \(c_o=0\), and
\[
 y=1-c,\quad N=A^T,\quad d=2N(yb)-y^2b,\quad
 S=\{y_i:d_i\ne0\},\quad |S|\ge8,\quad
 E_8^\perp=d\,K[X]_{\le5}(y),\quad f_5\ge5,\quad f_8=9.
\]
Call \(f_j=\dim F_j\), where \(F_j\) is the original grade-\(j\)
pure space and \(E_j\) is the original numerical space. Use the
blind carrier \(\mathcal H\) and fifth-grade trace fits from that
reduction. The additional hypothesis here is that the reflected fit
rank of \(F_5\) is **one**. A fit is an original \(w\in F_5\) with
\(dw=dQ(y)\), \(ybw=dP(y)\), for \(\deg Q\le5,\ \deg P\le4\).
Write \(V=ybQ(y)-dP(y)\) for the contrast of a nonzero fit.

We first earn \(\dim(E_8/E_7)=2\), before making any scalar
approximation to an actual row. This two-dimensional quotient improves
the reverse port by a grade and locates **every** original live
nonorigin zero-seed, nonunit row at a fixed Jacobi clock. The latter
provides a finite list of physical contrast possibilities. The
standalone arithmetic checks the grid claims only. This is a
written structural reduction, not itself an exclusion or a Lean proof.

## 1. Earning the dimensions and every support count

Put \(m=|\{i:d_i\ne0\}|\), \(h=\dim\mathcal H\). The earlier reduction
gives \(f_5=5\), \(m\ge15\), \(h\ge4\), and \(h=|\{i\notin\{o,t\}:d_i=0,\ y_ib_i=0\}|\).
It also proves that a nonzero fifth-grade fit has at least three
distinct numerical contrast labels. Any contrast is on a physical
row with \(d_i=0,\ y_ib_i\ne0,\ Q(y_i)\ne0\). It is disjoint from
the seed, blind and terminal sets. Hence there are three or four
physical contrast rows, and \(h=4\) or \(5\). No row is counted
more than once; in particular the original origin is not blind.

For \(w\in F_4\), its first clock mark belongs to \(F_5\), so both
fits of \(w\) refund one degree: \(\deg Q\le4,\ \deg P\le3\).
This is the one-mark specialization of §3 of the
[paid ingress](../erk16-paid-physical-weak-ingress/README.md), using the eight seed labels to separate
the two actual polynomial products. If this pair were nonzero, it
would have at least four distinct contrast labels. The same
\(m+h+1\ge20\) physical count leaves at most four contrast rows,
and the genuine weak-four packet of §4 in the reflected-rank
reduction then gives a contradiction over every paid field.
It follows that the original \(F_4\subseteq\mathcal H\).

If \(f_4=4\) and \(F_4\) is clock-invariant, the paid outgoing gain
at grade four charges two to \(F_5\), against \(f_5=5\).
If it is not invariant, actual clock advance at the one-dimensional
step gives \(F_5=F_4+CF_4\subseteq\mathcal H\), contradicting
fit rank one. Thus \(f_4=3\) by paid strict pure growth
(\(f_3=2\) as well). These Hermite uses are on the actual spaces;
the required forward primitive orders are at most five.

Let \(W=F_5\cap\mathcal H\), of dimension four. If \(W\) is
clock-invariant, the paid outgoing gain at grade five gives
\(f_6\ge\dim W+3=7\) (only primitive orders through six).
If it is not invariant, \(F_6\cap\mathcal H\) contains
\(W+CW\) of dimension at least five. Were \(f_6=6\),
a nonblind \(w\in F_5\) would span \(F_6\) modulo \(\mathcal H\).
Because \(Cw\in F_6\), there would be a scalar \(\alpha\) with
\(Cw-\alpha w\in\mathcal H\). On all physical seed rows this
would give \((1-X-\alpha)Q(X)=0\) at all \(|S|\ge8\) clocks.
It is a nonzero polynomial of degree at most six, impossible.
So again \(f_6\ge7\). Strict growth to \(f_8=9\) now gives
\[
                    f_6=7,\qquad f_7=8.
\]
Polynomial separation at grade seven is paid by original size
\(2\cdot7+1=15\), so \(\dim E_7=f_7+8=16\). The full annihilator
has dimension six by interpolation on \(S\), so \(\dim E_8=18\).

## 2. The physical quotient

The functional \(d y^6\) annihilates \(E_7\): multiply a true
\(E_7\) input by the sixth scalar power of \(y\) to reach grade
at most thirteen, where the degree-one reflected seed annihilates
at ordinary cost \(13+1+2=16\). It does not annihilate \(E_8\),
since its polynomial cannot agree with a degree-at-most-five
polynomial on the at least eight distinct seed labels. Thus its
kernel on \(E_8/E_7\) is a line.

For any original coordinate \(i\) with \(d_i=0\), we have \(e_i\in E_8\)
by the **full** annihilator and \(d y^6(e_i)=0\). The original
\(e_t\) has the same two properties, and is not in \(E_7\) by
\(\texttt{EndpointCauchy.endpoint\_coordinate\_out}\) at paid size 15,
using the actual \(b_t\ne0,\ c_t=1\). It therefore spans that
kernel line. For each such physical row there is \(\lambda_i\) with
\[
                            e_i-\lambda_i e_t\in E_7.             \tag{2}
\]
In particular, any row annihilating \(E_7\) and zero at \(t\)
is zero at **all** original zero-seed coordinates, independently
of repeated abscissae.

There is also the following forward consequence, though the
rank-one scalar exit does not need it. An actual \(f\in F_7\)
pairs to zero with all \(E_8\) under \(b^T(f\odot-)\), since the
product is pure through grade \(7+8=15\).
In particular \(f_t=0\). Equation (2) gives \(b_i f_i=0\)
at each original zero-seed row. No grade-five mask, profile
pooling, or additional forward order condition is used.

## 3. The improved reverse port

Throughout \(\int\) denotes formal primitive evaluation over \(K\)
with the paid integers in the denominators. For \(\deg R\le1\),
consider the row
\[
                \rho=N(R(y)V)-b\,J(YR(Y)Q(Y))(y),
                \qquad J(P)(a)=\int_0^a P(Y)\,dY .
\]
Write \(U=YRQ\) and \(L=RP\). The actual reverse primitive
discrepancy \(N(bU(y))-bJ(U)(y)\) lies in \(L_{\deg U}\)
of the reflected flag, with \(\deg U\le7\); it therefore
annihilates \(E_7\) at size \(7+7+2=16\).
The other term \(N(d\,L(y))\) transferred to a true \(E_7\)
input uses one actual \(A\) advance and a scalar multiplier of
degree \(\le5\). It pairs against \(d\) at grade \(\le13\),
again paid at size sixteen. Thus \(\rho\in E_7^\perp\).
It is zero at \(t\), where the original transpose row is zero
by strictness and \(y_t=0\). Equation (2) shows that the
improved port is exact at every zero-seed physical site.

Let \(a\) be the reflected clock of the physically latest
true contrast row. At that row \(N(R(y)V)\) vanishes by strictness.
At the physically latest true contrast row with a different
clock \(b\), every later nonzero \(V\) has clock \(a\); the
original multiplier \(Y-a\) kills every later read, including
any repeated physical copy. All these rows have nonzero weight.
Consequently the true stops are
\[
 \int_0^aYQ(Y)\,dY=0,\qquad
 \int_0^aY^2Q(Y)\,dY=0,\qquad
 \int_0^bY(Y-a)Q(Y)\,dY=0 .                                    \tag{3}
\]
Here and in the proof below chronological order is physical,
never a comparison of elements of \(K\).

## 4. Dead origin and the fixed grid

For \(v=e_i-\lambda_i e_t\in E_7\), let \(B\) be its actual
scalar polynomial model (in the forward clock \(c\)), of degree
at most seven. The pure part at the original origin is zero,
so \(B(0)=v_o\). The nine original probes through powers \(0\)
to \(8\) give
\[
              \int_0^1 X^k B(X)\,dX=b_i c_i^k-\lambda_i b_t
                      \quad(0\le k\le8).                       \tag{4}
\]
The largest ordinary size is \(7+8+1=16\). If \(d_o=b_o=0\),
use \(i=o\) and subtract successive equations to get all eight
\((1-X)\)-weighted tests on \(B\). By the literal reflection
\(X\mapsto1-X\), these are equivalent to the invertible
eight-dimensional \(X\)-weighted Cauchy system (denominators
\(i+j+2\), \(0\le i,j\le7\)). It forces \(B=0\), whereas
\(B(0)=1\). Thus the physical origin is not both zero-seed
and weight-zero. If the origin is not a contrast, \(Q(1)=0\):
when \(d_o\ne0\) use the pure original \(w_o=0\) and its first
fit; otherwise \(b_o\ne0\) and \(V_o=b_oQ(1)=0\).

Next let \(i\ne o\) be any original row with
\(d_i=0,\ b_i\ne0,\ c_i\ne1\). Then \(B(0)=0\) in (4), so
\(B=XM\) with \(\deg M\le6\). It is nonzero: otherwise the
first two tests give \(b_i(1-c_i)=0\). Multiply the probe
polynomials by \((1-X)(X-c_i)\), which kills both original
physical terms in (4). The resulting equations are
\[
       \int_0^1 X(1-X)(X-c_i)M(X)X^k\,dX=0\quad(0\le k\le6).
\]
The beta Gram on degrees \(0,\ldots,6\) is invertible in every
paid field, and the fixed monic polynomial with those seven
beta moments is
\[
 D(X)=\frac{(2X-1)
 (715X^6-2145X^5+2431X^4-1287X^3+319X^2-33X+1)}{1430}.
\]
Both assertions are checked by the rational replay, which
also checks that the determinant is a paid unit. Thus the
nonzero polynomial \((X-c_i)M\), of degree at most seven,
is proportional to \(D\). In particular \(D(c_i)=0\).
The identity \(D(1-X)=-D(X)\) gives \(D(y_i)=0\).
The nine roots of \(H(X)=X(X-1)D(X)\) are simple in any
paid characteristic, by the same replay. In particular no
nonorigin contrast has \(y_i=1\).

## 5. Exact fixed quadrature and the earned scalar shape

Allow a splitting field of \(H\) for just the scalar proof.
For each of its nine distinct roots \(x\), let \(\omega_x\)
be the ordinary integral of its degree-eight cardinal
polynomial. Since \(H\) is \(-X(1-X)D\), its first seven
ordinary moments are zero. Division by the monic \(H\)
therefore proves
\[
           \int_0^1 B(X)\,dX=\sum_{H(x)=0}\omega_x B(x)
                      \qquad(\deg B\le15).                    \tag{5}
\]
All nine weights are nonzero in every paid field: the
polynomial \(W(T)=\int_0^1(H(X)-H(T))/(X-T)\,dX\) satisfies
\(\omega_x=W(x)/H'(x)\), and the replay gives
\[
 \operatorname{Res}(H,W)=
       \bigl(2^{29}3^{18}5^8 7^7 11^7 13^5\bigr)^{-1}.
\]
Its denominator, as well as the coefficient denominators
and the nonzero discriminant of \(H\), are paid units.
All arithmetic is over \(\mathbf Z[1/16!]\); it is not a
positivity argument.

Let \(M_V\) be the set of **distinct numerical** contrast labels
and \(Z(X)=\prod_{\gamma\in M_V}(X-\gamma)\). It has cardinal
\(v=3\) or \(4\). The true contrast vanishes after multiplication
by \(Z\) at every physical site, not just after summing pools.
The original moment law with \(\deg(ZX^j)\le9\) gives
\[
                         \int_0^1 X Q(X) Z(X)X^j\,dX=0
                                   \quad(0\le j\le5).
\]
The two separate costs are \(\deg Q+9+2\le16\) and
\(\deg P+9+3\le16\). Apply (5): the term at zero is killed
by \(X\), and the unit term by \(Z(1)=0\) or \(Q(1)=0\)
from §4. Each occupied internal contrast clock is killed
by \(Z\). There are at most five remaining internal roots,
so the six tests isolate each of them. At each missed
root all of \(\omega_x,x,Z(x)\) are nonzero. Hence \(Q(x)=0\)
at every missed internal root, including roots not in the
original tableau's coefficient field. If \(1\notin M_V\),
\(Q\) also vanishes at 1.

In both origin cases, the resulting nodal factor of \(Q\)
has degree \(8-v\). Thus for \(v=3\) it fixes \(Q\) up
to a nonzero constant; for \(v=4\) it leaves one linear
factor (allowing a nonzero constant). Equations (3) are
genuine original stops for this fixed finite scalar family.
No inference about the support of a grade-five compensating
column is required, and \(h=5\) is included.

Run the exact grid checks with python-flint:

    python3 replay.py
