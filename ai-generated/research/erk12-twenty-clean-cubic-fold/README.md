# An additional three-way donor fusion fails for the clean cubic reverse bank

This excludes one structurally different route from the exact real
[21-stage ERK12 method](../erk12-twenty-one-real/README.md) to width 20.
Instead of deleting a decoder direction, keep a six-row reverse bank
with an exact cubic decoder and try to fuse its final positive donor,
its opposite signed copy, and its scalar twin. This is a scoped
exclusion; it is not a general 21-stage lower bound.

## Precise chart

Retain the 21-stage witness's nine-row forward tableau and quartic
decoder. Use eight distinct live scalar clocks including 0 and 1,
exact through degree eleven; weights may be signed, and the other
clocks may be exterior. Neither scalar endpoint transmits
innovations. Use the prescribed signed-transpose attachment and
causal scalar innovation corrections, as in the 21-stage proof.

Replace the old reverse bank by six strict rows in chronological
order, with clocks \(0,a,b,e,f,r\), where \(a\ne0\) and
\(0,e,f,r\) are distinct. The four rows at indices \(0,3,4,5\)
are truthful for all words of length at most three in clock
multiplication \(Y\) and primitive \(L\). The decoder \(D_R\) is
literal cubic interpolation through these four actual coordinates.
There is no hypothesis of ordinary RK4 at the first four rows.
The two nominally rough clocks may repeat if the stated rows and
fusions still exist.

Continue to use pairs of old reverse donor copies with identical
incoming rows and opposite nonzero signed masses. In addition to
the ordinary negative-copy fusion, stipulate a direct three-way
normalized-column fusion of the last positive and negative
donors with the scalar stage at reverse clock \(r\).
Since no old row reads the last donor, exact fusion here means
the three reverse columns of every scalar receiver coincide
after dividing by the respective signed masses. In particular, the
two last-donor coefficients have sum zero, receiver by receiver.
The last donor's decoder column is a nonzero multiple of
\[
J(Y)=Y(Y-e)(Y-f).
\]
The effective total coefficient of its two actual equal observations
in receiver \(i\) is \(I_{y_i}D_Re_5-\sum_{j<i}\Gamma_{ij}
(D_Re_5)(y_j)\), with \(y_i=1-x_i\) and \(I_y p=\int_0^y p\).
Therefore the proposed fusion forces the **sitewise** identities
\[
I_{y_i}J=\sum_{j<i}\Gamma_{ij}J(y_j).
\tag{1}
\]
The proof uses this necessary consequence, not a rank certificate
assuming arbitrary alternative row quotients have the same alignment.

## The original high-source tests plus the new fusion fill five modes

Set \(z=2X-1\),
\(h_0=X(X-1)z\), \(h_1=X(X-1)z^3\), and \(K_*=4X(1-X)\).
In the actual nine-row forward bank, the size-six discrepancies span
\(\langle h_0,h_1\rangle\); including nonunary size seven gives
\(U=h_0\mathbb R[X]_{\le3}\).
For each size-six discrepancy \(h\), its unary parent's discrepancy
is \(I_{1/2}h\,K_*\) modulo \(U\). These are the unchanged exact
forward identities of the 21-stage witness.

Let \(V\) be the span of the actual length-four old reverse decoder
discrepancies \(\sigma=w-D_RW_\mathrm{old}\), where \(w\) is the
nominal polynomial. This need not be the old two-dimensional space.
The scalar value of \(W\) is still honest and the scalar primitive
defect is
\[
\delta_i(\sigma)=-I_{y_i}\sigma+\sum_{j<i}\Gamma_{ij}\sigma(y_j).
\]
The genuine size-six and nonunary size-seven source tests in these
contexts require \(\langle\lambda U,\delta(\sigma)\rangle=0\).
Indeed, move the unique high source along its true ancestral path
under the signed weighted transpose. All ancestor sources have a
shorter context and vanish by honest lower reads and degree-eleven
Fubini. A nonunary size-seven source has no internal size-six
source. In the size-six length-five context whose first operation
at that source is a clock, an added leaf prevents an interfering
unary size-seven parent. Thus, for \(h=h_0,h_1\), the effective
row
\[
 C_{h,j}=\sum_i\lambda_i h(x_i)\Gamma_{ij},\qquad
 \mathcal{E}_h(p)=\sum_j C_{h,j}p(y_j)-\sum_i\lambda_i h(x_i)I_{y_i}p
\]
kills \(V\) and the discrepancies of the length-five clock-prefixed
words. Literal interpolation on \(0,e,f,r\) identifies the latter
with \((1-Y)\sigma\) modulo the bush discrepancy
\[
N(Y)=Y(Y-e)(Y-f)(Y-r)\in V.
\]
Indeed the difference between multiplying a cubic decoder by \(1-Y\)
and interpolating that product is a multiple of \(N\). It follows
that \(\mathcal{E}_h\) kills \(V+YV\). It kills \(J\) by (1).

There is a polynomial (pin Vcap Ymathbb R[Y]_{le2}) nonzero at
both \(e\) and \(f\). Here is a proof using only the actual rows. For
the old matrix \(R\) and clock vector \(c\), put
\(d=Rc-c^2/2\) componentwise. Both \(cd\) and \(Rd\) are actual
linear combinations of length-three words of zero nominal value,
and vanish at the four truthful rows. At the first rough row
\(d_1=-a^2/2\ne0\), so \((cd)_1\ne0\) but \((Rd)_1=0\).
The tap \(R_{21}\ne0\): otherwise all donor entries of \(d\) before
row 3 would equal \(-c_i^2/2\), so \(Rd\) at row 3 would equal
\(-e^3/6\), contrary to truth there. Thus \((Rd)_2=R_{21}d_1\ne0\).
These two word differences span the two rough coordinates. Applying
one primitive yields two cubic polynomials in \(V\) whose values
at the truthful rows are minus their actual input taps on those
rough coordinates. At least one is nonzero at \(e\), since the
row there pays \(Rc=e^2/2\) and has no earlier nonzero clean node.
If either tap is nonzero at \(f\), the same argument applies there.
Otherwise that row uses only the origin and \(e\). The clock moments
\(Rc=f^2/2\), \(Rc^2=f^3/3\) then force \(e=2f/3\), so the defect
in the length-four difference \(L(Y^3)-Y^4/4\) is nonzero at \(f\):
its actual value there is \(f^2e^2/2-f^4/4=-f^4/36\).
This also yields a degree-at-most-three discrepancy in \(V\).
Take a real combination nonzero at both \(e,f\).

The three polynomials \(J,N,YN\) span all multiples of \(J\) of
degree at most five. Modulo that subspace in
\(Y\mathbb R[Y]_{\le4}\), the quotient is evaluation at \(e,f\).
The classes of \(p,Yp\) are independent, since \(e\ne f\) and
\(p(e)p(f)\ne0\). Hence
\[
\mathcal{E}_h=0\quad\text{on all of }Y\mathbb R[Y]_{\le4}.
\tag{2}
\]

## Coupled unary tests force all interior fourth-word defects to vanish

An eight-node degree-eleven rule with both endpoints and live
masses has no center node, as in the
[eight-site obstruction](../erk12-twenty-eight-site-five-reverse-exit/README.md).
Briefly, if its centered nodal polynomial contains
\((z^2-1)z\), orthogonality through degree three forces it to
be a linear factor times the monic seven-node Lobatto polynomial,
by separating the even and odd moment constraints. The uniqueness
of the degree-seven Lagrange masses then gives zero mass to the
extra site. Thus \(h_0(x_i)\ne0\) on the six interiors. With
\(D(z)=\prod_\mathrm{int}(z-z_i)\), their \(U\)-orthogonality gives
\[
 \delta_i(\sigma)=\frac{A+Bz_i}{\lambda_i h_0(x_i)D'(z_i)}.
\]
Equation (2), degree-eleven Fubini and endpoint nontransmission give
\[
 C_{h,i}=\lambda_i H_h(x_i)+\frac{\theta_h}{y_iD'(z_i)},\qquad
 H_h=I_X h,\quad
 \theta_h=-\lambda_\ell H_h(x_\ell)y_\ell D'(z_\ell)
\]
for the last interior site \(\ell\) in reverse chronology.

The true leading-primitive length-five source is coupled to its
unary size-seven parent. Their sum, after (2) removes the old
primitive discrepancy \(Iw-D_R(LW)\), is
\[
 \sum_i\left(C_{h,i}-\lambda_i H_h(x_i)+
             \lambda_i I_{1/2}h\,K_*(x_i)\right)\delta_i(\sigma)=0.
\tag{3}
\]
In fact the scalar value of \(LW\) is \(Iw+\delta(\sigma)\);
the next primitive therefore picks up \(C_h\delta\), and its
source subtracts \(\lambda H_h\delta\). The unary parent on \(W\)
adds \(\lambda I_{1/2}h\,K_*\delta\) modulo the already paid \(U\).
Endpoint defects are irrelevant here since all coefficients in
(3) vanish there. The old primitive discrepancy vanishes at zero
and has degree at most five, so (2) applies to it as stated.

For these two \(h\)'s one has
\(H_{h_0}=(1-z^2)^2/32\) and
\(H_{h_1}=(1-z^2)^2(2z^2+1)/96\).
Since \(z_\ell\ne0\) and the last mass is live, the two coefficient
pairs \((\theta_h,I_{1/2}h)\) are independent. Thus (3) forces
\(\sum\lambda_i K_*(x_i)\delta_i=0\) and
\(\sum\delta_i/(y_iD'(z_i))=0\).
Using \(K_*/h_0=-4/z\) and the partial fractions of \(1/D\),
the first gives \(A=0\). The second then kills \(B\): the surviving
Gram entry, up to a fixed nonzero factor, is
\[
 \sum_i\frac1{\lambda_i y_i(1-z_i^2)D'(z_i)^2}.
\]
This is the final diagonal entry of the inverse Vandermonde Gram
with diagonal weights \(\lambda_i y_i(1-z_i^2)\).
Its leading five-square minor is positive definite by exact
continuous degree-eleven integration, the full Gram is nonsingular
by the live masses, and the inverse entry is the quotient of these
determinants. This argument neither assumes positive discrete
weights nor restricts the interior clocks to the open interval.
Consequently \(\delta_i(\sigma)=0\) at all six sites for every
\(\sigma\in V\), including \(N\).

## Four forced proportional clocks contradict exact quadrature

Let \(q\) be the first nonendpoint reverse scalar clock. It has
no effective earlier transmitter, so (1) and its zero defect on
\(N=(Y-r)J\) give \(I_qJ=I_q(YJ)=0\).
Solving the two displayed monomial integrals gives
\[
 e+f=6q/5,\qquad ef=3q^2/10.
\]
The second nonendpoint reverse clock \(s\) has only the \(q\)
transmitter. For \((Y-q)J\in\langle J,N\rangle\) that observation
is zero. The necessary primitive vanishes, and its exact formula is
\[
 I_s((Y-q)J)=\frac{s^2(s-q)^2(4s-3q)}{20}.
\]
Since \(s\ne0,q\), it follows that \(s=3q/4\).
All four clocks \(q,3q/4,e,f\) are distinct and nonendpoint since
they belong to the six scalar nonendpoint nodes. Their monic factor
in the eight-node reverse nodal polynomial, after removing the
two endpoints, is
\[
 F(Y)=(Y-q)(Y-3q/4)(Y^2-6qY/5+3q^2/10).
\]
The other two factors have real coefficients \(Y^2+uY+v\).
Degree-eleven quadrature forces
\(\int_0^1 Y(1-Y)F(Y)(Y^2+uY+v)Y^k\,dY=0\) for \(k=0,1,2,3\).
The resulting four-by-three augmented matrix must have rank
at most two. [check.py](check.py) computes its four rational
polynomial minors, all of degree twelve in \(q\), and checks
their monic gcd is 1. No such mesh exists.

Replay: `python3 -B check.py` (SymPy). The eliminant and all displayed
identities used by it are exact. The frozen result excludes only the
stated clean cubic decoder with the prescribed three-way donor fuse.
