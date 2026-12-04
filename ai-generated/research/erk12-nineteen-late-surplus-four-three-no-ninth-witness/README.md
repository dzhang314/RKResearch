# The actual honest proper-failure witness is always stage 10 or 11

**Theorem.** In the real width-nineteen ordinary ERK12 aligned,
late-surplus, full-spread, one-clock-escape four/three chart, the
pure-six-zero original witness at the proper fixed failure
different from the doubled clock must be **physical 10 or 11**.
The previous real lower bound of 9 when \(c_6=c_7\) is strict.
Both possibilities for the repeated early clocks and both
stationarity alternatives are included. This does not exclude
all nineteen-stage tableaux.

Only the hypothetical \(e=9\) needs proof. By the
[physical placement and early nonmodel donor](../erk12-nineteen-late-surplus-four-three-early-donor-moment-curve/README.md)
we then have \(c_6=c_7\). Exactly one of the pairs \(4,5\) and
\(6,7\) has the doubled forward abscissa \(\beta\), with two
distinct amplitudes. The other contains the indispensable silent
nonmodel donor and one scored model peer, again at distinct
amplitudes. The three slots 3,8,10 are scored at distinct new
model clocks, as is 11. Only 4,5 or 6,7 occupy the early doubled
abscissa, so 8 and 10 also differ from it.

## Eliminate the unknown clock using the single source at 8

Write \(\epsilon\ne\beta\) for the other fixed forward failure,
\(\rho\) for the cubic of leading coefficient \(-1\) on the other
three fixed interiors, \(s=c_3,\ E=\epsilon/s,\ S=c_6/s\).
Normalize the abscissae by \(x=c/s,\ A_0=A/s\) and the cubic
by \(V=w/\rho(s),\ P(X)=\rho(sX)/\rho(s)\). Put
\(H=X^2(2-X)\), \(W=A_0((x-1)V)\), and
\[
 W_0=-X^3(3X^2-15X+20)/12,\qquad W_1=(14-3X^2-3X)/12 .
\]
At each nondirty site through 7,
\(W_i=W_0(x_i)+W_1(x_i)V_i\): the first unmatched driving
donor cannot be earlier than 7 by the
[actual two-tap theorem](../erk12-nineteen-nonneutral-four-three-pure-six-zero-path/README.md).
The numerical pair clocks \(2,S\) are distinct from one another
and from \(0,1\). Put \(b=\beta/s,\ a=\{2,S\}\setminus\{b\}\),
reading \(a\) as the other member of this two-element set.
The first of the following choices is parameterized by \(S\),
the second by \(E\):
\[
 \begin{array}{c|c|c}
   &b&a\\ \hline
   c_4=\beta &2,\ s=\beta/2 & S\\
   c_6=\beta &S=(\beta/\epsilon)E,\ s=\epsilon/E&2.
 \end{array}
\]

Take \(G(X)=X(X-2)(X-S)\). For \(f=1,X,X^2\) the genuine
grade-at-most-five inputs
\[
             G(x)f(x)-(x-2)(x-S)V+\gamma_f d_f
\]
all vanish through physical 7: the first stage has \(x=V=0\),
the dirty correction cancels 2, at 3 we have \(x=V=f(1)=1\),
and the two repeated clocks kill both factors. Their scalar
models are \(Gf\). A fourth input is the genuine degree-five
discrepancy \(W-W_0(x)-W_1(x)V+\gamma_4 d_f\), also zero
through 7, with scalar model \(-W_0\). On every individual
model row \(W=VL(x)\) for one common quadratic \(L\):
\(F_5=\langle d_f,u_*\rangle+V\mathcal P_2(x)\) and the
[compensated invariant theorem](../erk12-nineteen-late-surplus-four-three-stationary-literal-compensation/README.md)
sets the full true invariant read to zero. Consequently
\(L(1)=0,\ L(a)=W_1(a)+W_0(a)/P(a)\).

At the honest ninth stage, the four primitives can use only
source 8. Put \(y=x_8\) and \(A_*=(A_0)_{98}\).
At this new model clock \(y\notin\{1,2,S\}\), \(P(y)\ne0\).
Let \(n=\int_0^E G,\ m_0=\int_0^E (X-1)G,\ m_1=\int_0^E X(X-1)G\).
Taking the first three input equations and their differences gives
\[
 \begin{aligned}
 m_0&=A_*(y-2)(y-S)y(y-1),& m_1&=ym_0,\\
 n&=A_*(y-2)(y-S)(y-P(y)).
 \end{aligned}                                                     \tag{1}
\]
These equations precede any division by an actual clock or unknown
tap. Write \(\rho(X)=\sum_{i=0}^3r_iX^i\), and define
\[
 \begin{gathered}
 l_j=E^2/(j+4)-(2+S)E/(j+3)+2S/(j+2),\quad j=0,1,2,\\
 B=El_1-l_0,\quad K=El_2-l_1,\quad d_s=E^3\rho(\epsilon/E).
 \end{gathered}
\]
In the second placement divide **all three** \(l_j\) by \(E\);
thus they are the affine polynomials
\(E/(j+4)-(2+(\beta/\epsilon)E)/(j+3)+2(\beta/\epsilon)/(j+2)\).
This common nonzero rescaling does not change the ratios below.
The integrals of \(X^jG\) are \(E^{j+2}l_j\) before that rescaling.
It follows that \(m_0=E^2B,\ m_1=E^3K,\ n=E^2 l_0\), with
a common additional \(E\) on the right in the second placement.
A nonzero resultant of \(B,K\) is verified for every fixed pair.
Thus \(m_0=0\) is impossible by (1); \(y=EK/B\) and
\(A_*=m_0/[(y-2)(y-S)y(y-1)]\).

After eliminating \(A_*\), the last equation is
\(l_0y(y-1)=B(y-P(y))\). The factor \(y-1\) cancels because
\(P(1)=1,\ y\ne1\). An explicit polynomial necessary for the
remaining parameter is
\[
 R=d_s l_2K-(r_2\epsilon^2+r_1\epsilon E+r_0E^2)K^2
                      -(r_1\epsilon+r_0E)KB-r_0 B^2 .             \tag{2}
\]
For an optional check before the cancellation, its product with
\(EK-B\) equals
\(d_s K(l_0 l_2-l_1^2)+\sum_{i=0}^3r_i(\epsilon K)^i B^{3-i}\).
The degree of this product is at most three in \(S\) in the first
placement and seven in \(E\) in the second; the cancelled factor
has degree one and three respectively, with nonzero leading terms
on every fixed pair. Equation (2) therefore leaves just a quadratic
or quartic. The exact check includes both leading coefficients, so
a missing high-degree specialization is not discarded.

## Determine the four actual primitives and test the next model row

Let \(I_F(X)=\int_0^X F(z)\,dz\).
The fourth input equality at 9 fixes
\[
         L(y)=W_1(y)+[\,W_0(y)+I_{-W_0}(E)/A_*\,]/P(y).
\]
Together with \(L(1),L(a)\), this determines the entire quadratic
and hence \(L(b)\). Define \(q_b=(L(b)-W_1(b))/W_0(b)\).
The denominator cannot vanish at a nonzero real \(b\) because
\(3X^2-15X+20\) has negative discriminant; its algebraic inverses
are checked on the whole finite certificate as well.

For each \(F\in\{G,XG,X^2G,-W_0\}\), the actual primitive at any
model stage has form \(I_F(x)+P(x)D_F(x)\) for a cubic-or-lower
\(D_F\). More precisely its discrepancy off a dirty row is
\(V D_F(x)+(W-VL(x))\,l_F(x)\) with \(l_F\) affine, by the true
sixth-grade space. At the two \(\beta\)-peers, both prior to eight,
the primitive is zero by strictness. On both peers
\(W-VL=W_0(b)+(W_1(b)-L(b))V\). Since the two amplitudes
are different, the constant and \(V\)-coefficients vanish
separately, giving \(D_F(b)=-q_b I_F(b)\). At the
three model rows of abscissae \(1,a,y\), the primitive is also
zero, including at 8 since its predecessors are all zero.
Thus \(D_F\) is the cubic interpolating these four values:
\[
   D_F(1)=-I_F(1),\quad D_F(a)=-I_F(a)/P(a),\quad
   D_F(y)=-I_F(y)/P(y),\quad D_F(b)=-q_b I_F(b).
\]
The following genuine model polynomial has degree at most three:
\[
       Y_F(X)=\frac{I_F(X)+P(X)D_F(X)}{(X-1)(X-a)(X-y)} .
\]
The division is exact because all three numerator values vanish.

At physical 10, another new model clock \(X=x_{10}\), the only
potential input sources are 8 and the honest stage 9.
The four input values at 8 are proportional to the column
\(I=(I_F(E))_F\) by (1) and the fourth equality, and the honest
values at 9 are the scalar column \(N=(F(E))_F\). Hence
\(Y(X)=(Y_F(X))_F\in\operatorname{span}\{I,N\}\).
Write \(H_{ijk}(X)=\det[Y,I,N]_{ijk}\) for its three-row
minors (indices 0--3). The replay proves that the two cubic-or-lower
polynomials \(H_{012}\) and \(H_{013}+H_{023}+H_{123}\) have
nonzero homogeneous resultant at every root of (2). This contradiction
rules out position 9; the previously established placement gives 10 or 11.

## Arithmetic and exceptional cases

There are 20 ordered distinct choices of \(\beta,\epsilon\) among
the five interior roots, and degree \(2+4\) per pair: at most
120 candidate parameter choices counted with multiplicity, not
120 tableaux. The check first works in the rank-20 fixed-pair
algebra by reduction at a split good prime. It then uses the
**entire** quadratic or quartic algebra for each placement, without
a sign filter or discarding any numerically undesirable or repeated
root. It checks the resultant of \(B,K\), the leading coefficient
and degree of the cancelled factor and (2), every denominator in
the clock/tap recovery and interpolation, and the multiplication
norm of the homogeneous row-10 resultant. The two split primes
1021 and 2237 independently give nonzero certificates across the
same 120-dimensional characteristic-zero parameter algebra.
The fixed-pair finite-free norm argument from the
[earlier proof](../erk12-nineteen-late-surplus-four-three-other-failure-honest/README.md)
applies first to the fixed roots and then to the monic normalization
of (2). In particular a prime zero of an unapproved divisor is
never skipped, there is no assumption that the residue algebras are
fields, and the clock \(x_{10}\) is never guessed or reduced to a
prime coordinate. This is written mathematics with exact arithmetic,
not an end-to-end Lean theorem.
