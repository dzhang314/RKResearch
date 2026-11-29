# Exact weighted fibre detector and earlier endpoint pair for all-live ERK12 equality

**Scope.** A strict real eighteen-stage tableau satisfying ordinary rooted
order at least twelve and having every \(b_i\ne0\) is still only
hypothetical. This packet rules out the small-effective-head regime for
two of its three invariant-core sizes and excludes \(r=2,f_4=3\)
independently of effective-head size. It also proves a literal
grade-five endpoint pair, \(b_1=b_{18}=1/42\), and \(A_{18,1}=0\).
No zero-weight exclusion or unconditional nineteenth-stage floor follows.

Use the exact real flags of the
[rank-sixteen restriction](../erk12-eighteen-rank-fifteen-exit/README.md).
In particular \(B\) is nonsingular,
\(c_1=0,c_{18}=1\), and both literal endpoint axes belong to \(E_6\).
The true pure spaces and full annihilator are
\[
 F_5=U+wP_{r-1}(c),\qquad F_6=U+wP_r(c),\qquad
 \operatorname{Ann}(E_6)=BF_5,\qquad r=5-\dim U\in\{2,3,4\}.
\]
Here \(P_j\) means degree at most \(j\), and \(U\) is \(C\)-invariant.
Choose \(w\) in a genuine diagonal complement to \(U\).
A clock is effective when the head has nonzero class at that
clock modulo its local core; with this gauge \(w\) has support
only at the effective clocks. This is not a quadrature weight
condition. Denote their number by \(N\), initially at least \(r+1\).

## 1. Exact pooled square detector

The first and second head moments are genuinely paid:
\[
           b C^k w=0\quad(0\le k\le r+5),\qquad
           b C^k(w^2)=0\quad(0\le k\le 2r-1).                    \tag{1}
\]
For the first test put up to \(r-1\) clock factors into the
actual \(F_5\) head and the remaining at most six into the
scalar test. For the second, distribute up to \(2r-2\)
among two true \(F_5\) head factors and use at most one extra
clock factor, so the full cost is at most eleven. Ordinary
Vandermonde says that if \(N\le r+6\), each effective fibre
has zero pooled first head moment.

In fact on any effective fibre of clock \(\xi\), if
\(M_1(\xi)=\sum_{c_i=\xi}b_i w_i=0\), then
\(M_2(\xi)=\sum_{c_i=\xi}b_i w_i^2\ne0\).
Let \(U_\xi\) denote the localized core, \(u=\dim U_\xi\),
and \(m\) the number of actual physical rows at that fibre.
Every \(\operatorname{Ann}(E_6)\) row supported there is in
\(B U_\xi\): a nonzero head polynomial of degree at most
\(r-1\) cannot vanish on \(N-1\ge r\) other effective
labels. Exact local duality gives
\[
 m=\dim(U_\xi+Kw_\xi+K1_\xi)+u\le 2u+2 .
\]
The \(u+1\) dimensional space \(V=U_\xi+Kw_\xi\)
would be totally isotropic for the nondegenerate ordinary
diagonal pairing on this fibre if \(M_2=0\).
Indeed \(U_\xi U_\xi\) and \(U_\xi w\) are paid products
of genuine grade-five pures; their numerical supports
are already local. Also \(1_\xi\in V^\perp\) by \(bu=0\)
for localized \(u\) and \(M_1=0\).
Isotropy would force \(m\ge2u+2\), hence equality and
\(V=V^\perp\). This would put \(1_\xi\in V\), contradicting
\(\dim(U_\xi+Kw_\xi+K1_\xi)=u+2\).
No sign assumption on any \(b_i\) or \(\xi\) is used.
It follows from (1) and Vandermonde on the square moments
that \(N\ge2r+1\) when \(N\le r+6\).
For \(r\le4\) this lower bound also holds trivially
when \(N>r+6\). In particular \(N\ge r+2\) in all cases.

## 2. An actual earlier endpoint pair and its two primitive rows

Normalize the shifted ordinary Legendre polynomial \(L_6\) by
\(L_6(0)=L_6(1)=1\), and write
\[
 D=L'_6/42=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
By the actual ordinary endpoint moment equations the
model of \(e_1\in E_6\) is \(H_L=-(1-X)D\), and the
model of \(e_{18}\) is \(H_R=XD\). For example the first
vanishes at \(1\) and equals \(1\) at \(0\), and testing
against the first five positive powers gives the fixed
orthogonality of \(D\) for \(X(1-X)\,dX\); the other
profile is the reflected version. Thus with \(u_L,u_R\in U\),
\[
 e_1=H_L(c)+u_L+wQ_L(c),\qquad
 e_{18}=H_R(c)+u_R+wQ_R(c),\qquad \deg Q_L,\deg Q_R\le r.
\]
The actual zero \((I-C)e_{18}+Ce_1=0\) has cancellation
of its scalar parts. Modulo \(U\) it implies
\((1-X)Q_R+XQ_L=0\) polynomially, since the degree is
at most \(r+1\) and there are \(N\ge r+2\) distinct
effective labels. Hence \(Q_R=Xq,\ Q_L=-(1-X)q\)
with \(\deg q\le r-1\). Therefore the **literal**
\[
                 T=e_{18}-e_1=D(c)+(u_R-u_L)+wq(c)
\]
is actually through grade five with scalar model \(D\).
In particular the grade-six lifts of the endpoint axes
have given a strictly earlier pair, not just a degree-five
model on a grade-six input.

The true grade-ten and grade-eleven tests of \(T^2,CT^2\)
yield
\[
 b_1+b_{18}=\int_0^1D^2=1/21,\qquad
 b_{18}=\int_0^1 X D^2=1/42.
\]
Also \(bT=\int D=0\). Since \(Ae_{18}=0\), ordinary
pair testing on \(T\cdot AT\) costs eleven and gives
\[
              -b_{18}A_{18,1}=\int_0^1 D\,JD
                         =\tfrac12(\int D)^2=0 .
\]
Thus \(b_1=b_{18}=1/42\) and \(A_{18,1}=0\).
The physical first column \(Ae_1\) is an actual
grade-six pair with scalar model \(-JD=(1-L_6)/42\).

In this same actual model the weighted pullback of the
physical last row also lies in \(E_6\).
Let \(A^\dagger=B^{-1}A^{\mathsf T}B\). The vector
\(A^\dagger T=A^\dagger e_{18}\) is orthogonal to \(BF_5\):
for a grade-five pure \(u\), transfer the test to \(T\)
against \(Au\in F_6\), which is genuinely paid. Thus
\(A^\dagger e_{18}\in E_6\). Its physical origin
read vanishes because \(A_{18,1}=0\), and its first
six moment tests, against \(c^k\) for \(0\le k\le5\),
are \(\int D\ J(X^k)=\int (-JD)X^k\).
These identify its original model \(-JD\) uniquely by the
fixed anchored Gram, so \(Ae_1-A^\dagger e_{18}\in F_6\).
No claim that the full weighted reverse is ordinary
order twelve is used for this transfer.

The exact integer arithmetic for the three normalized
moments of \(D\), and its coefficients as \(L_6'/42\),
is checked independently by the accompanying Python and
four stock Lean runs. The tableau argument is written.

## 3. Eliminate small effective head counts for \(r=3,4\)

If \(N\le r+6\), (1) gives \(M_1(\xi)=0\) at every
effective label and the local detector gives \(M_2(\xi)\ne0\).
Pair each actual endpoint representation locally with
\(b_i w_i\). Since the rooted pure \(w\) is zero at the
actual endpoints, and \(U_\xi w_\xi\) is already a
paid actual product, it follows that
\[
                    Q_L(\xi)=Q_R(\xi)=0
\]
at every effective \(\xi\). There are more than \(r\)
such marks, hence \(Q_L=Q_R=0\) identically.
The same local pairing with \(b_i\) alone shows that
outside the endpoints all nonzero pooled ordinary
weights occur at roots of \(D\), and their endpoint
pools are the same as the physical marker weights.
In the reals these are exactly the seven Lobatto
scored labels, all with positive pools. At any root
\(\xi\) of \(D\) the polynomial
\(X(1-X)(D/(X-\xi))^2\) has degree ten and strictly
positive integral, giving a positive pool there.
The five derivative roots are simple and in \((0,1)\),
e.g. by the ordinary Legendre zero theorem.

At any effective nonendpoint fibre with \(D(\xi)\ne0\),
the endpoint relation with zero head coefficient puts
its whole indicator into \(U\). At clock zero, respectively
one, if the head is effective, the **indicator of all
same-clock peers other than the physical endpoint marker**
belongs to \(U\) from the normalized model of that
marker. It is nonzero because \(w\) is zero at the marker
and is effective there. In both cases an effective label
outside the five interior roots uses a distinct nonzero
direction of \(U\). Thus \(N\le 5+\dim U=10-r\).
For \(r=4\) this contradicts \(N\ge2r+1\).

For \(r=3\), \(N=7\), all five interior roots are
effective, and exactly two other effective labels
exhaust the two core directions. The actual \(U\) is
the span of those two whole-fibre or whole-peer
indicators. The three paid shifts of \(d\) put it in
\(U\), so at least one of these two indicators supports
a genuine dirty value. If \(d\) uses both labels, each
indicator is available through actual grade three
from \(d,Cd\); then \(F_3\) is invariant and the Hermite
gain forces \(f_4=4\).
For \(f_4=4\) we have \(F_4=U+wP_1\), so \(w^2\)
is actual grade eight. Any active indicator from \(d,Cd\)
(or the single normalized \(d\)) gives the paid identity
\(b(s w^2)=0\), but this is exactly \(M_2\ne0\) on that
effective fibre (the marker, if present, has \(w=0\)).

The other possibility has \(f_4=3\) and one dirty clock.
Normalize the actual dirty indicator to \(s\) and let
\(v=As\). This genuinely cubic \(v\) escapes \(U\),
since otherwise \(F_3=\langle s,v\rangle=U\) would
be invariant and force \(f_4\ge4\). Its projected head
coefficient has degree at most \(r-3=0\) and is nonzero.
The genuine grade-two row \(Bs\) kills \(E_9\); hence
\(B(sv)\) kills \(E_6\) and is localized, so \(sv\in U\).
On the dirty support it is proportional to \(s\) and
zero by physical row 2. Consequently \(v\) is zero
on that entire support and its constant head coefficient
makes \(w\) proportional to \(s\) there. At a possible
excluded endpoint marker \(w=0\) as well. This contradicts
effectiveness of that label. Thus in \(r=3,4\) only
\(N\ge r+7\) can remain.

## 4. Eliminate \(r=2,f_4=3\) for every head size

The two paid shifts of \(F_3\) put \(F_3\subset U\).
As \(f_3=2\), \(F_4=F_3+CF_3=U\) (if \(F_3\)
were invariant the outgoing degree-three Hermite gain
would contradict \(f_4=3\)). We show \(U\) is a literal
three-mask algebra without any high-grade leakage
comparison.

If \(d\) has at least two dirty labels, \(F_3=dP_1\);
noninvariance then needs at least three labels. There
are exactly three because \(d\in U\), a three-dimensional
diagonal invariant space. Its \(F_4=dP_2\) contains the
genuine \(d^2\); hence \(d\) is uniform on its nonzero
support at each of the three labels. Its three
localized components give the indicator basis of \(U\).

If \(d\) has just one dirty clock, let \(v=Ad\);
\(F_3=\langle d,v\rangle\) and \(U=F_3+CF_3\).
It occupies at most three labels. With three labels
each local core is one-dimensional. At the dirty
label \(v\) is proportional to \(d\); physical row 2
has \(v_2=0,d_2\ne0\), so \(v\) is entirely absent
from that fibre. Then \(d^2,dv,v^2\) each have
support on at most two labels. The same support
bound holds immediately if \(U\) occupied at most
two labels to begin with.
These products are genuinely through grade six
and their projected head has degree at most two.
Such a head cannot be supported on only two labels
out of \(N\ge5\). Thus the products are in \(U\).
The local projections of \(d,v\) span each local
core, because \(U=F_3+CF_3\), and localization of
the three product identities shows that each local
core is closed under pointwise product. Their direct
sum \(U\) is thus a coordinatewise algebra. By
finite interpolation in its distinct coordinate
profiles it is the span of three disjoint
indicators (each on one clock by \(C\)-invariance).

Off the three masks, the true quadratic, cubic and
quartic primitive discrepancies all vanish since
they lie in \(U=F_4\). Their three mask tap sums
annihilate \(F_3\) because \(A F_3\subset U\), so
lie in one common line. The earliest nonzero
off-mask label calibrates the three primitive
moments of that line; at any first different
nonzero off-mask label the three equations give
\(x^2(x-u_0)^2=0\), as in the
[earlier three-mask exit](../erk12-eighteen-unaligned-backward/README.md#4-a-three-dimensional-core).
There are therefore at most five physical labels,
contrary to the ordinary scalar Gram.
This proof does not require any exact \(E_7\) rank.

The remaining all-live possibilities include \(r=2,f_4=4\)
and \(r=3,4\) with at least \(r+7\) effective head
labels. The column and endpoint computations above also
hold there. The arithmetic certificate does not rule
out any additional such case by itself.
