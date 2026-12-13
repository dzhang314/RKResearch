# Finite sixth-pole ingress and a unique ninth-clean interposer

**Scope and two separate results.** Use the real ordinary width-twenty
DIRK14 tuple \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), hidden cubic, strict support \(R\),
actual affine \(M_2\) zero at the live signed pole \(\rho\),
and the [moving weighted-origin late-pole chart](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-stage-window/README.md).
The actual ordinarily weighted exterior cleans are the
literal origin \(O\), then proper \(a,t\); the unique
ordinarily weighted pole follows \(t\). Assume \(\Lambda\ne0\),
none of \(a,t,\rho\) numerical one, actual \(A_{aa}\ne0\),
and exactly one ordinarily unweighted pole peer \(i<a\).
Sections 1–2 give finite scalar ingress, and do not
require the implicit clean to be physical row 9.
Section 3 separately proves the original quadrature
determines the unique possible interposer when
\(i=6,o=8,a=9\). None of these statements claims
existence, exclusion of that entire placement, or
finiteness of every tableau entry.

## 1. Finite nominal roles for one earlier pole

Use \(W_\Lambda=H-\Lambda L_7\), where
\(H=(L_6+L_7)/X\) and the leading coefficients of \(H\)
and \(L_7\) are both \(\ell=3432\).
The formal complementary monic sextic is
\[
 S_Z(X)=\frac{L_7(Z)H(X)-H(Z)L_7(X)}
                      {-\ell H(Z)(X-Z)} .
\]
In the polynomial ring the numerator vanishes at \(X=Z\),
so division by \(X-Z\) is exact. The quotient is symmetric
in \(X,Z\) since numerator and divisor are both alternating.
Its degree in \(X\) is six, hence its bidegree is at most
\((6,6)\). Its leading coefficient in \(X\) is
\(-\ell H(Z)\). Thus all sextic coefficients share the
denominator \(H(Z)\) over \(\mathbb Q\), with numerator
degrees at most six.

Over a splitting field take all six roots indexed with
multiplicity. For each of the 15 unordered pairs of
indices omit that pair and let \(P_{ij}\) be the
monic quartic of the other four indices. Put
\[
  F_{ij}(Z)=\int_0^1 Y(Y-1)P_{ij}(ZY)\,dY .
\]
Their product is a symmetric polynomial in the six
indexed roots with coefficients polynomial in \(Z\):
permutations only reorder the pairs, even when some
roots coincide. The total root degree and the \(Z\)
degree in the unspecialized expression are each at
most 60. In elementary symmetric polynomials the
root degree is the weighted degree, with weight \(j\)
for the \(j\)-th elementary coefficient. Thus at
most 60 elementary-coefficient factors occur in
each monomial. It follows that
\[
                       H(Z)^{60}\prod_{i<j}F_{ij}(Z)
\tag{1}
\]
is a rational polynomial of degree at most
\(6\cdot60+60=420\). This expression is a coefficient
identity and remains valid at all specializations
with \(H(Z)\ne0\), without a simple-root assumption.

It is nonzero, with degree exactly 420 in this
normalization. The shared coefficient degree bound
above makes all coefficients of \(S_Z\) bounded as
real \(Z\to+\infty\); hence its six roots are uniformly
bounded by the monic root bound. Every complement is
monic with bounded lower coefficients, so each role
is \(-Z^4/42+O(Z^3)\), uniformly across the 15 indexed
pairs. This is the leading integral of \(Y^5(Y-1)\).
Thus (1) has leading coefficient
\(\ell^{60}(-1/42)^{15}\), which is nonzero.

At a genuine \(a\), \(H(a)\ne0\), \(\Lambda=H(a)/L_7(a)\),
and \(S_a\) is exactly the monic sextic of the other
roots of \(W_\Lambda\); the true \(P\) omits \(t,\rho\).
The original one-earlier grade-six mask
\(C(C-aI)(P(c)-v)\), cleared at \(s\) and at the
one earlier pole by \(z_\rho\), has zero inclusive
\(a\)-prefix (its value at actual \(a\) is zero even
with a nonzero diagonal). Its true grade-seven clean
advance pays \(\int_0^a X(X-a)P(X)\,dX=0\).
Thus \(F_{ij}(a)=0\) after the nonzero factor \(a^3\)
is removed, so \(a\) is a root of (1). There are finitely
many \(a\), and for each at most 30 ordered choices
of actual \(t,\rho\); all corresponding \(P\) are fixed.
No large product was expanded.

## 2. Finite early proper clocks at physical \(i=6\)

For \(i=6\), the [earlier chronology](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-implicit-one-earlier-pole-chronology/README.md)
and the [true first-three identities](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-implicit-sixth-pole-seventh-origin-exclusion/README.md#2-original-omission-laws-and-the-three-earlier-proper-heads)
give three proper live off-pole clocks \(r,e,d\)
before \(i\). In this section retain the original
physical scale for \(r\), writing \(x=e/r,\ y=d/r\).
Put \(L=4x-x^2-1,\ Y=x(x+1)\), so \(y=Y/L\).
The exact scalar cubic read \(S=J[X(X-1)(X-x)]\)
in units of \(r\) is proportional to the true head
on these three original raws. Since the head is
\(P(c)\) there and nonzero, it gives
\[
 \frac{P(rx)}{P(r)}=\frac{x^3(2-x)}{2x-1},\qquad
 \frac{P(ry)}{P(r)}=\frac{y^2[3y^2-4(1+x)y+6x]}{2x-1} .
\tag{2}
\]
All physical denominators are earned:
\(r,L,2x-1,P(r)\ne0\); the early clocks are distinct
and proper.

For a fixed \(P\) from §1, treat \(x\) as a formal
parameter and \(r\) as a polynomial unknown.
Clear \(2x-1\) from (2), and \(L^4\) in its second
equation. The resulting two polynomials are
\[
\begin{split}
 F(r,x)&=(2x-1)P(rx)-x^3(2-x)P(r),\\
 G(r,x)&=(2x-1)L^4 P(rY/L)\\
       &\quad-\bigl(3Y^4-4(1+x)Y^3L+6xY^2L^2\bigr)P(r).
\end{split}
\]
Their bidegrees in \(r,x\) are bounded by \((4,5)\),
\((4,9)\), respectively.

They have no common root over the algebraic closure
of \(\mathbb C(x)\). Otherwise extend the place at
\(x=0\) to the finite field including such a root
\(r\), with \(v(x)=1\). The two right-hand ratios
in (2) have order three and leading coefficients
\(-2,-10\), because \(y=-x+O(x^2)\). If \(r\) is
integral, \(P(rx)\) is a unit since \(P(0)\ne0\),
whereas \(x^3P(r)\) has positive order, impossible.
For \(v(r)=-h<0\), monicity gives \(v(P(r))=-4h\).
If \(0<h<1\), both \(P(rx)\) and \(P(ry)\) reduce
to the same nonzero \(P(0)\). The order balance
forces \(h=3/4\), but then \(x^3P(r)\) is a unit,
and the two reductions require its leading value
times \(-2\) and times \(-10\) to equal the same
\(P(0)\), impossible in characteristic zero.
If \(h=1\), the left is integral and the right has
order \(-1\). If \(h>1\), the left order \(4-4h\)
differs from the right order \(3-4h\).
These exhaust all possible valuations.

Therefore the resultant in \(r\) is nonzero and
has degree at most \(4\cdot9+4\cdot5=56\) in \(x\).
Every actual pair is among its zeros, irrespective
of a degree drop in a special fiber. For fixed actual
real \(x\), \(F(r,x)\) cannot be identically zero in
\(r\): comparing constant and leading coefficients
with \(P(0)\ne0\) and \(P\) monic forces \(x^4=1\)
as \(2x-1\ne0\). The real value \(x=1\) repeats a
clock; \(x=-1\) gives \(y=0\) by the paid formula.
Thus there are at most four \(r\) for each actual
\(x\), and the three early proper clocks are finite.

The [actual sixth diagonal and eighth interposer
relations](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-implicit-sixth-pole-eighth-origin-finite-interposer/README.md)
then give finitely many normalized sixth diagonals
(at most two) and, when \(o=8<a\), finitely many
interposer clocks (at most three or the stated
single clock). All parameters in those formulas
are determined by the preceding finite scalar
data and the chosen diagonal. This is only a
finite scalar inlet; no resultant or candidate
list was computed.

## 3. Independent original quadrature at physical \(i=6,o=8,a=9\)

Now use the actual \(i=6,o=8,a=9\) placement.
For this section scale by the nonzero \(r\), and write
\(a,z,w\) for the clocks of the first clean, pole, and
physical row 7 in these units; \(1,x,y\) are the
three earlier proper off-pole clocks.
Use the scaled \(A\); \(P\) below is the corresponding
monic quartic in these units. Write
\(b_k^{(a)}=A_{ak}\) in the inclusive prefix.
By the [original endpoint partition](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-implicit-one-earlier-pole-chronology/README.md#3-physical-a9-the-endpoint-branch-forces-a-path),
both endpoint peers are impossible; the only repeat
there after separating \(s\) is the literal \(O\)
and actual \(o\) at clock zero. By the [general
true direct-tap proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-implicit-sixth-pole-seventh-origin-exclusion/README.md#1-the-general-direct-tap-and-the-genuine-nonzero-tap-at-o),
\(A_{ai}=0\). Also \(A_{as}=0\).

In original clock units for this normalized prefix put
\[
\begin{split}
 d^{(1)}_k
    &=\sum_j b_j^{(a)} A_{jk}-(a-c_k)b_k^{(a)},\\
 d^{(2)}_k
    &=\sum_j (a-c_j)b_j^{(a)} A_{jk}
                                      -(a-c_k)^2 b_k^{(a)}/2 .
\end{split}
\]
They kill the actual \(E_5,E_4\) crops, respectively,
by the true inclusive row-\(a\) order-seven pairing.
For the second, the \(E_4\) test is the scalar
\(\int_0^a(a-X)Jp(X)\,dX=\frac12\int_0^a(a-X)^2p(X)\,dX\):
both actual inputs paid are in grade at most six
before the row-\(a\) advance. At \(a\) itself
\(d^{(1)}_a=A_{aa}^2\ne0\) and \(d^{(2)}_a=0\).
Both vanish at \(s\) because \(e_s\) is a true
pure axis.

After separating \(s\), the seven distinct label pools
of \(d^{(1)}\) annihilate scalar degree five, so are
a nonzero constant times the simple barycentric
weights (coefficient of degree six in interpolation).
Those of \(d^{(2)}\) annihilate scalar degree four
and have affine barycentric numerator. The singleton
\(a\) has \(d^{(2)}_a=0\), so this numerator is a
multiple of \(a-X\), including the zero case.
It follows that \(d^{(2)}-\lambda(a-C)d^{(1)}\) has
zero pools for some scalar \(\lambda\).
It is supported only as the \(O,o\) contrast, and
it kills \(v\): the second covector kills \(v\)
and the first kills \(v,Cv\). Since the true
contrast of \(v\) at \(O,o\) is \(P(0)\ne0\), this
difference is zero on the actual raws.

In particular \(A_{a,7}\ne0\). Otherwise the physical
\(d^{(1)}\) entries at raw 7 and \(i=6\), both
nonzero singleton barycentric entries, could only
receive a two-step contribution through actual \(o=8\):
the direct taps into 7 and \(i\) are zero in this
supposition, and there are no other intervening
output donors. The second adjoint then multiplies
both those entries by \(a-c_o=a\). But
\(d^{(2)}=\lambda(a-C)d^{(1)}\) would give
\(a=\lambda(a-w)=\lambda(a-z)\).
This is impossible since \(a\ne0,\ w\ne z\).

Put \(W_3(X)=(X-1)(X-x)(X-y)\). The genuine ordinary
degree-six quadrature ignores \(s,i\) because their
actual output taps vanish. Its numerical candidates
are exactly \(0,a,1,x,y,w\); the literal \(O\) and
\(o\) pool only for clock polynomials. The nonzero
tap of raw 7 is given by its degree-five cardinal
polynomial:
\[
        A_{a,7}=\frac{I_0}{w(w-a)W_3(w)},\qquad
             I_0=\int_0^a X(X-a)W_3(X)\,dX\ne0 .
\]
The true degree-six nodal polynomial
\(X(X-a)(X-w)W_3(X)\) then gives the unique value
\[
                w=I_1/I_0,\qquad
                I_1=\int_0^a X^2(X-a)W_3(X)\,dX .
\tag{3}
\]
A separate consistency is the literal clean diagonal:
its degree-five cardinal polynomial and the actual
s-cleared \(E_5\) input \(C(P(c)-v)\) give
\[
 A_{aa}
    =\frac{\int_0^a X(X-w)W_3(X)\,dX}{a(a-w)W_3(a)}
    =\frac{\int_0^a XP(X)\,dX}{aP(a)} .
\tag{4}
\]
For the second expression the only possible input
support at/before the clean is \(i,a\), with zero
tap into \(i\); the true grade-six pure error
vanishes at \(a\). All denominators in (3),(4) are
earned by the stated distinct candidates and nonzero
taps. Equations (3),(4) are original quadrature
checks in addition to the interposer constraint,
not a new claim of algebraic independence or a
reported exclusion.
