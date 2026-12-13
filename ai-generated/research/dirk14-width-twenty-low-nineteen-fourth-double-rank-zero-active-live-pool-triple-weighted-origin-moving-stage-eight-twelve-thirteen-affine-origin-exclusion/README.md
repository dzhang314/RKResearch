# The affine literal-origin mode at physical 8,12,13 is impossible

**Exact scope.** Take the moving weighted-literal-origin live-pool triple
of the [compensated crop theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-stage-eight-twelve-thirteen-crop/README.md), on the original
real ordinary width-twenty DIRK14 rank tuple
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), hidden cubic, strict cyclic support,
and proper active pole \(\rho\). The first and second proper
exterior cleans and the ordinarily weighted pole are
actual stages \(8,12,13\), with \(\Lambda\ne0\) and none
of the nominal clocks \(a,t,\rho\) numerical one.
Take the case of exactly two repeat classes after
separating the true \(s\) axis (the pole pair and the
earlier literal-origin peer), and assume the genuine
compensated mode has \(D\) affine. This case is impossible.
The other earlier endpoint and the nonaffine mode are
not covered. No numerical scan is needed.

## 1. Scalar role ingress and the place

With \(r=\rho/a,\ y=t/a\), the exact true Radau cubic
and degree-seven-error calculation of the parent gives
\[
 \begin{aligned}
 35r^3-60r^2+30r-4&=0,\\
 35(2r-1)y^2+10(4-7r)y+20r-14&=0 .
 \end{aligned}
\tag{1}
\]
Only the paid affine case is used to apply the second
identity. The positive Radau weight in the parent puts
\(r\) strictly in \((0,1)\), so \(r\ne0,1\);
also \(r\ne1/2\) by the
first equation, so \(y\) is algebraic as well.
The original nominal clock law gives
\[
 W_\Lambda(a)=W_\Lambda(ra)=W_\Lambda(ya)=0,\qquad
 W_\Lambda=H-\Lambda L_7,\quad H=(L_6+L_7)/X.
\tag{2}
\]
In particular \(L_7\) is nonzero at these proper roots
because it has no proper common zero with \(H\).
Before taking a place, pay algebraicity of the remaining
clock: \(a\) is a root of the polynomial
\(L_7(X)H(rX)-H(X)L_7(rX)\) over \(\mathbb Q(r)\), whose
degree-thirteen leading coefficient is
\(3432^2r^6(1-r)\ne0\).
Thus \(a,\rho,t,\Lambda\) are all algebraic; the last
follows from \(\Lambda=H(a)/L_7(a)\).
Choose any place of their finite joint field above \(5\),
normalized by \(v(5)=1\). No place of an arbitrary table
coefficient is required.

Put \(\pi=1/r,\ z=y/r=t/\rho\).
The first equation of (1) becomes
\(35-60\pi+30\pi^2-4\pi^3=0\).
It is Eisenstein at \(5\) with unit leading coefficient
and constant valuation one. Its Newton polygon has one
slope \(-1/3\), so \(v(\pi)=1/3\) at every such place.
Also \(35/\pi^3\) is a unit and
\(\overline{35/\pi^3}=4\); in the divided equation
\(60/\pi^2\) and \(30/\pi\) have positive valuation.
The quadratic in \(y\) from (1) has coefficient
valuations \(2/3,2/3,0\), in descending degree:
the \(r\)-terms dominate in the first two coefficients,
and \(-14\) dominates in the constant.
Its Newton polygon gives \(v(y)=-1/3\), so \(z\) is a unit.
This conclusion does not require integer-valued valuations.
After substituting \(y=z/\pi\), the quadratic reads
\[
       (70/\pi^3-35/\pi^2)z^2+
                  (40/\pi-70/\pi^2)z+20/\pi-14=0 .
\]
Reducing these integral coefficients at the chosen place
uses \(\overline{70/\pi^3}=3\), while the other
nonconstant-term denominated coefficients shown above have
positive valuation. Thus \(3\bar z^2+1=0\), or
\[
                      \bar z^2=3\quad\text{in characteristic }5.
\tag{3}
\]
In particular \(\bar z\notin\mathbb F_5\), irrespective
of the size of the residue field of the full number field.

## 2. The three valuation regimes of the nominal clock law

Let \(w=v(\rho)=v(t)\), using the unit \(z\).
Then \(v(a)=w+1/3\).
The polynomials \(H,L_7\) have integer coefficients,
degrees six and seven, with the same leading coefficient
\(3432\), a unit at \(5\). At zero their ratio is
\(H(0)/L_7(0)=-14\equiv1\bmod5\).
Using their exact coefficients, one has
\[
      H-L_7\equiv 3X+X^2+4X^6+3X^7
                     =3X(X-2)(X-3)^5\pmod5 .
\tag{4}
\]
For verification the ascending reductions of \(H,L_7\)
are respectively \((4,4,0,0,0,2,2)\) and
\((4,1,4,0,0,2,3,2)\). The last factorization in (4)
also follows from \((X-3)^5=X^5-3\) in characteristic 5.

* If \(w>0\), both \(a,\rho\) have positive valuation.
  Evaluation at \(a\) gives \(\overline\Lambda=1\).
  The polynomial \(W_\Lambda\) has integral coefficients
  at the place, and its linear coefficient reduces to \(3\)
  by (4). Its divided difference at the distinct roots
  \(a,\rho\) would be zero, but it reduces to that unit
  linear coefficient because both inputs reduce to zero.
  This is impossible.
* If \(w=0\), \(a\) still has positive valuation and hence
  \(\overline\Lambda=1\). The unit roots \(t,\rho\)
  reduce to nonzero roots of (4), both in
  \(\{2,3\}\subset\mathbb F_5\). Their reduced ratio is
  in \(\mathbb F_5\), contrary to (3).
* If \(w<0\), each of \(x=t,\rho\) has negative valuation.
  Both \(H(x)/x^6\) and \(L_7(x)/x^7\) reduce to
  the common unit leading coefficient: each lower term
  has a positive-valuation inverse power of \(x\).
  Thus \(x\Lambda=(H(x)/x^6)/(L_7(x)/x^7)\) is a unit,
  with \(v(\Lambda)=-w>0\) and \(\overline{x\Lambda}=1\)
  for each of those two clocks. It follows that \(\bar z=1\), again
  contradicting (3). No assertion about the valuation
  of \(a\) in this case is necessary.

This exhausts all places of the possible scalar chart and
excludes the entire affine literal-origin mode under the
stated physical ingress. All reductions were of algebraic
scalar identities, with no arithmetic replay or modification
of the original real tableau.
