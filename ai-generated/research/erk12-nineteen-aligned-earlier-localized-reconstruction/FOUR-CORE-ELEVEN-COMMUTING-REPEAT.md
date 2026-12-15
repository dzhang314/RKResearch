# Eleven anchored raws: a commuting pair after any distinct noncritical four

Use the exact scope and projection of the [eleven-anchored first-living-read proof](../ERK12-FOUR-CORE-ELEVEN-FIRST-READ.md). Suppose \(s\ne1/2,\ d\ne s\), so \(B_{4,3}=0\) while the new first-read obstruction forces \(B_{6,5}\ne0\). Then the comparison can be permuted into a third/fourth repeat, with the same early calibration. This statement concerns the strict comparison, not a permutation across deleted physical rows.

Use the first-four commutators \(D_P\) as in the seven-living proof. If all their fifth reads vanish, the only possible nonzero taps among the third and fourth inputs are at a matching clock. There must be such a tap: otherwise prefix surjectivity forces a distinct nonzero seeded \(e\), contradicting the secant because its fixed affine factor in the fourth argument would have two distinct roots \(d,e\). Thus \(e=s\) or \(e=d\). Put its matching predecessor first among the commuting pair \(s,d\) and move \(e\) past the untapped predecessor. This gives the claimed repeat.

Otherwise the first five reads detect \(\pi F_7\). In the case \(e\ne f\), the exact two-input commutators and rank-two cubic contradiction from the calibrated first-four proof apply without change. Indeed they use only \(F,XF,H,G,T\) as sixth pure **differences** from the supported columns, together with prefix surjectivity through \(e\), all valid here. The terminal marker may have any nonzero scale.

It remains to exclude \(e=f\). All six projected raws outside the literal origin have different clocks and nonzero head reads, and the seven living stages outside the literal origin have distinct clocks. Consequently this repeat is one raw and one living site and its label cannot occur on any other nonorigin site.

## A later row commutes past the double site

First suppose \(e=f\ne0\). Write \(Q=X(X-1)(X-r)(X-s)(X-d)\) and take the two simultaneous columns
\[
                Y=(\epsilon F-\omega,\ \epsilon Q).
\]
They vanish through the fourth position. Both commutators
\[
                 B(CY+BY)-CBY
\]
are seventh pure, vanish through the fifth, and hence are zero by detection. The fifth and sixth reads \(Y_5,Y_6\) are independent: on the living site the vector is \((F(e),Q(e))\), and on the raw site it is its seed times this vector minus \((\omega_{\rm raw},0)\), with \(Q(e)\omega_{\rm raw}\ne0\). At the next clock \(g\ne e\) the commutators therefore give
\[
       (g-e)(B_{7,5}Y_5+B_{7,6}Y_6)=B_{7,6}B_{6,5}Y_5 .
\]
Reading the two coefficients in succession gives \(B_{7,6}=B_{7,5}=0\). Interchange the sixth and seventh rows and columns of the comparison. It stays strict with all true profile and marked identities, weights and support tests intact, fixes the first four, and now has the **forbidden zero second tap**. In particular the first-living-site argument is unaffected: the new first nonorigin living site is still among the first seven post-origin sites. No order claim for this comparison is made.

## A repeated numerical zero

If \(e=f=0\), let \(G=JQ\) without denominator scaling. The two sixth pures
\[
       \epsilon G-B\epsilon Q,\qquad \epsilon T-\kappa e_{19}
\]
vanish at both zero sites, using \(Q(0)=G(0)=T(0)=0\). Each is wholly raw: each already vanishes at one of the seven living sites outside the literal origin, and the six paid moments separate the other six. The raw kernel in projected \(F_6\) has dimension two and equals \(\langle\omega,C\omega\rangle\). Since the raw zero has nonzero head, both pures must be multiples of \(C\omega\).

Consequently \(G=aXF,\ T=bXF\) on \(1,r,s,d\) for suitable constants. The first identity gives
\[
                       G-aXF=\tfrac12 XQ
\]
as polynomials: the roots include a double zero and all four other labels, and the quadratic term sets the multiplier. Put \(\Sigma=s+d,\ \Pi=sd\). Matching the leading and successive coefficients gives
\[
       a=1/72,\quad \Sigma=(14r+39)/36,\quad
       \Pi=(-14r^2+31r+1)/36,\quad 14r^3-31r^2+19r-1=0 .
\]
The second identity requires \(D_5(zX)-D_5(z)F(X)\) to vanish modulo \((X-1)(X-r)(X^2-\Sigma X+\Pi)\). The following exact check shows its first two remainder coefficients have \(z\)-resultant coprime to the cubic. This excludes the repeated numerical zero.

```python
from sympy import symbols, Rational, rem, gcd, resultant
X,r,z = symbols('X r z')
q = 14*r**3-31*r**2+19*r-1
S,P = (14*r+39)/36,(-14*r**2+31*r+1)/36
F = -24*X**5+(30*r+45)*X**4-(60*r+20)*X**3+30*r*X**2
T = 132*(z*X)**5-330*(z*X)**4+300*(z*X)**3-120*(z*X)**2+20*z*X-1
R = rem(T-T.subs(X,1)*F,(X-1)*(X-r)*(X**2-S*X+P),X).expand()
A,B = [rem(R.coeff(X,i),q,r) for i in (0,1)]
assert gcd(q,resultant(A,B,z),r)==1
```