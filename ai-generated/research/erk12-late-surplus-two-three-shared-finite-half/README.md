# At a shared marker the physical backward half has only finitely many possibilities

**Theorem.** In the real nineteen-stage late-surplus, full-spread,
one-adjoint-escape ERK12 chart with head lengths \((2,3)\),
let the nonconstant marker have a shared fixed root \(\xi\), active
or inactive. Fix the early clocks and the monic hull \(E\) of the
nonterminal clean labels *outside* the four measured backward labels
\(u,v=2u-1,a,b\). Then the actual \(u=c_{17}\) has at most **41**
possible values, all algebraic over the field of the early data and
the fixed nodes. The same follows for \(c_{15}=c_{16}=v\).
The [rigid chronology](../erk12-late-surplus-two-three-rigid-final-seven/README.md)
puts every root of \(E\) on an original clean at or before 12.
Thus \(E\) can be chosen from a finite collection for each fixed
\((c_2,c_{12})\), by [finiteness through 11](../erk12-late-surplus-two-three-finite-eleventh/README.md).
The argument includes the case of another marked label at \(\xi\).
It does not assert all possible \(a,b\) at an exceptional fixed half
have been enumerated or excluded.

The useful obstruction is that a quartic interpolated at a moving
half and double would require a power of two to lie *strictly*
between two and four. This argument works over the field of any
fixed early data; no choice of a generic early stencil is made.

## 1. An interpolation space of dimension three

Let \(D\) be the actual monic quartic with distinct roots \(u,v,a,b\).
The full nonterminal clean hull is \(H=ED\) with disjoint root sets.
Write \(\varepsilon=0\) for an inactive shared root and \(1\) for an
active one. The [simple-denominator Cauchy formula](../erk12-late-surplus-two-three-shared-clean-pools/README.md#1-identify-the-correct-simple-cauchy-denominator)
gives
\[
                  F\mid L E D+T_* Q_*^{\,2-\varepsilon}.
\]
Here \(Q_*=X-\xi\), \(0\ne T_*\in\mathcal P_2\), and the ordinary
nonterminal Lobatto row is \(L/F\), nonzero at each simple pole.
At \(\xi\) the displayed congruence is automatic for the actual
\(H\), since \(\xi\) has a clean representative. We impose the
other five equations and allow any extra actual condition at \(\xi\)
to be omitted in the necessary test. Let \(J\) be the monic hull
of those five other fixed roots. At each \(j\) in this set the
linear interpolation equation on a polynomial pair \((D,T)\) is
\[
                  L(j)E(j)D(j)+Q_*(j)^{2-\varepsilon}T(j)=0.   \tag{1}
\]
We allow \(\deg D\le4,\ \deg T\le2\), dropping monicity temporarily.
Let \(s\) of these five fixed nodes belong to \(E\). Then \(T\)
vanishes at each, so \(s\le2\) for an actual nonzero \(T_*\).
These \(s\) constraints are independent on \(T\). At the other
\(5-s\) nodes the nonzero \(L(j)E(j)\) makes their equations
independent on the values of \(D\), by interpolation of degree
at most four. Thus (1) defines a vector space of dimension
\(5+3-5=3\). Its projection to \(D\) is injective since a
quadratic vanishing at all five nodes is zero. As it contains
a monic quartic, choose a monic basis in the first component
\((D_4,T_4),(D_n,T_n),(D_m,T_m)\) of degrees \(4,n,m\)
with \(0\le m<n\le3\). These choices are over the field of
the fixed data. The actual pair is uniquely of the form
\[
            (D,T_*)=(D_4,T_4)+A(D_n,T_n)+B(D_m,T_m).
\]

## 2. A necessary polynomial of degree at most 24

The equations \(D(u)=D(2u-1)=0\) are linear in \(A,B\).
Their two-by-two determinant \(K(u)\), up to sign, has degree
\(m+n\le5\) with leading coefficient \(2^n-2^m\ne0\).
Clock values with \(K(u)=0\) already belong to a set of size
at most five. Also allow the at most twelve values with
\(F(u)F(2u-1)=0\) separately. For other \(u\), solve for
\(A,B\) rationally in \(u\), with numerators of degrees at most
\(4+m,4+n\), respectively and common denominator \(K(u)\).
Put \(\dot D=KD,\ \dot T=KT_*\), now polynomials in \(u,X\).

If the physical \(u,v\) are off this fixed set, they are not
the active shared root. The half score is nonzero, gives
\(g_{(u)}=-B_{(u)}/4\), and the full doubled pools give
\(B_{(v)}=\lambda g_{(v)}\). The simple Cauchy rows on the two
nonfixed zeros of \(H\) imply, with no division at \(a\) or \(b\),
\[
             \lambda=-4\,\frac{T_*(v)Q_*(v)F(u)}
                                  {T_*(u)Q_*(u)F(v)}.
\]
Here \(T_*(u)\ne0\) because the measured ordinary half pool is
nonzero. The original [reciprocal law](../erk12-nineteen-late-surplus-three-adjoint-inlet/README.md#2-the-local-mixture-and-the-unrestricted-reciprocal-law)
at the individual \(a,b\) still holds even when one is the active
shared root. For \(P_2(X)=(X-a)(X-b)\) it states
\((\lambda+2)P_2(v)=(1-u)P_2'(v)\). Differentiate
\(D=(X-u)(X-v)P_2\) and use \(v-u=u-1\) to obtain the simpler
necessary equality
\[
                    2(\lambda+1)D'(v)=(1-u)D''(v).              \tag{2}
\]
Thus the following polynomial must vanish at every regular half:
\[
 2[\dot T(u)Q_*(u)F(v)-4\dot T(v)Q_*(v)F(u)]\,\dot D'(v)
 -(1-u)\dot T(u)Q_*(u)F(v)\,\dot D''(v).
                                                                    \tag{3}
\]
Dots clear only \(K\), and primes refer to \(X\). The degrees after
\(v=2u-1\) are at most nine for each \(\dot T(u),\dot T(v)\);
at most eight and seven for \(\dot D'(v),\dot D''(v)\);
one for \(Q_*\) and six for \(F\). Hence (3) has degree at
most 24. If the reconstructed \(\dot T(u)\) is identically zero
there is no actual regular half. Otherwise we prove (3) is not
identically zero, rather than just testing its degree generically.

## 3. The leading terms at an indeterminate half cannot satisfy (2)

Treat \(u\) as an indeterminate going to infinity (equivalently take
leading Laurent coefficients over the fixed field); no real path
of methods is postulated. Rescale \(X=uZ\) in \(D\) and divide
by \(u^4\). The two interpolation equations at \(u,2u-1\) give
the leading limit
\[
 f(Z)=Z^4+\alpha Z^n+\beta Z^m,\qquad f(1)=f(2)=0,\quad
 \alpha=(2^m-16)/(2^n-2^m),\quad \beta=-1-\alpha .
\]
Indeed \(A\sim\alpha u^{4-n}\) and \(B\sim\beta u^{4-m}\);
both coefficients are nonzero. In every degree choice \(f'(2)\ne0\).
If (2) held identically it would therefore require
\[
         -\lim_{u\to\infty}\lambda
                   =1+\frac{f''(2)}{2f'(2)}
     \ \in\ \{41/17,31/12,27/10,61/22,23/8,3\},                 \tag{4}
\]
listed in order \((m,n)=(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)\).
All six rationals lie strictly between two and four.

To compute the left side, observe that
\(D_m T_n-D_n T_m\) vanishes on all five fixed nodes of \(J\)
by (1), including those with \(E(j)=0\). If this polynomial
is nonzero, its degree reaches five only through the second
product. Hence \(n=3,\ \deg T_m=2\). The contribution
\(B T_m(cu)\) then strictly dominates \(A T_n(cu)\) and \(T_4(cu)\)
at \(c=1,2\), so \(T_*(2u-1)/T_*(u)\to4\). Since
\(Q_*(2u-1)/Q_*(u)\to2\) and \(F(u)/F(2u-1)\to1/64\),
we get \(-\lambda\to1/2\), contrary to (4).

If the polynomial is zero, \(T_m\ne0\): if it were zero with
\(m\le2\), \(D_m\) would have to vanish on at least the
\(5-s\ge3\) nodes with \(L(j)E(j)\ne0\). In the rational
function field take \(T_m/D_m=K_0/P_0\) in lowest terms.
The zero cross-product gives \(T_n/D_n=K_0/P_0\) as well.
At either formal root \(j=u,2u-1\), cancel the two unknown
pencil coefficients using \(D(j)=0\). The result is exactly
\[
             T_*(j)=T_4(j)-K_0(j)D_4(j)/P_0(j)=R(j)
\]
for one **fixed** rational function \(R\). If \(R=0\) there
could be no regular measured half. Otherwise, for the integer
\(d=\deg(\operatorname{num} R)-\deg(\operatorname{den} R)\),
\(T_*(2u-1)/T_*(u)\to 2^d\), giving
\(-\lambda\to2^{d-3}\). No integral power of two is strictly
between two and four. This again contradicts (4). This proves
the claimed nonidentity on every admissible early specialization,
not just on a Zariski-open subset.

The at most \(5+12+24=41\) choices now follow. This result fixes
the backward half up to a finite algebraic choice, but at a
singular fixed \(u\) the remaining pair \(a,b\) requires a
separate argument. This is a written exact proof with arithmetic
replay, not an unrestricted stage bound or a native Lean theorem.
