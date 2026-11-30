# The complementary two-pole family has no free next clock; a live reference clock does not help

This concerns the same ordinary off-one two-pole **low spectrum** as the regular and singular locks, but deliberately permits the complementary \(y,z\) pair and therefore the first-eleven V6 rank drop of the genuine rank-repair packet. The \(\kappa=0\) reference-clock branch is closed exactly. For \(\kappa\ne0\) there is at most one possible next clock per admissible entrance, not a free receiving parameter. This does not exclude all more distant \(\kappa\ne0\) complementary fibres.

Retain all effective-clock distinctness, first B6 bank, honest through-six, genuine rational size-seven modes, live last \(p\), real simple reference roots and live mass/pole assumptions of the linked setup. Put \(J\) for the monic five-node polynomial, \(P(1)=0\) for the already paid first-clock polynomial, and \(d=c_{12}\). In the nonzero barycentric constant case, \(P\) is invertible modulo \(J\) and \(J(1)\ne0\). For a prospective \(r=c_{13}\), the same genuine V7 five-adjoint argument gives
\[
 P_r(1)=0,\quad
 P_r'=-[P(X)(J(r)-J(X))/(r-X)\bmod J],\qquad
 [(X-d)P_r/P\bmod J]\in P_{\le1}.
\]
This uses the actual first-twelve-zero inputs \(Z(X-d)f/F\), \(\deg f\le2\), not a fitted profile value at an inactive site. The ordinary output rank via nonzero terminal \(p\) is unchanged by the complementary first-eleven V6 rank drop.

## At most one distinct next clock

The divided difference is polynomial and as a function of \(r\) its five coefficient functions give an invertible triangular linear image of \((1,r,r^2,r^3,r^4)\). Multiplication by \(P\) modulo \(J\), integration with fixed value at 1, and evaluation at the five reference roots are invertible maps on the associated five-dimensional spaces. If \(d\) is off the reference, multiplication by \(X-d\) is invertible as well, and the inverse image of affine remnants is a two-dimensional linear subspace. If \(d\) is on the reference, multiplication by \(X-d\) has rank four and its image consists of remainders vanishing at \(d\); its intersection with affine remainders has dimension one. The preimage again has dimension two. The first clock \(r=d\) is already in that preimage, and any three distinct vectors \((1,r,r^2,r^3,r^4)\) are independent by their first three Vandermonde coordinates. Thus there is at most one distinct \(r\), with no free selection for a fixed entrance.

For \(d\) off the reference an explicit ratio avoids a generic cubic search. In the remainder map take the target constant 1 and obtain
\[
 P_1=P'/\kappa-\frac{P'(1)}{\kappa J(1)}J .
\]
It satisfies \(P_1(1)=0\) and \((X-d)P_1/P\equiv1\). Let \(V=-P_1'/P\bmod J\), and shift \(Y=X-d\), \(u=r-d\), with \(J(X)=\sum_i J_iY^i\). Remove the coefficient of \(Y^4\) from \(V\) using the divided difference at \(r=d\), obtaining \(\widehat V\). A second clock requires a nonzero cubic leading coefficient and, after normalizing it to 1, must satisfy
\[
 u=[Y^2]\widehat V-J_4,\quad
 [Y]\widehat V=J_3+uJ_4+u^2,\quad
 [1]\widehat V=J_2+uJ_3+u^2J_4+u^3 ,
\]
where the coefficient reads in this display are after that normalization. These are the exact coefficient conditions for the next-clock adjoint geometry, not sufficient for a full tableau.

## The potentially different case \(\kappa=0\)

Here \(d\) is a simple root of \(J\). Put \(L=J/(X-d)\); \(P'=L\) after a live rescaling, with \(P(1)=0\). A true next clock must have \(P_r=A P+B(X-1)L\), because at the four reference roots other than \(d\) the ratio \(P_r/P\) must be constant, and both sides vanish at 1. If \(r\) is a different reference root, \(P_r'\) would be supported at just that root, while the derivative of \(B(X-1)L\) is nonzero at all four roots for \(B\ne0\). The case \(B=0\) gives support at \(d\). Hence a distinct next clock, if any, is off the reference. Differentiating and using the reference values of \(P_r'\) then requires \(P/((X-1)L')\bmod L\) to be affine: at each of the four other roots \(a\), that quotient is a scalar times \(a-r\). No low alias or chronology guard makes this merely a numerical condition.

The complementary entrance itself necessarily satisfies \(J(d)=0\) and \(S=0\), the two signed \(T_3\) moments' coefficient-sum equation from the rank repair. With \(P=\int_1^X L\), their primitive exact bidegrees in \(e,d\) are \((5,5),(15,8)\). Their resultant in \(e\) factors as a scalar times \(d^5\) and two irreducibles of degrees ten and forty-five. The latter irreducibility claims are checked independently by Frobenius at 181 and 379. The degree-ten fibre has \(e=d\) by the exact linear gcd; \(d=0\) also collides. On the degree-forty-five fibre take the simple prime-103 place \(d=77,\ e=26\). The two equations retain degrees 5 and 15 in \(e\), and their reduction has gcd \(e-26\). As in the independent singular lock, unchanged Sylvester rank and Hensel make the common \(e\)-fibre linear with an integral root reducing to 26. The \(J\) and pole guards needed in this calculation are units. The exact reduced remainder of \(P/((X-1)L')\) modulo \(L\) has coefficients \((75,70,86,65)\), not affine. A live higher coefficient implies non-affinity at every characteristic-zero embedding of that irreducible fibre. Thus no next clock exists for any complementary \(\kappa=0,\theta\ne0\) entrance, not just the previously fixed scale.

The older \(\theta=0\) proof (its plain quadratic \(R\) forces \(y,z=0,e\)) did not use first-eleven rank eleven or noncomplementarity and still excludes that separate branch.

## Replay

~~~sh
python3 -B reference_next.py
sha256sum -c MANIFEST.sha256
~~~

Use Python 3 and python-flint, keeping the adjacent ordinary two-pole singular packet as an exact polynomial-arithmetic dependency.
