# Why the unit-scale equal-opening chart has two midpoint stages

Ten distinct actual clock–defect pairs are available from the saturated grade-six tree space. The objective is to count the pairs with clock \(c=\tfrac12\), not to solve for the tableau. Write \(x=c-\tfrac12\) for the centered clock, and \(z\ne0\) for the normalized quadratic defect. The two native Legendre trace relations, in this coordinate, give
\[
 U(x,z)\coloneqq L_4(x)-A(x)z-Bz^2,\qquad
 V(x,z)\coloneqq L_3(x)-D(x)z-F(x)z^2,                         \tag{1}
\]
both vanishing at the actual pairs. Here \(L_4,L_3\) are the centered quartic and cubic traces, \(A,D,F\) have degrees at most two, three and one, and \(B\) is constant. The traces are coprime and \(L_4\) is squarefree. These claims use literal rational polynomial identities, not positivity.

## Use the two equations to count clocks

First \(B\ne0\). Otherwise \(U\) is affine in \(z\). If \(A\) vanishes identically, only the four roots of \(L_4\) can occur as clocks, with at most two defects at each. If \(A\ne0\), the polynomial
\[
 A^2L_3-AL_4D-FL_4^2
\]
has degree at most nine. It is nonzero because \(L_4\mid A^2L_3\) would force \(L_4\mid A\) by coprimeness and squarefreeness. Every clock must be one of its roots. A clock with two defects forces \(A=L_4=0\) there and thus uses multiplicity at least two. In each case there would be fewer than ten pairs.

Now subtract \(F U\) from \(B V\). Define its two coefficients and the resulting clock polynomial by
\[
 R_0\coloneqq BL_3-FL_4,\qquad R_1\coloneqq FA-BD,\qquad
 Q\coloneqq BR_0^2-AR_0R_1-L_4R_1^2.                            \tag{2}
\]
The degree of \(Q\) is at most ten. If \(R_1\ne0\) and \(Q=0\) identically, the two equations would have a common rational-function solution \(z=-R_0/R_1\). In lowest terms its denominator divides a nonzero constant because the leading defect coefficient \(B\) is constant. Its numerator then divides both traces, hence is a unit. A constant \(z\) cannot solve \(U\): \(L_4\) has degree four and \(A\) has degree at most two. If \(R_1=0\), the identity \(Q=0\) would give \(R_0=0\) and make the cubic trace a multiple of the quartic. Thus \(Q\ne0\).

Each actual pair uses a root of \(Q\). Two distinct defects at a clock force both \(R_0\) and \(R_1\) to vanish there, so that clock uses multiplicity at least two. The quartic equation, viewed as a quadratic in \(z\), allows no third defect. The ten pairs thus consume the entire degree budget: the physical clock multiset is exactly the root multiset of \(Q\).

## Locate the two midpoint pairs

The equal opening shifts and the original weighted defect scale \(+1\) reflect the first three physical pairs into the last three. The scale is identified using the live terminal weight and defect, not weights at other stages. At each of those six pairs, adding \(V(x,z)=0\) and \(V(-x,z)=0\), then cancelling the nonzero \(z\), gives
\[
 e_0+e_2x^2+f_0z=0,                                            \tag{3}
\]
where \(e_0=D(0)\) and \(f_0=F(0)\).

If \(f_0\ne0\), (3) is a graph \(z=q(x)\) of degree at most two. Its six different pairs have six different clocks. Substituting this graph in \(U\) and \(V\) gives univariate polynomials of degrees at most four and five. Both would vanish identically, forcing \(Q=0\), a contradiction. Thus \(f_0=0\). If \(e_0\ne0\), (3) permits at most two clocks, and each allows at most two defects, fewer than six pairs. Thus \(D(0)=F(0)=0\).

The cubic trace is odd, so (2) gives \(R_0(0)=R_1(0)=0\). The root \(x=0\) has multiplicity at least two in \(Q\). Since the physical clocks consume the entire root multiset and there are at most two defects at a clock, there are exactly two midpoint pairs. Neither can lie among the six reflected opening pairs: at the midpoint a pair would coincide with its reflected partner, even though those two physical stages are distinct.

This counts actual midpoint stages. It is not a proof that the unit-scale chart is empty; the ensuing fourth- or fifth-stage cases require separate incidence and arithmetic arguments.
