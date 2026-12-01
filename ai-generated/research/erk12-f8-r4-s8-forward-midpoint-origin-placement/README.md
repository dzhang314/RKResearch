# Active origin at the scaled forward midpoint: exact chronology and nodal gates

This is a necessary-condition result for the real \(F_8/R_4/S_8\)
chart in the [actual paired RHS packet](../erk12-f8-r4-s8-forward-midpoint-rank-two-rhs).
It uses the true scaled dense-five head at \(d=1/2\), its actual
rank-three source \(H\), the true old four-stage RK3 ending at
\(\rho\), the literal four reverse-pair fusions (no forward fold),
eight distinct live scalar labels including zero, and the real
**rank-two** cubic carrier. All scalar \(x=1-y\) are nonzero
and distinct from \(d\); there is no positivity or interior
assumption on the scalar rule. The companion RHS result forces
the **matched receiver** \(\rho\) to be genuinely nonsterile on
repaired quartic data. The rank-one cubic branch is not covered.
This packet does not prove order twelve or that the surviving
nodal equations have a physical solution.

## Actual local rank gates

For the local polynomial calculations only, divide reverse labels
by \(\rho\), so the true old clock is one. This rescaling does
not change scalar quadrature. Renormalize the primitive
coefficients with the same change of variables. Write \(B=Y(Y-1)\),
\(G=B(Y-1/2)\), \(I_z f=\int_0^z f\), and \(e_z f=f(z)\).
The quartic source pairs \((f,v)\) have \(f\in P^0_4\),
\(v\in\langle B,G\rangle\), and \(f(1)=I_1v\).
For \(\ell\ne0,1\), \(I_\ell G=\ell^2(\ell-1)^2/4\ne0\),
and \(I_1B\ne0\), so \(f\) and \(\eta=I_\ell v\) in this
pair are independent coordinates.

Let \(\ell,t\) be the first two scalar receivers and temporarily
suppose neither matches one. Set \(r=R_t/R_\ell\),
\(c=\chi R_\ell\). All \(R\), including \(R_0\), are actual
nonzero entries. Rank two and the live RHS imply
\(A_v+B_v=\chi I_1v\) for the affine cubic defect, and
\(p_{f,v}(1)=\chi I_1f\) for the quadratic repaired quartic
defect. Thus the true cubic primitive observation at \(\ell\)
is zero before correction, and its affine correction there is
\(-I_\ell v\). The first two actual quartic observations are
\[
 O_\ell=f(\ell)-\eta,\qquad
 O_t=f(t)+\alpha f(1)-\beta\eta,\quad
 \beta=r(1-t)/(1-\ell),\quad\alpha=cr(t-\ell)/(1-\ell).
\]
In particular \(O_t-\beta O_\ell=U_t=e_t-\beta e_\ell+\alpha e_1\).
The genuine second cubic tap \(\gamma\) must satisfy
\(\gamma v(\ell)=I_t v-\beta I_\ell v+\alpha I_1v\) both
on \(B\) and \(G\). If \(\ell\ne1/2\) use \(G(\ell)\ne0\)
to determine \(\gamma\), then \(I_1B\ne0\) to determine \(\alpha\).
For \(\ell=1/2\) keep the resulting free \(\alpha\).

Use Lagrange polynomials \(L_\ell,L_t,L_1\) at
\(\ell,t,1\). The first two actual evaluations of the quadratic
repair come from the strictly earlier observations and its
third value at 1 is the paid matched functional. At an actual
third receiver \(z\), quotienting the tap equations by \(O_\ell\)
therefore gives
\[
 I_z-q_z V_z\in\langle U_t\rangle,\quad q_z=R_z/R_\ell,\qquad
 V_z=L_\ell(z)I_\ell+L_t(z)I_t/r-cL_1(z)I_1.
\]
At the fourth receiver one also may use
\(U_z=O_z-q_z(1-z)O_\ell/(1-\ell)\). Thus the fourth
test is \(I_w-q_w V_w\in\langle U_t,U_z\rangle\).
All these are tests of the four true monomials
\(Y,\ldots,Y^4\), not a formal surrogate span.

A first scalar zero is impossible: its actual cubic primitive
and honest integral both vanish at zero, whereas rank two makes
the \(R_0\)-weighted affine evaluation nonzero on the space.
Similarly, matched one cannot be first or second. At first,
\(p(1)=-I_1f/R_1\), and at second set \(O_\ell=0\) with the
independent \(\eta\) while \(I_1f\ne0\). Both would give
\(1+\chi R_1=0\) contrary to the actual nonsterility. When
the first two are ordinary nonzero, the local exact third
result in [rank two](../erk12-twenty-f8-r4-s9-rank-two-veto)
applies to these same two taps: an ordinary nonzero unmatched
third cannot pass and a matched third cannot be nonsterile.
This uses only the local equations above, not the older
unit-forward-endpoint mass formula. If the second was instead
zero, a matched third would need \(I_1\in\langle U_0\rangle\).
The test \(f=Y(Y-1)(Y-\ell)^2\) has zero evaluations at
\(0,\ell,1\), while \(I_1f<0\) for every real \(\ell\).
Consequently the true zero is second or third.

### Zero second: excluded for either sign of every mass

Here \(t=0\) and \(\ell=1/2\) fails on the true \(G\) because
\(G(\ell)=I_0G=I_1G=0\) but \(\beta I_\ell G\ne0\).
The regular second tap yields
\(c=\ell^2(\ell-2)/(2\ell-1)\). Normalize \(U_0\) by the
nonzero ratio \(r\) and set \(C=\ell^2-4\ell+1\). The original
\(3\times3\) third determinant has its only allowable zero at
\(z=-\ell(\ell+1)/C\), with \(C\ne0\): if \(C=0\) the
remaining numerator \(\ell(\ell+1)\) could vanish only at
a scalar collision or at \(\ell=-1\), where \(C\ne0\).
The minor on \(Y,Y^2\) of \((U_0/r,V_z)\) is
\(-\ell^4(\ell+1)^2/[6(2\ell-1)^2]\), hence the actual ratio is
\[
 q_z=(\ell+1)(2\ell-1)(5\ell^2-14\ell+5)/C^3.
\]
The live clocks exclude \(\ell=-1\) (then \(z=0\)) and
\(\ell=2\) (then \(z=\ell\)); they also exclude
\(\ell=0,1,1/2\). The fourth determinant is
\[
 -\frac{\ell^5 w^3(w-\ell)(\ell-2)(\ell-1)^2(\ell+1)
              (w-1)(Cw+\ell^2+\ell)^2}{10(2\ell-1)C^4}.
\]
Its only allowed zero is \(w=1\). Nonsterility there would
require \(I_1\in\langle U_0,U_z\rangle\).
On monomial columns \((1,2,3)\) and \((1,2,4)\)
the corresponding minors are nonzero prefactors times
\(\ell^3-14\ell^2+8\ell-1\) and \(21\ell^2-11\ell+1\);
their resultant is \(-12\). This contradiction does not
trim scalar exterior labels or signed weights.

### Zero third: exact surviving contact requirements

Now \(V_0\in\langle U_t\rangle\) since \(I_0=0\) and
\(q_0\ne0\). For \(\ell\ne1/2\) the first three columns
of \((U_t,rV_0)\) give pair products \(p_0p_1,p_0p_2,p_1p_2\)
with live common factors. The \(r\)-resultants up to a
live factor are \(-\ell+3t-1,\ell t-\ell+t,\ell t\),
respectively. The first possibility, \(p_0=p_1=0\),
uses the **fourth genuine monomial** as well: its minor
with the third column adds \(p_2p_3=0\), and \(p_2\ne0\)
by the \(p_1,p_2\) resultant. The \(p_1,p_3\) resultant at
\(t=(\ell+1)/3\) is \(2\ell^2(\ell+1)^3(2\ell-1)^2/27\),
which is live there. Thus only \(\ell t-\ell+t=0\)
survives. The live real quadratic \(\ell^2-\ell+1\)
and the squared original minor now give
\[
 t=\frac{\ell}{1+\ell},\qquad
 r=\frac{2\ell+1}{(1+\ell)^3},\qquad
 c=-\frac{\ell^2(\ell+2)}{2\ell+1}.
\]
For first half, the same formula follows without dividing by
\(2\ell-1\). The original first three minors are nonzero
factors times \(F_aF_b,F_cF_b,F_cF_a\), with
\[
 F_a=-\alpha+4t^4-8t^3+3t^2,\quad
 F_b=-\alpha+8t^4-16t^3+8t^2-t,\quad
 F_c=-\alpha+2t^4-5t^3+2t^2.
\]
The differences rule out \(F_a=F_b=0\) and
\(F_a=F_c=0\) at noncolliding clocks, so \(F_b=F_c=0\)
forces \(t=1/3,\alpha=5/81,r=16/27\).
These pay the same formulas for \(r,c\) at \(\ell=1/2\).

At fourth, \(U_0/q_0= -e_\ell/(1-\ell)-c\ell e_1/(1-\ell)\).
The determinant on \((U_t,U_0/q_0,I_w,V_w)\)
is exactly
\[
 \frac{\ell^6 w^2(w-\ell)(w-1)
             (\ell w-\ell+w)[3(\ell+1)^2w^2-4\ell^2]}
      {30(\ell+1)^4(2\ell+1)^2}.
\]
For \(w=1\) the matching minor on the first three columns is
\(-\ell^4(3\ell^2+3\ell+1)/[4(\ell+1)^4(2\ell+1)]\ne0\),
so it is impossible. Thus \(w=\nu t\), \(\nu=2k/3\),
\(k=\sqrt3\) or \(-\sqrt3\). The original three-column
rank test determines
\[
 q_w=\frac{40(\ell+1/2)(\ell^2+12\ell/5+1)}
 {3(4+k)(\ell+1)^3D_k(\ell)},\qquad
 D_k=\ell^2+(23+4k)\ell/13+1 .
\]
The live-denominator assertion is itself an original rank
test: up to nonzero factors, the coefficient of \(q_w\)
is \(D_k\) and the other side is \(N_k=\ell^2+12\ell/5+1\).
At \(D_k=0\) the other side cannot vanish, since
\(N_k-D_k=(41-20k)\ell/65\ne0\).
The true \(q_w\ne0\) also forces \(N_k\ne0\).
These calculations need \(\ell\ne0,1,-1,-1/2\),
\(\ell+1-\nu\ne0\), \((\nu-1)\ell-1\ne0\), and
the nonzero actual weights and old horizon already stated.
In particular neither the divided collision factors nor
\(D_k=0\) are hidden regularity assumptions.

## Signed nodal system (necessary, not sufficient)

Return to physical \(y\), and write \(h=\rho/(1+\ell)\).
The four pinned nonzero nodes in the origin-third case are
\[
 y_\rho=(1+\ell)h,\quad y_\ell=\ell(1+\ell)h,\quad
 y_t=\ell h,\quad y_w=\nu\ell h .
\]
Put \(P(Y)=\prod_j(Y-y_j)\). The full nodal polynomial is
\(Q=Y P H_3\), where \(H_3\) is monic cubic for the other
three distinct scalar nodes. Exact degree-eleven quadrature
requires \(\int_0^1 YP H_3Y^j=0\) for \(0\le j\le3\).
With \(m_i=\int_0^1 YP Y^i\), the block
\(M_3=(m_{i+j})_{0\le i,j\le2}\) is invertible even for signed
quadrature. Its actual entries, by degree-nine exactness,
are a Vandermonde pairing on the three remaining nodes, with
weights \(\lambda_i y_i P(y_i)\ne0\). The determinant is the
square of the nonsingular Vandermonde determinant times their
nonzero product. There is no sign argument in this step.

Let \(\Delta=\det M_3\), and get \(\widehat H=\Delta H_3\)
from the first three linear equations by Cramer. The fourth
equation is \(F=\det(m_{i+j})_{0\le i,j\le3}=0\).
For each of the four fixed nodes, applying polynomial
quadrature to the actual cardinal numerator \(Q/(Y-y)\)
gives \(\Delta\lambda_y Q'(y)=\int_0^1 Y[P/(Y-y)]\widehat H\).
With \(D_y\) equal to this last integral times
\((1-y)(1/2-y)\), the exact two additional contact gates are
\[
 (1+\ell)^3D_\ell-(2\ell+1)D_t=0,\qquad
 3(4+k)(1+\ell)^3[13\ell^2+(23+4k)\ell+13]D_\ell
       -52(2\ell+1)(5\ell^2+12\ell+5)D_w=0.
\]
Both cleared scalars and the original fixed cardinals are
nonzero at a candidate, as are \(\Delta,h\) and the fixed
nodes and their differences and distances from \(1,1/2\).
A physical candidate must also have the other three
nodes real, distinct, nonzero, different from the pinned nodes,
\(1\), and \(1/2\), with nonzero actual quadrature weights;
old chronology and remaining rooted conditions are additional.
No signed or exterior candidates are dropped by these equations.

## Replay

Python 3 and SymPy (a FLINT backend is convenient, not required):

~~~sh
PYTHONDONTWRITEBYTECODE=1 python3 place.py | cmp - place.log
PYTHONDONTWRITEBYTECODE=1 python3 nodal.py | cmp - nodal.log
sha256sum -c MANIFEST.sha256
~~~

The first script derives the determinants from the genuine
four monomial read rows. The second builds the signed moment
block, verifies all three original Cramer quadrature equations
and the fourth determinant, and builds both nodal-ratio
numerators independently for each real branch.
