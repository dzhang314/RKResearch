# The non-ground quartic for the single (69,101) Gauss residue role

**Exact scope.** Use the original real ordinary width-twenty DIRK14
two-clean regular Gauss tie of the
[pinned ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-gauss-paired-resultant-p643-ingress/README.md),
at a place with ordered clean reductions \((69,101)\).
The [exact single-role receipt](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-gauss-paired-resultant-p643-probe/README.md)
and [four ground cuts](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-gauss-p643-ground-residue-cuts/README.md)
leave just the non-ground \(w\) quartic. We show that neither quadratic
factor of that quartic lifts. The resulting exclusion is for this
one ordered residue role, not every ordered pair of real Gauss roots.
No Galois alignment, other residue role, or unrestricted bound is
asserted. The tiny source checker does not rerun the determinant probe.

Throughout valuation congruences are at an extending place over
643. Denote the actual earlier pair by \(r,e\), and the actual
fifth proper donor by \(y\). These, not nominal clocks, supply
\[
             V(x)=\eta(x-\rho)S(x)\quad(x=r,e,y)
\tag{1}
\]
with one common nonzero multiplier. The formulas and nonzero
characteristic-zero guards for \(w,z,p,s,b,\rho,F_w\) are those of
the pinned ingress and
[pair resultant](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-gauss-pair-resultant-finite/README.md).

## 1. The same common \(z\) is forced onto \(T=0\) in reduction

Over \(\mathbf F_{643}\) the stored **proper_gcd** is exactly
\[
 (w-1)^2(w-460)^9(w-515)^5
 (w^2+189w+232)(w^2-191w+422).
\tag{2}
\]
This is a multiplication identity with the actual stored degree-20
polynomial, not a guessed multiplicity from the displayed root
labels. Its ascending list is
\[
 (73,52,453,607,133,57,169,561,642,527,512,102,19,316,384,
                   201,563,225,479,354,1).
\]
Write \(H\) for the product of the two quadratics; its ascending
list is \((168,81,563,641,1)\). Both quadratic discriminants
reduce to \(71\), a nonsquare by quadratic reciprocity:
\(71,643\equiv3\pmod4\) and \(643\equiv4\pmod{71}\).
The factors are distinct. Thus each root \(\omega\) of \(H\)
has local order exactly one in (2), and is not in the base field.

At \(\omega\), the proper quadratic leader
\(\mathcal L=7h(-105w^2+130w-41)\) is nonzero.
Also \(Q\) has distinct roots. The constant coefficients of the
remainders of \(-105w^2+130w-41\) and
\(\operatorname{disc}_z(Q)/36=105w^3-234w^2+171w-41\)
on the two monic factors are respectively \((528,545)\)
and \((395,284)\), so neither polynomial vanishes there.
Here \(w,1-w,1+w,g,h,k,j\) are units because their possible
zeros are in the base field.

Set \(z_T=3\omega/(4j)\) and \(u_0=g\omega/(4j)\) using
the reduced \(g,h,k,j\). At this proposed branch
\(s=3u_0,\ p=3/2,\ b=2u_0^2,\ y=2u_0\) in reduction.
Indeed the reduced mask with \(s^2=(6-p)b\) becomes
\[
 28hjw+7kgw^2-8j^2=-245w^4+490w^3-333w^2+88w-8,
\]
whose monic reduction is \(H\). Thus \(Q(\omega,z_T)=0\).
At these test values \(T=0\), and the raw-6 denominator
\(1-3\omega+4u_0=(1-\omega)(1+\omega)/j\) is a unit.
Consequently \(K\) is a unit, by
\(3(1-\omega)K=P(1-3\omega+2y)\) and \(P=(3/2)h\).
Also \(D\) is a unit. The exact reduced polynomials are
\[
 S(X)=X^2(X-2u_0)^2/4,\qquad
 q(X)=X(X-u_0)(X-2u_0)^2 .
\]
For \(R_0=(1-\omega)/(1-3\omega+4u_0)\), the bracket in
\(F_w=\omega(\omega-2u_0)^2[\omega/4+(\omega-u_0)R_0]\)
vanishes: its numerator after multiplication by
\(4(1-3\omega+4u_0)\) is \(g\omega-4ju_0\).
Thus \(B_0=0\) from \(F_w=\omega B_0/(12KD)\), so
\(\rho_1=\rho_N=0\) in the cleared determinants, and indeed
both \(F_1,F_2\) vanish at this single \(z_T\).
This is the simultaneous zero/pole branch, not a legal
reduction of the divided formula for \(\rho\).

To exclude a **second** common \(z\), work over the algebraic
closure of \(\mathbf F_{643}\) with formal parameter \(t=w-\omega\).
The two distinct roots of the same \(Q\) lift to
\(z_1(t),z_2(t)\) in the complete power series ring, by the
nonzero derivative in \(z\) at each root. If both were common
roots at \(t=0\), each \(F_i(w,z_j(t))\) for \(i,j=1,2\)
would lie in \(t\) times that ring. Hence
\[
 \mathcal L^{13}
   (F_1(w,z_1(t))+\tau F_2(w,z_1(t)))
   (F_1(w,z_2(t))+\tau F_2(w,z_2(t)))
\]
would have **all three** \(\tau\) coefficients divisible by
\(t^2\). With the same two lifts these are
\((\mathcal L^3R_1,R_{12},R_2)\), and \(\mathcal L\) is
a unit. The stored proper gcd of those unscaled coefficients
would then have local order at least two, contradicting (2).
The actual finite \(z\) has to be the common root \(z_T\).
In particular \(p\) reduces to \(3/2\), although it is not
\(3/2\) in characteristic zero.

## 2. The near-row pole and zero cancel to an exact first-order term

Now work with the **actual** \(w\) in its valuation ring,
not a substitution of a lifted finite-field root. Put
\(\epsilon=p-3/2\ne0\), with \(v(\epsilon)>0\), and \(u=s/3\).
Write \(O(\epsilon^m)\) for an element of
\(\epsilon^m\mathcal O_v\). The original identities give
\[
 4ju=gw-(2/3)gh\epsilon,\qquad
 b=\frac{2u^2}{1-2\epsilon/9},\qquad
 y=\frac{2u}{1+2\epsilon/3}.
\]
Thus \(u-u_0(w)=-(gh/(6j))\epsilon\) exactly, where
\(u_0(w)=gw/(4j)\). Set \(L=w-u,\ M=w-2u,\ D_0=1-3w+4u\),
\(R_0=(1-w)/D_0\). Both \(D_0\) and the actual
\(D_R=1-3w+2y\) are units by their common reduction
\((1-\omega)(1+\omega)/j\). Consequently
\[
 \begin{aligned}
 B_b:=b-2u^2&=(4u^2/9)\epsilon+O(\epsilon^2),\\
 B_y:=y-2u&=-(4u/3)\epsilon+O(\epsilon^2),\\
 R_*-R_0&=-2R_0B_y/D_0+O(\epsilon^2).
 \end{aligned}
\]
These follow by rational subtraction in the actual ring and
\((1-v)^{-1}=1+v+v^2/(1-v)\) with unit \(1-v\).
Using \(S(w)=w^2 M^2/4+w^2B_b/2\) and
\(q(w)=w(LM+B_b)(M-B_y)\) therefore gives
\[
 \begin{split}
 F_w={}&wM^2\,[w/4+LR_0]
     +B_b[w^2/2+R_0wM]
     -B_y R_0 w L M(1+2M/D_0)+O(\epsilon^2),\\
 &\hspace{16mm}w/4+LR_0=(gw-4ju)/(4D_0)
                             =gh\epsilon/(6D_0).
 \end{split}
\]
The latter equality is exact, including the drift of \(u\).

In the coefficients of \(\epsilon\), replace \(u\) by \(u_0(w)\),
since this changes unit-denominator functions by \(O(\epsilon)\).
Let \(E=1-w\) and \(C=1+w\). The resulting values are
\(L=-wC/(4j),\ M=-3wE/(2j),\ D_0=EC/j,\ R_0=j/C\).
The three displayed terms of \(F_w/\epsilon\) then give,
respectively,
\[
  \frac{3w^3Egh}{8jC},\qquad
  -\frac{g^2w^4}{36jC},\qquad
  \frac{gw^4E}{8jC}.
\]
Equivalently the following is a **polynomial congruence in the actual \(w\)**:
\[
 36j(1+w)F_w
    -\epsilon\,g w^3[9(1-w)(3-4w)-g w]
                       \ \in\ \epsilon^2\mathcal O_v .
\tag{3}
\]
All quantities used to clear denominators here are units, and
the congruence is valid with arbitrary positive \(v(\epsilon)\).

Now \(3\theta+2=9/(4\epsilon)+7/2\), while
\(1/4+R_*\) reduces to \(g/[4(1+\omega)]\), a unit.
Thus the actual forced-root formula makes \(\rho\) integral
by (3). Substitution of the first-order coefficient gives
\[
 \overline{\rho}-\overline u
      =\frac{\omega[-1+28\omega-67\omega^2+42\omega^3]}
                     {4j(1-\omega)^2}.
\tag{4}
\]
For example before subtraction the correction to \(\omega\)
is \(\omega^2[9(1-\omega)(3-4\omega)-g\omega]/
[4j(1-\omega)^2]\). The cubic numerator in (4), without the
factor \(\omega\), has remainder constants \(175,92\) modulo
the two quadratics in (2). Thus the residue of \(\rho-u\)
is nonzero at every possible \(w\).

## 3. The actual earlier profiles contradict the collision

The residue \(\bar u=g\omega/(4j)\) is nonzero and cannot
lie in \(\mathbf F_{643}\). If it did, the polynomial
\(-7w^2+(5+8\bar u)w-4\bar u\) would be \(-7\) times the
monic irreducible \(w^2+a w+b\) of \(\omega\).
Comparing the two lower coefficients would give
\(5+14b=-7a\). For the first and second factors these
comparisons are \(38\) versus \(606\) and \(126\) versus \(51\),
respectively. It follows that both \(\bar u\) and \(2\bar u\)
are outside the base field. Every root of the normalized
nominal \(V\) is a base-field element, so \(V\) at either
of those two residues is a unit.

The original \(r,e\) are integral and their reductions are
the two distinct values \(\bar u,2\bar u\), by their sum
\(3\bar u\), product \(2\bar u^2\) and monic quadratic.
At the actual member reducing to \(\bar u\), \(S\) is a
unit by \(S(\bar u)=\bar u^4/4\) and \(x-\rho\) is a unit
by (4). Equation (1) therefore makes the common \(\eta\)
a unit. The other actual member, and the actual fifth donor
\(y\), both reduce to \(2\bar u\), where \(S\) vanishes.
Their differences from the now integral \(\rho\) are
integral, so (1) makes both nominal values nonunits,
a contradiction. This uses true row values with the same
scale; it does not identify the two physical rows or
require an additional raw-7 denominator.

## Fixed optional verification

Read the pinned existing single-role JSON and multiply back
(2) against its specific proper gcd, check the two quadratic
fields and the exact first coefficient in those fields using
dual numbers, then check the units in (4) and (1).
The checker does not solve a new determinant, scan residues,
run another role, or verify a guessed finite lift. Its scope
is the two stated irreducible factors. Run it only after
review, once with a five-second external cap. No checker
was run in preparing this packet.
