# Variable nonresonant forward horizon: active origin and exact matched-fifth veto

This sheet changes the literal forward horizon of the
\(F_8/R_4/S_8\) 20-stage chart to an arbitrary nonzero real
\(d\), off the scalar mesh. The actual eight forward rows
are scaled by \(d\), with normalized dense polynomials
mapped in degree \(j\) by \(d^{-j}\); they give true
\(H\subset B_5^d=X(X-d)P_3\) of dimension three and
actual \(B_6^d,B_7^d\). The true old four-row RK3 bank ends
at its literal matched reverse clock \(\rho\ne0\). Exactly
the four true reverse pairs are identified; no forward
label is fused. There are eight distinct real live scalar
labels \(y_i\), including origin, with scalar exactness
through eleven, and \(x_i=1-y_i\ne0,d\).
Weights can be signed, clocks exterior. Since origin is
on mesh, \(d\ne1\). Here require **nonresonance**
\(G_5(d)\ne0\), where \(G_5\) is the monic degree-five
orthogonal polynomial for \(X(1-X)\) on \([0,1]\), and
**actual cubic rank two**. This is not a full width-20
no-go. The ordinary fifth and later gates remain, and
no upper bound is asserted.

## Full-slot rank and the actual late sterile alternative

With \(s=1-d\), \(Q=\prod_i(Y-y_i)\) and
\(R_i=1/[\lambda_i x_i(x_i-d)Q'(y_i)]\), the
[actual rooted equations](../erk12-f8-r4-s8-forward-midpoint-rank-two-rhs)
before using the midpoint radical apply for all these \(d\).
They use the true unary endpoint \(I_dh\) and extra literal
leaf \(d\); the pure tests use \(B_6^d,B_7^d\) as before.
In particular \(K_h\) has pure moments
\(K_h(Y^j)=\rho^{j-1}E_h\), \(1\le j\le5\),
and the order-twelve affine/quadratic tests give
\[
 T_h(p)=K_h(Rp)+(I_dh/d)p(s)/Q(s),\quad
 T_h(Y)=\rho T_h(1),\quad T_h(Y^2)=\rho^2 T_h(1).
\]
All eight \(R_i\) are real nonzero, including \(R_0\).

The diagonal form on the seven nonzero labels with
\(\mu_i=\lambda_i y_i x_i(x_i-d)\) restricts on degree at
most four to the continuous form with weight
\(X(1-X)(X-d)\), by actual signed quadrature through
degree \(3+4+4=11\). A nonzero kernel polynomial \(q\)
would make \((X-d)q\) a nonzero multiple of \(G_5\);
nonresonance prevents it. The punctured two-dimensional
orthogonal complement is therefore \(R P_1\), by
distinct-node interpolation as in the
[midpoint rank proof](../erk12-f8-r4-s8-forward-midpoint-radical),
but now meets \(P_4\) only at zero. In the full eight-slot
span, \(R P_2\cap YP_4=\{0\}\): the actual origin first
forces the polynomial in \(R P_2\) to vanish at zero,
then division only at the seven nonzero sites reduces
to that zero punctured intersection. Hence the five
\(Y P_4\) tests and three \(R P_2\) tests determine every
full-slot covector. No positive quadrature weight is used.

If \(E_H\) were identically zero, cubic rank two would
give \(T_H=0\). Pick a nonzero \(h\in H\) with
\(I_dh=0\) and \(h(x_{\rm last})=0\), possible because
\(H\) has dimension three. The eight tests then force
\(K_h=0\). Causality of the scalar matrix \(\Gamma\),
and its last two transpose entries, give
\(I_{x_{\rm last}}h=I_{x_{\rm pen}}h=0\); for the
penultimate entry the only incoming term is a multiple
of \(h(x_{\rm last})=0\). The polynomial \(I_Xh\), of
degree at most six, already has double roots at \(0,d\)
and \(x_{\rm last}\), and now also has a root at the
distinct \(x_{\rm pen}\). The off-mesh, nonzero and
distinct guards ensure they are different. This is a
contradiction. Thus \(E_H\) is genuinely live.

The original two cubic and quartic paired equations
therefore give one true nonzero \(\chi\) with
\(p_{f,v}(\rho)=\chi I_\rho f\), \(A_v+\rho B_v=\chi I_\rho v\)
and \(T_h(1)=-E_h/(\rho\chi)\).
The actual matched observation is \((1+\chi R_\rho)f(\rho)\).
If **sterile on this repaired data**, equivalently
\(\chi=-1/R_\rho\), the eight tests imply
\[
                K_h=(E_h/\rho)e_\rho\quad\text{on }\ker I_d .
\]
Indeed for pure moments this follows from the paid
\(\rho^{j-1}E_h\), and for \(R P_2\) from the exact
paired RHS just displayed. If \(\rho\) is not among the
last two scalar rows, this support condition gives the
same contradiction using the actual last and penultimate
entries, with \(h\) chosen as above. Thus a sterile matched
receiver is forced into those last two; we did **not**
assume it nonsterile or delete a physical stage.

## Zero-third chronology and the two live affine slopes

For nonsterile matching the
[exact placement packet](../erk12-f8-r4-s8-forward-midpoint-origin-placement)
applies verbatim to the local rank-two cubic/quartic read
formulas. It is independent of the physical \(d\) after
the actual common \(\chi\) is earned. The origin cannot
be first or after third, and the origin-second case
would force a fourth matched stage, where it contradicts
the original two minors. In the sterile case here that
same local analysis is valid up to fourth: the matched
stage is among the last two, so none of the first four
is matched, and the fourth equation in the origin-second
case would require that forbidden match. In both cases
only the physical schedule with first four local clocks
\(\ell,t,0,w\) remains, where
\[
 t=\ell/(1+\ell),\quad w=(2k/3)t,\quad k=\pm\sqrt3 ,
\]
with the same true \(r=R_t/R_\ell,c=\chi R_\ell\)
and \(q_w=R_w/R_\ell\) as in the placement packet.
The first-half and singular \(D_k=0\) cases are accounted
for there. No early matching clock is silently skipped.

Return to physical coordinates with \(h=\rho/(1+\ell)\).
The four fixed sites \(y_\rho,y_\ell,y_t,y_w\) are exactly
those of the earlier signed nodal block. Its degree-eleven
moment condition is \(F=0\), with the same true
\(\Delta\ne0\) from a degree-nine Vandermonde pairing,
and Cramer cardinals \(N_i=\Delta\lambda_i Q'(y_i)\)
independent of the forward horizon. Let
\(C_i=(1-y_i)N_i\), all nonzero, so the true scalar
denominator is \(D_i(s)=(s-y_i)C_i\). Put
\[
 L_1=(1+\ell)^3,\quad R_1=2\ell+1,\quad
 L_2=3(4+k)(1+\ell)^3[13\ell^2+(23+4k)\ell+13],\quad
 R_2=52(2\ell+1)(5\ell^2+12\ell+5).
\]
For \(i=1,2\) let \(j=t,w\) respectively. The exact
two ratios are \(s J_i=B_i\), with
\(J_i=L_i C_\ell-R_i C_j\) and
\(B_i=L_i y_\ell C_\ell-R_i y_j C_j\).
The zero-slope case is impossible, not merely dropped:
\[
             B_i-y_j J_i=L_i C_\ell(y_\ell-y_j)\ne0 .
\]
Thus a physical solution must have both slopes live,
\(s=B_1/J_1\), and
\[
            F=0,\qquad J=J_2 B_1-J_1 B_2=0 .
\]
The signed horizons and off-mesh guards after substituting
this \(s\) still have to be met. The degrees in
\((\ell,h)\) are \(F:(20,16),J:(39,27)\); nothing
requires a positive node order.

## Original matched fifth is impossible

At the fifth receiver the earlier true corrected
quartic observations, after eliminating the first
scalar-only direction, are \(U_t,U_0,U_w\).
For the true quartics of zero constant their joint kernel
is one-dimensional, and has a unique \(f_*\) with
\[
 f_*(1)=1,\quad f_*(\ell)=-c\ell,\quad
 f_*(t)=-c r t,\quad f_*(w)=-c q_w w .
\]
Indeed \(U_0/q_0=-[e_\ell+c\ell e_1]/(1-\ell)\)
with \(q_0\ne0\), and substituting this into \(U_t,U_w\)
gives the other two evaluations. Their four nonzero
distinct evaluation sites give a unique quartic with
zero constant, by a true Vandermonde solve. The code
constructs it directly as \(Y\) times the ordinary
cubic interpolant, not a nominal replacement for data.

If fifth is the actual match, it is not sterile (that
could only occur in the last two), so its original
quartic compatibility conjunct gives \(I_1 f_*=0\).
The exact monic numerator of this integral is
\[
 M(\ell)=\ell^3+(204+39k)\ell^2/115
                 +(142+17k)\ell/115+(39-k)/115 .
\]
The monic denominator is \((\ell+1/2)D_k(\ell)\),
already guarded. No sign of \(\ell\) is assumed.
Both split places of \(p=1000000007\) preserve the
true \(h\)-degrees \(16,27\) of \(F,J\).
The fixed-size \(h\)-resultant is then computed modulo
\(p\); its modular \(\ell\)-degree is 708 in each place.
If \(F,J\) have an actual finite common \(h\) at a
specialized \(\ell\), then their fixed-size determinant
vanishes even at a specialized degree drop. All input
denominators are checked at \(p\), and \(M\) is monic,
so the determinant of multiplication by that resultant
in the rank-three quotient by \(M\) reduces to the
explicit residue-field determinant. It is nonzero at
both places. Therefore the class is a unit in
\(\mathbb Q(\sqrt3)[\ell]/(M)\) and there is no common
characteristic-zero \(\ell\). This proof does not
demand preservation of the \(\ell\)-degree of the
whole resultant or reduce a hypothesized real solution.

## Ordinary fifth: genuine remaining constraint

If fifth is not the match, its physical \(y=\rho v\)
is one of the three roots of the actual \(H_3\).
The same \(f_*\) now gives the original constraint
\[
             D_v(s)I_v f_*-D_\ell(s)V_v f_*=0 ,
\]
with \(V_v\) the actual first-two/matching three-point
repair interpolation in the placement packet, and
\(D_v(s)\) built at the actual new node by the signed
cardinal, not from a nominal evaluation. Neither
\(I_v f_*\) nor \(V_v f_*\) is divided out. These two
ordinary-fifth equations, along with \(F,J\), remain
open in this sheet. Additional high-order compatibility
and construction would still be needed at a survivor.

## Replay

Python 3, SymPy and python-flint. The earlier sibling's
original exact nodal source is immutable and digest-pinned.

~~~sh
set -o pipefail
PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python3 varying.py | cmp - varying.log
sha256sum -c MANIFEST.sha256
~~~
