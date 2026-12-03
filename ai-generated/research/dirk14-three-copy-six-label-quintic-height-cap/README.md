# The degree-five six-label unequal return is impossible

This closes the remaining degree-five branch of the
[six-label earlier-height gate](../dirk14-three-copy-six-label-quartic-height-cap/README.md).
It assumes the literal six scalar and three marked reads
with their stated degree bounds. The first unequal
proper return has exactly six available numerical labels,
including zero, and the repeated label is scaled to \(1\).
All original-copy placements and the polar cases are
included. No conclusion is made for a first unequal
return with seven or more numerical labels.

## The actual return forces a common primitive

Let \(F\) be the monic prior six-label hull, \(r\) the
actual prior height polynomial of degree five, and
\(a_5=[Y^5]r\ne0\). Define
\[
 r_j=(Y^j r)\bmod F,\quad
 \rho=[Y^5]r_1/a_5,\quad e=r_1-\rho r .
\]
Then \(e\in P_4\),
\[
 a_5 F=(Y-\rho)r-e,\qquad r_2-\rho r_1=Ye.
\]
These are polynomial identities from the same original
literal inputs, not independent cofactor assumptions.

Let \(U_0=T_0-\mathcal P(r)\in P_3\), and put
\[
 U_e=T_1-\rho T_0-\mathcal P(e)\in P_2,\qquad
 U_{Ye}=T_2-\rho T_1-\mathcal P(Ye)\in P_3 .
\]
Before the return the actual equations give
\(Jr=rU_0\), \(Je=rU_e\), \(J(Ye)=rU_{Ye}\) **on
the six actual labels**. Consequently
\((Y-\rho)Je-U_e e\) vanishes on \(F\) and has degree
at most six; denote its constant multiplier of \(F\)
by \(a_5c\). This implies
\[
       (Y-\rho)(Je-cr)=(U_e-c)e.                            \tag{1}
\]
Even at the scalar polar \(F(\rho)=0\) one has
\(U_e(\rho)=c\). Indeed, if \(F(\rho)\ne0\), \(e(\rho)\ne0\)
and this follows by evaluation in (1). If \(F(\rho)=0\),
write \(e=(Y-\rho)h\), cancel the polynomial factor in
(1), and use the **actual** equality \(Je(\rho)=r(\rho)U_e(\rho)\).
It gives
\[
 (U_e(\rho)-c)(r(\rho)-h(\rho))=0.
\]
The second factor is \(a_5F'(\rho)\ne0\), because the
prior numerical labels are distinct. Thus in both
cases
\[
       \ell=(U_e-c)/(Y-\rho)\in P_1,\qquad Je=\ell e+c r .
                                                               \tag{2}
\]

The exceptional polynomial \(e\equiv0\) is not a
possible prior prefix. It would give
\(r=a_5 F/(Y-\rho)\), hence height zero at each
prior numerical label except possibly \(\rho\).
At the origin the height is zero, and the first
proper trapezoid has nonzero height, so \(\rho\)
must be the first proper label. At the second
fresh proper label \(u\), height zero would make
both scalar primitive tests of \(Y(Y-\rho)(Y-u)\)
and \(Y^2(Y-\rho)(Y-u)\) pure. Those inputs vanish
on all of its true available donors. Their
primitives at \(u\) are \(u^3(2\rho-u)/12\) and
\(u^4(5\rho-3u)/60\), with no common nonzero
root when \(\rho\ne0\).

Put \(\kappa=1+\ell'\) and \(R=J^2e\ne0\).
Integrating (2) gives
\[
 \kappa J(Ye)=(Y-\ell(0))Je-c Jr.
\]
To transfer this to the ratio polynomials, there are
at least four live prior **proper heights**: at any
zero prior proper height, \(r,e,Je,J(Ye)\) vanish
there, so \(R,R',R''\) vanish there. Since \(R\)
already has a triple origin and degree at most six,
at most one proper height can be zero. Thus the
cubic or lower ratios agree at four distinct sites,
giving the exact polynomial identity
\[
 \kappa U_{Ye}=(Y-\ell(0))U_e-cU_0 .                       \tag{3}
\]

At the unequal return, the two literal rows at \(1\)
give the original ratio conditions
\[
       U_0(1)=d,\quad U_e(1)=U_{Ye}(1)=(1-\rho)d
\]
for the actual self \(d\). They are obtained by
subtracting the two original mark equations at \(1\),
dividing only by their nonzero height difference.
Now (3) gives \(dU_e(1)=(1-\rho)d^2=0\). The case
\(\rho=1\) is itself impossible: then \(c=U_e(1)=0\)
and \(e(1)=0\), but (2) with \(c=0\) would make
\(e\) a nonzero monomial with root only at \(0\).
In fact \(c\ne0\) also when \(\rho\ne1\): then \(d=0\)
and the old primitive \(Je(1)=0\), impossible for
such a monomial. The monomial conclusion follows
by differentiating \(Je=\ell e\) and comparing
coefficients around the root of the affine \(\ell\),
using \(e(0)=0\). No stage self or \(\kappa\) has been
divided by.

## Recover the fixed Jacobi primitive shape

We have \(d=0\), \(U_e(1)=0\), and \(R(1)=R'(1)=0\)
from the old actual primitives. Also \(\deg e=4\)
by (2), since \(c r\) has degree five. The identity
\[
       a_5c F=(Y-\rho)R'-U_e R''
\]
and the simple actual roots \(0,1\) force \(R\)
to have exact orders three at \(0\), two at \(1\).
A higher order at either site would give a double
root of \(F\): at \(1\) use \(U_e(1)=0\).
In particular all five prior proper heights are live,
since an additional zero height would give another
triple root of \(R\).

The actual ratio of \(R=YJe-J(Ye)\) at the six rows
is \(YU_e-U_{Ye}\in P_3\). The difference from
multiplication by \(r\) is \(F\) times a polynomial
of degree at most two. Using \(a_5 F=(Y-\rho)r-e\),
this gives \(R=Lr+B e\) with \(B\in P_2\) and
\(L\in P_1\): any higher coefficient of \(L\) would
give a degree beyond six, since \(B e\) has degree
at most six. Substitute \(r=(R'-\ell R'')/c\)
from (2). Then \(R=A_2R''+B_1R'\) with
\(A_2\in P_2,B_1\in P_1\). As in the quartic-height
proof, the exact origin and repeated-root orders give
\(A_2=Y(Y-1)/12,\ B_1=(2-3Y)/12\). The degree-six
solution with those orders is uniquely
\(R=\alpha P_*\), \(\alpha\ne0\), where
\[
 P_*=Y^3(Y-1)^2(1-7Y/4),\qquad
 r=(\alpha/c)r_*,\quad r_*=P_*'-\ell P_*''.
\]
Write \(\ell=l+mY\) and
\(c=(\rho-1)(l+m)\). Thus \(5m-1\ne0\), since
\([Y^5]r_*=(21/2)(5m-1)\), and \(l+m\ne0\).
For the scalar shape write
\[
 F=Y(Y-1)R_4,\qquad
 R_4=\frac{(Y-\rho)r_*-cP_*''}{[Y^5]r_*\,Y(Y-1)} .
\]
The four exterior roots are simple and all proper
heights \(r_*\) are live. At those proper sites, and
also \(1\), the polynomial \(U_0\) is uniquely
recovered as
\[
 V_*=\frac{Y(Y-1)(Y-\rho)}{12}+\frac{2-3Y}{12}U_e,\qquad
 U_0=\frac{(1+m)V_*-\ell U_e}{c}.
\]
Indeed \(P_*''/r_*=(Y-\rho)/c\) and
\(P_*'/r_*=U_e/c\) on those sites; use the differential
identity for \(P_*\) and
\(Jr_*=(1+m)P_*-\ell P_*'\).
These interpolation equalities also hold at the
polar because they do not divide by \(Y-\rho\).

## The original chronological scalar tests forbid the shape

Absorb the factor \(\alpha/c\) into the original
scalar correction map, writing
\(\widetilde{\mathcal P}=(\alpha/c)\mathcal P\).
For the literal first \(j\) numerical proper labels
let \(W_j\) be their monic hull. As in the earlier
cap, \(\widetilde{\mathcal P}(YW_j)\) is exactly
the degree-\((j-1)\) interpolation of
\(-J(YW_j)/r_*\) when \(j=3,4\). It comes from
the blind scalar input on those original available
donors, including every earlier actual copy if
present. Write \(L_j\) for this interpolation and
\(s_4=-[Y^3]W_4\). The cubic and quadratic
necessities for the genuine affine \(T_0\) are
\[
 \begin{split}
 [Y^3]U_0+[Y^5]r_*[Y^3]L_4&=0,\\
 [Y^2]U_0+[Y^5]r_*[Y^2]L_4+
    ([Y^4]r_*+s_4[Y^5]r_*)[Y^2]L_3&=0 .
 \end{split}                                               \tag{4}
\]
The \(s_4\) term is from the \(Y^4\) coefficient of
\(YW_4\); all lower scalar corrections have degree
at most one.

If the first four proper labels include \(1\), let
\(u\) be their omitted exterior and
\(W_4=(Y-1)R_4/(Y-u)\). The first debt in (4) is
\[
             -\frac{21u(5m-1)(u-1)^2}{4r_*(u)}.
\]
If those four omit \(1\), they are all exterior; let
\(u\) be the omitted exterior of the first three, so
\(W_4=R_4,\ W_3=R_4/(Y-u)\). The first debt is
then identically zero and the second debt in (4)
is
\[
             -\frac{7u(\rho-1)(5m-1)(u-1)^2}{4r_*(u)}.
\]
Both are strictly nonzero under the true separated
proper and live degree-five guards.

The replay checks these identities over the exterior
root relation by using generic polynomial division.
For clarity, this does not discard a real point where
the eliminated coefficient vanishes. Put
\[
 h(u)=35u^3-60u^2+30u-4,\quad q_2(u)=7u^2-8u+2.
\]
The true relation \(R_4(u)=0\) is
\[
 (l+m(1-\rho+u))h(u)-(u-\rho)u q_2(u)=0 .
\]
It is a primitive linear polynomial in \(l\), since
\(h\) is coprime to \(u q_2\) and \(u-\rho\), hence
irreducible. A rational identity verified on its
generic fraction field therefore gives the
cross-multiplied polynomial identity on the whole
relation. The original interpolation denominators
are live there whenever the proper labels are
separated and their literal heights are live
(invert multiplication by \(r_*\) modulo \(W_j\)).
The two final debt denominators use only that same
actual height \(r_*(u)\), not \(h(u)\) or \(u-\rho\).
In fact on this relation
\[
 r_*(u)=\tfrac32 u(\rho-1)\{m h(u)-u q_2(u)\},
\]
also when \(u=\rho\) and \(h(u)=0\).
This accounts for the polar exterior and the polar
origin without omitting any real branch.

Together with the earlier height-degree cap this
excludes the first unequal proper return after
exactly six numerical donors for these original low
laws. It does not assert the full twenty-stage
bound or rule out later returns.

## Replay

The exact symbolic replay checks both chronological
debts from the original cardinal interpolation and
the primitive exterior equation underlying clearance
of the generic elimination.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
