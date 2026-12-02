# All three first fifth debts force a rank loss, with a real rank-two continuation

Keep the genuinely rough \(s\) cubic mode of the
[exact order-ten entrance](../erk12-f8-two-old-eleven-scalar-rough-s-ten),
the eleven distinct live scalar labels, true \(p\) aggregate,
and actual chronology \(p_1,s,p_2,u,t,r\).
This note has two conclusions:

- With nonzero actual pooled \(p\leftarrow s\), paying the
  three original first fifth debts at \(r\) forces the
  three earlier \(s,u,t\) donors to be rank deficient.
- A specific signed real rank-two fibre really pays these
  debts at \(r\), and \(r\) restores a third independent donor
  for the next scalar row.

This is neither a global stage lower bound nor a full
order-eleven/twelve tableau.

## True fifth inputs and removal of the lower gauges

Use local \(p=1\), physical \(X=xy\), and write \(R=r_{\rm phys}/x\)
for the local \(r\) clock. Set \(D_0=Y(Y-1)\) and
\(G_i=C_G(y_i-1)/g_i\), \(C_G=g_s/(s-1)\).
The actual new cubic input \(\omega\) equals \(G_i\) on
the scalar rows and is zero on \(0,a,p_1,p_2\).
The normalized three grade-four primitive profiles are
\((F_B,F_D,0)+\Gamma(yD_0,D_0,G)\), modulo the already paid
cofactor-affine terms, with \(F_B=y^3/3-y^4/4\),
\(F_D=y^2/2-y^3/3\). Let \(\epsilon\) be the actual pooled
\(p\leftarrow s\) and \(k\) the actual \(u\leftarrow s\).
Write \(\ell_p,\ell_u\) for the quadratic cardinal functions
at \(p,u\) in the three-node interpolation on \(p,s,u\).
Subtracting
\[
        \delta_i=\frac{\epsilon g_p\ell_p(y_i)+k g_u\ell_u(y_i)}{g_i}
\]
from only the \(s\) tap removes both gauges in the grade-four
target. This works even if the three later donor columns
are dependent, because the change is in the literal \(s\)
column. Call the resulting true chronological coefficient
array \(\Gamma^0\); its first three rows have no unshared
tap and \(\Gamma^0G=0\) through \(r\).

There are three genuine additional fifth inputs. Together
with already paid lower profiles they give
\[
 \begin{split}
 &F_5+\Gamma(Y^2D_0),\qquad F_5=y^4/4-y^5/5,\\
 &\Gamma(YG),\\
 &\epsilon I_y\chi+\Gamma(\psi-\epsilon\chi),
       \qquad \psi=L\omega,\quad \chi=Y(Y-a)/(1-a).
 \end{split}
\]
For the first, start with actual \(L(Y^4)\) and subtract
the original \((1+a+a^2)Y^2-a(1+a)Y\) interpolant on
\(0,a,p_1,p_2\); the two already paid fourth sources remove
the lower factors, leaving precisely \(Y^2D_0\).
For the second, \(Y\omega\) is zero on those four old
coordinates. For the third, \(\psi\) on the original
four equals \(\epsilon\chi-\epsilon(Y-a)d/((1-a)d_1)\)
by the actual opposite \(p\) defects. The dirty and lower
cubic terms in its new primitive are already paid.
The genuine fourth frame is spanned by \(1,Y,\ldots,Y^4,d,Yd,
\omega,Y\omega,\psi\) when \(\epsilon\ne0\): on the scalar
rows the last three span \(RP_2\), since the first two
vanish at \(p\), while \(\psi_p=\epsilon\).
The raw old \(a,p\) differences are represented by \(d,Yd\).
These are actual word-span identities; the reverse endpoints
are silent as columns.

The first two fifth cubic-interpolation defects do not
depend on either gauge since a change in the \(s\) column
is in \(RP_2\). In the third, \(\psi=\delta\) on the scalar
rows, and \(\psi_s=0\). Products involving the changed
\(s\) coefficient and \(-\epsilon\chi(s)\) are in \(RP_2\).
The \(k\) part \(\delta_k\) is a multiple of \((Y-s)G\);
once the genuine \(YG\) fifth condition is paid,
\(\Gamma^0\delta_k\) is also paid. Finally
\(\chi=Y+D_0/(1-a)\), and
\(I_yD_0-\Gamma^0D_0=-(F_D+\Gamma^0D_0)\) is a paid
quadratic profile. Hence the last actual unscaled debt,
after dividing by the retained \(\epsilon\), is precisely
the cubic-interpolation error of
\(y^2/2+\Gamma^0(\delta_\epsilon-Y)\), with
\(\delta_\epsilon=g_p\ell_p/g_i\) denoting the unit gauge.
It is independent of the matched old \(a\).
No conclusion is asserted for \(\epsilon=0\), where this
choice of fourth basis is not valid.

## Exact four moment rows and forced loss of the s,u,t rank

Set \(E_3(Y)=(Y-1)(Y-s)(Y-u)\). For \(i=t,r\) write
\(c_i=g_i\Gamma_i^0/E_3(y_i)\) on the donor coordinates
\(s,u,t\) (pad \(c_t\) by zero). Both \(c_iG=0\).
The actual \(YG\) fifth payment gives
\((c_r-c_t)(YG)=0\). Since \(s,u,t\) are distinct and all
\(G_j\) there are live,
\[
 c_r-c_t=\kappa w,\qquad
 w_j=\frac{1}{G_j\prod_{k\ne j}(y_j-y_k)}.
\]
Write \(N=E_5 K W_4\) in physical units, where \(E_5\) has
the five actual early nonendpoint roots, \(K=X(X-1)\),
and \(W_4\) is monic of degree four. Put
\(\mu_j=\int_0^1 (X/x)^j K(X)W_4(X)\,dX\).
For \(k=0,1,2\) let
\[
 A_k=\frac{\mu_{k+2}}{k+2}-\frac{\mu_{k+3}}{k+3},\qquad
 B_k=\mu_{k+3}-(1+R)\mu_{k+2}+R\mu_{k+1}.
\]
The original \(D_0,YD_0,Y^2D_0\) responses at \(t,r\)
then require \(A_k=\eta B_k\), with
\(\eta=-\kappa/((R-t)C_G)\).
These are actual divided differences of cofactor-weighted
primitives: the difference of the fourth-node divided
differences at \(r,t\) equals \((R-t)x^4 A_k\).
For \(w\cdot Y^kD_0\), the actual \(s,u,t\) cofactor
divided difference equals \(x^4B_k/C_G\).
Interpolation remainders of the needed degrees are a
constant times the corresponding nodal factor and are
canceled by \(\int N=0\).

The last remaining affine source uses
\(w\cdot(\delta_\epsilon-Y)\). Its true cardinal identity is
\[
 w\cdot(\delta_\epsilon-Y)
   =-\frac{1}{C_G}\bigl(DD_{p,s,u,t}g+DD_{s,u,t}g\bigr)
   =-\frac{x^4}{C_G}(\mu_2-R\mu_1).
\]
The first equality follows from the actual \(p\) cardinal:
it vanishes at \(s,u\), and only contributes at \(t\),
while \(Y/(Y-1)=1+1/(Y-1)\). In the second, use the real
cofactor partial fractions and
\(N/E_{s,u,t}=(X-x)N/E_{p,s,u,t}\), including their
local-to-physical divided difference powers. Thus the last
necessary and sufficient first-fifth scalar row is
\[
                     \mu_2/2+\eta(\mu_2-R\mu_1)=0 .
\]
Together with \(A_k=\eta B_k\), these are four monic
coefficient rows on \(W_4\), independent of \(s,u,t,a\).
No inverse of the \(s,u,t\) donor matrix was used.

For the generic ratio normalize \(\mu_2=1\).
The equations give
\[
 \mu_1=(\eta+1/2)/(\eta R),\quad
 \mu_3=\eta R/(\eta+1/3),\quad
 \mu_{k+3}=
 \frac{(1/(k+2)+\eta(1+R))\mu_{k+2}-\eta R\mu_{k+1}}
      {1/(k+3)+\eta}\quad(k=1,2).
\]
If \(\eta\) avoids \(0,-1/3,-1/4,-1/5\) and \(\mu_2=0\),
the same original equations give \(\mu_1=\cdots=\mu_5=0\),
hence every relevant cofactor has zero genuine mass:
by \(\int N=0\),
\(y_i g_i/x^4=\int Y\,E_{5,\mathrm{local}}(Y)/(Y-y_i)\,K W_4\).
Thus no allowed case is lost by the normalization here.

In the generic normalization the actual t-gate, divided
only by its nonzero distinct factors, is proportional to
\((R-t)\mathcal Q\), while the cleared actual donor determinant
is proportional to \((\eta+1)(s-t)(s-u)(t-u)\mathcal Q\), where
\[
 \mathcal Q=6 R^2\eta^2-24 R\eta^2-6 R\eta+20\eta^2+9\eta+1 .
\]
The exact fractions and positive powers are verified in
the symbolic script: use the true linear t gate
\((B_1-tB_0)A_t-(B_2-tB_1)D_t\) and
\(z_j=y_jg_j/x^4\). The donor determinant is the one
from \(1/z_j\) as a function of \(y_j\), not any nominal
three-by-three rank count. Indeed \(G_j/D_0(y_j)=C_G/(y_jg_j)\).
After clearing its nonzero denominators the actual numerator
is the stated alternating sum of \(z_s,z_u,z_t\) products.
Since \(t\ne R\), the actual donors cannot have rank three.

The four excluded ratios are checked in the original
homogeneous equations, in \((\mu_1,\ldots,\mu_5)\).
Their possible nonzero moment directions are respectively
\((1,0,0,0,0)\), \((0,0,1,4R,10R^2)\),
\((0,0,0,1,5R)\), and \((0,0,0,0,1)\).
At \(0,-1/5\) the actual donor determinant is zero.
At \(-1/3,-1/4\) the actual t gate is a nonzero factor
times \(R-t\); the factor \(3R^2-3R+1\) in the former
case is strictly positive over the reals.
Thus the rank-three exclusion includes all real ratios,
under the retained liveness, distinctness and \(\epsilon\)
guards. The actual \(s,u\) minor is still live.

## Exact constructive rank-two fibre

Set physical \(p=.2,s=.1,u=.16,r=.55\), and take the
positive root \(\eta=(\sqrt{3760}-60)/10\) of
\(5\eta^2+60\eta-8=0\).
The four above coefficient rows are solved by exact
homogeneous minors, with nonzero monic pivot.
The actual nodal moment \(\int N=0\) then solves \(t\)
by its nonzero affine denominator. The original t gate
is checked by exact polynomial division at the chosen
quadratic, not by approximate rank criteria.
The physical \(t\) is near \(0.880646408732067\).
The four disjoint real \(W_4\) roots are near
\(0.271846,0.496047,0.731888,0.914250\), with the first
as old \(a_{\rm phys}\).
All eleven gaps exceed \(0.03\), and every signed mass
has absolute value \(>4.94\cdot10^{-4}\).

At \(r\), do not invert the singular rank-two matrix.
Use the original \(c_r=c_t-(R-t)C_G\eta w\), and then
restore \(\delta_r\) to the actual \(s\) tap.
The actual local \(r\) taps are near
\(-1113.067683152,321.6293827932,0.014676852564\).
All are finite and the literal third grade-four action
and three original fifth constraints follow from the
exact moment identities. The independent chronological
replay reconstructs eight real strict rows, all six
lower, eight cubic, sixteen fourth and thirty-two fifth
original words at the five relevant scalar labels.
The exact cofactor and moment derivation proves the
equalities; outward checks bind the original rows and
compare the actual word values. Genuine cubic rank
is six through \(t\) and seven through \(r\).
The true \(s,u,r\) donor determinant is nonzero (about
\(0.380396\)), so this is a real entrance to a next
higher recipient, not an obstruction to rank-two
continuation. No later fifth row is paid here.

## Replay

Python 3, python-flint and SymPy.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B fifth_rank.py | cmp - rank.log
python3 -B ranktwo_literal.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
