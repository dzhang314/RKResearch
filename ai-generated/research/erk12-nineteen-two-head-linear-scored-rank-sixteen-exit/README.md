# The scored rank-sixteen eighth room is excluded by two exact four-detector identities

**Result.** In real strict nineteen-stage ordinary order-twelve ERK
with the protected aligned full-spread \((r,q)=(2,3)\) nonneutral
flags and nonzero linear marker \(Q(X)=\lambda X\), the actual \(E_8\)
cannot have rank sixteen. This result joins the
[dead last-detector exclusion](../erk12-nineteen-two-head-linear-dead-detector-hermite/README.md)
with the scored exit below. The invariant \(E_8=\mathcal H\) and
any other rank-seventeen eighth room are not excluded here.
The general real ERK12 interval stays **19–21**.

Use grade equal to rooted size minus one, \(C=\operatorname{diag}(c)\),
\(Y=I-C\), and the original protected flags
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),
 \quad F_6=F_5+CF_5,\quad
 (\dim L_4,\dim L_5;r,q)=(4,5;2,3),\quad BF_6\not\subset K .
\]
Here \(K\) is the invariant part of \(L_5=\operatorname{Ann}E_6\),
\(B=\operatorname{diag}(b)\), and \(\mathcal H=K^\perp\).
In the presumed rank-sixteen case the dead-detector result gives a
genuinely scored nonunit last retained detector in either original
placement. Therefore the
[actual neutral tap clear](../erk12-nineteen-two-head-linear-neutral-tap-clear/README.md)
puts the tableau in the same protected chart with
\[
 (m,j)=(16,17),\qquad A_{17,16}=0,\qquad L_3=K+\mathbb R s .
\]
All scalar tests below concern that actual normalized tableau,
not a nominal reversal or a shortened ordinary tableau.

## 1. The literal four-detector data and the third-last clock

Write \(u=Y_{16}\), \(v=Y_{15}\), \(p=Y_{14}\), \(q=Y_{13}\).
The four labels are pairwise distinct physical detector clocks,
and the normalized \(s\)-reads there are nonzero. Set
\[
 f_i=\bar b_i/s_i,\qquad
 U=f_{16}u^2,\quad V=f_{15}v^2,\quad W=f_{14}p^2 .
\]
The compensated ordinary comparison row \(\bar b\) and \(s\)
both have zero reads at 17 and 18, \(s_T=0\) at the literal
unit terminal, and the terminal's positive \(Y\)-marks vanish.
By the
[paid scored ladder](../erk12-nineteen-two-head-linear-scored-rank-sixteen-ladder/README.md),
\(U,V,u,v\) are nonzero and \(Uu+V(2v-3u)\ne0\).
Use its two true folded defects and its actual cubic defect,
with \(q_0=s(Y-uI)\):
\[
\begin{aligned}
 \bar bYA-\bar bY^2/2&=-Us/2-D_1q_0,\\
 \bar bY^2A-\bar bY^3/3&=-Uu\,s/3-D_2q_0,\\
 \bar bP_3(Y)A-\bar bJP_3(Y)&=-V(v-u)q_0/4,\\
 P_3(X)&=X(X-u)(X-u/2),\qquad JP_3(X)=X^2(X-u)^2/4 .
\end{aligned}
\]
These are exact full *rows* at their paid true grades, not
formal fits on distinct-clock samples. The actual neutral
normalization gave \(sA=\nu q_0\) and
\(q_0A=\omega q_0(Y-vI)\).

For two of the four actual detector positions use the tap
notation \(a_{ij}=s_i A_{ij}/s_j\).
Let \(\mathfrak a=a_{15,14}\), \(d=v-u\),
\(\Delta=V-U\), and \(B_0=V/v-U/u\).
At 15, \(sA\) gives the actual \(a_{16,15}=\nu d\).
The first two displayed defects then give
\[
 D_1+\nu U/u=\frac{\Delta}{2d},\qquad
 D_2+\nu U=\frac{vV-uU}{3d}.
\]
At 14 the only possible feeding retained rows are 15 and 16.
Use their total \(a_{15,14}+a_{16,14}=\nu(p-u)\)
from \(sA\) and the cubic's zero source at \(u\).
The three exact resulting identities are
\[
\begin{aligned}
 W&=U+\Delta(p-u)/d+2B_0\mathfrak a,\\
 pW&=uU+(vV-uU)(p-u)/d+3\Delta\mathfrak a,\\
 W(p-u)^2&=Vd(p-u)+4(V/v)d(v-u/2)\mathfrak a .
\end{aligned}                                                       \tag{1}
\]
For a check on the elimination, let
\(\tau=d\mathfrak a/((p-u)(p-v))\), an allowed division by
distinct actual clocks. Subtract \(p\) times the first
identity from the second and substitute the first into
the third. This yields
\[
 (2pB_0-3\Delta)\tau=-\Delta,\qquad
 [4(V/v)d(v-u/2)-2B_0(p-u)^2]\tau=Vd+\Delta(p-u).
\]
The second-degree terms in their determinant cancel.
The remaining affine equation is
\[
 p\left[(U-V)^2+\frac{2UV(u-v)^2}{uv}\right]
                         =(U-V)(uU-vV).                         \tag{2}
\]
Its coefficient is nonzero at an actual solution: if the
right side is zero, \(U=V\) gives the nonzero coefficient
\(2U^2(u-v)^2/(uv)\), and \(uU=vV\) gives
\(3U^2(u-v)^2/v^2\).
The normalized copy \(Y=0\) is not omitted from (1) or (2).

## 2. A homogeneous exact consistency condition at physical13

For the remaining computations rescale the scalar unknowns
by the already nonzero \(u,U\):
\[
 t=v/u,\quad P=p/u,\quad Q=q/u,\quad R=V/U,\quad
 W_*=W/U,\quad Z_*=f_{13}q^2/U,\quad
 M=\frac{u f_{14}p}{U}.
\]
Here \(M=W_*/P\) **only** when \(P\ne0\);
if \(W=0\), then \(M=0\) even for \(P=0\).
These are scalar changes of units, not a change to the tableau.
The normalized taps in the column at physical13 are
\(a_y=a_{i,13}/u\) for \(i=16,15,14\) and \(y=1,t,P\).
The true \(sA,q_0A\) constraints retain *all three* actual taps:
\[
 a_1+a_t+a_P=\nu(Q-1),\qquad
 (t-1)a_t+(P-1)a_P=\omega(Q-1)(Q-t).
\]
In particular we do not discard the tap from an unscored
physical14. Set
\[
 d_*=t-1,\quad e=P-1,\quad \ell=Q-1,\quad
 J_0=(t-P)/e,\quad \Delta_*=R-1,
\]
and define the concrete coefficients
\[
\begin{aligned}
 B_*&=J_0+R/t-Md_*/e,&
 E_*&=J_0+R-W_*d_*/e,\\
 J_t&=4(R/t)d_*(t-1/2),&
 J_P&=4Me(P-1/2).
\end{aligned}
\]
First solve for \(a_P=\omega\ell(Q-t)/e-d_*a_t/e\)
and \(a_1=\nu\ell-\omega\ell(Q-t)/e+J_0 a_t\).
Then the same three paid reflected defects at 13 are
exactly
\[
\begin{aligned}
 Z_* &=1+\Delta_*\ell/d_*+
              2(M-1)\omega\ell(Q-t)/e+2B_*a_t,\\
 QZ_* &=1+(tR-1)\ell/d_*+
              3(W_*-1)\omega\ell(Q-t)/e+3E_*a_t,\\
 Z_*\ell^2&=R d_*\ell+J_t a_t+J_P a_P .
\end{aligned}
\]
Their constant terms use the genuinely measured first and
second adjoints at 15 from §1; the scalar \(\nu\) cancels.
Subtract \(Q\) times the first identity from the second and
substitute the first into the third.
For \(\xi=a_t/(\ell(Q-t))\), these give
\[
\begin{aligned}
 T_1\xi&=H_1,&
 T_1&=2QB_*-3E_*,
 &H_1&=-\Delta_*/d_*+\omega[3(W_*-1)-2Q(M-1)]/e,\\
 T_2\xi&=H_2,&
 T_2&=J_t-J_Pd_*/e-2B_*\ell^2,
 &H_2&=R+\Delta_*\ell/d_*+
                        2(M-1)\omega\ell^2/e-J_P\omega/e .
\end{aligned}                                                     \tag{3}
\]
The only new divisors in obtaining (3) are the distinct-clock
differences \(d_*,e,\ell,Q-t\) and \(t\ne0\).
In particular \(Z_*\), \(Q\), either \(T_i\), or an actual tap
was **not** divided out. Necessarily \(T_1H_2-H_1T_2=0\).

## 3. The zero marked physical14 case

Suppose \(W=0\), including \(p=0\).
The third identity in (1) forces \(2v-u\ne0\) and gives
\(\mathfrak a=-v(p-u)/(2(2v-u))\).
Subtract \(u\) times the first identity of (1) from the
second and substitute this value.
It yields \(v(V+U)=0\), hence \(V=-U\).
Equation (2) now gives
\[
       P=-t(t+1)/(t^2-4t+1).
\]
Its denominator is nonzero from (2);
\(t\ne2\) follows from \(Uu+V(2v-3u)\ne0\).
The true \(q_0A\) at 14 is
\((v-u)\mathfrak a=\omega(p-u)(p-v)\), so
\[
       \omega=\frac{t^2-4t+1}{2(t-2)(2t-1)} .
\]
In (3) substitute \(R=-1,\ W_*=M=0\),
with precisely these values of \(P,\omega\). The exact identity is
\[
   T_1H_2-H_1T_2
      =\frac{3[(t^2-4t+1)Q+t(t+1)]^2}
                    {t(t-2)(2t-1)^2}.
\]
The denominator and squared numerator are nonzero by the
paid guards and \(Q\ne P\). Thus this entire case is impossible.
This includes a numerical unit at physical14, and permits
an arbitrary ordinary weight at physical13 in the calculation.

## 4. All remaining scores force an impossible exact right primitive

Now \(W\ne0\), so \(P\ne0\).
Write the two explicit denominator polynomials
\[
\begin{aligned}
 D&=R^2t+2Rt^2-6Rt+2R+t,\\
 K_0&=R^2t+8Rt^2-18Rt+8R+t.
\end{aligned}
\]
Equation (2) gives \(D\ne0\) and
\(P=t(R-1)(Rt-1)/D\). In particular \(R-1\) and \(Rt-1\)
are nonzero since \(P\ne0\). The first linear equation
following (1), and the actual \(q_0A\) at 14, give
\(\omega=-\Delta_*/(2P(R/t-1)-3\Delta_*)\).
Its denominator is nonzero since that equation has nonzero
right side. It is exactly \(-\Delta_*K_0/D\), so \(K_0\ne0\).
Substitution into the first identity of (1) then gives
\[
            \omega=D/K_0,\qquad
            W_*=(R+1)D/K_0,\qquad M=W_*/P .
\]
There is no remaining cased division by a weighted score.
With these exact substitutions, the general determinant (3) is
\[
       T_1H_2-H_1T_2=
       \frac{6(t-R)(2Rt-3R+1)[D(Q-P)]^2}
                   {t(Rt-1)K_0^2}.
\]
All divisors are nonzero; \(2Rt-3R+1\ne0\) is exactly the paid
measured score contact \(Uu+V(2v-3u)\ne0\) after rescaling.
Also \(D(Q-P)\ne0\) because the fourth and third detector clocks
are distinct. Thus \(R=t\).

Return to unscaled original rows. The equality \(R=t\) means
\(L=f_{16}u=f_{15}v\ne0\), and in this case
\(D=3t(t-1)^2,\ K_0=9t(t-1)^2\), so \(\omega=1/3\).
The second measured relation from §1 becomes
\(D_2+\nu L u=L(u+v)/3\).
The actual adjoint \(\zeta=\bar bY-Ls\) now satisfies
\[
                              \zeta Y A=\zeta Y^2/3 .
\]
In detail \(sYA=u\nu q_0+q_0(Y-vI)/3\), and
\(q_0(Y-vI)-sY^2=-(u+v)q_0-u^2s\).
Subtract \(L(sYA-sY^2/3)\) from the true second reflected
defect of \(\bar b\); the displayed measured relation makes
both coefficients zero. The resulting right primitive is
an identity on the full original tableau.

But \(\zeta Y\mathbf1=\bar bY^2\mathbf1-LsY\mathbf1=1/3\).
This is the original ordinary scalar moment (folded \(\bar b\)
agrees on the clock-invariant \(\mathcal H\) containing the
scalar columns), and \(sY\) kills the constant.
Hence the row \(\zeta Y\) has a latest nonzero physical coefficient.
At that column its strict advance is zero, but the proposed
right side has a nonzero coefficient because that same
coefficient has a nonzero actual \(Y\)-mark. This is impossible.

[replay.py](replay.py) checks the rational identities over exact
symbolic polynomials, including (2), both factored determinants,
and the \(R=t\) specialization. No modular lift, numerical root
scan, assumed sign of an output weight, or native Lean theorem is
used. The scope is the actual rank-sixteen eighth room in the stated
protected two-head nonneutral nonzero-linear chart only.
