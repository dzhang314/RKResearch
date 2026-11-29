# Two actual earlier-row releases clear both real singleton obstructions simultaneously

This is an exact, guarded **scalar crossing**, not a fifteen-stage second-Beta output or an order-eleven tableau. It addresses the exact cardinal obstruction that eliminated all [six fixed third-Beta prefixes](../erk11-seventeen-second-beta-gate/README.md), including the independent test at singleton 11, not just one vanishing determinant.

Denote by $\xi_7,\xi_8,\xi_9=\xi_{10},\xi_{11}$ the four nonendpoint dirty clocks of the first eleven Stepanov rows. Scale the whole old head by nonzero $a$. On top of this, replace its old eleventh incoming row by the blend of its original row (coefficient $\kappa$) and a **genuine local-six row at the same clock** (coefficient $1-\kappa$). The first nine rows already decode through size five, hence the honest alternative exists. This leaves the old clocks and lower defects unchanged, and multiplies the old eleventh singleton's size-five primitive defects by precisely $\kappa$ (apart from the common $a^5$). No infinitesimal parameter or arbitrary adjustment of a quadrature residual is being asserted.

Choose new sites $t,u,1$; use the eight distinct sites $0,a\xi_7,a\xi_8,a\xi_9,a\xi_{11},t,u,1$. Let $q_j$ (resp. $r_j$) be the degree-seven Lagrange cardinal weights at their three dirty singleton sites for $\ell_2$ (resp. $\ell_3$). With $d_j=(5Ac^4-c^5)_j$ on the original seed set
\[
    D_j=d_j \prod_{\substack{i\in\{7,8,9,11\}\\i\ne j}}(\xi_j-\xi_i).
\]
The positivity of a particular prior third-Beta weight is **not** assumed: the $D_j$ come directly from the physical source. The two barycentric compatibility requirements are
\[
 D_7 q_7=D_8 q_8=\kappa D_{11}q_{11},\qquad
 D_7 r_7=D_8 r_8=\kappa D_{11}r_{11}.
\]
Eliminate $\kappa$ using the second line. With $s=t+u$, $p=tu$ use the common monic factor $W(X)=X^2-sX+p$ in each cardinal numerator. After clearing nonzero denominators the three equations are polynomial in $a,s,p$ over the eight-dimensional real seed field. The script evaluates *these polynomials*, not fitted output weights or a floating residual. The remaining multiplier is $\kappa=D_7 r_7/(D_{11}r_{11})$.

An exact range-arithmetic contraction on a closed three-dimensional dyadic box of radius $2^{-125}$ proves a unique common zero there. For the frozen dyadic inverse approximation $M$ and center $m$ both $\|MF(m)\|/2^{-125}$ and $\sup\|I-M DF\|_\infty$ are below $2^{-75}$. Thus $v\mapsto v-MF(v)$ maps the box strictly into itself and contracts it; its derivative bound also implies $M$ and the limiting Jacobian are nonsingular. The real zero is isolated algebraic. The checked physical enclosures at it are
\[
1.130<a<1.131,\qquad .396<t<.397,\qquad
.701<u<.702,\qquad -.478<\kappa<-.477 .
\]
All eight clock separations exceed $1/500$. All six displayed singleton cardinal weights exceed $1/1000$ in absolute value, so this is neither an endpoint collision nor the false crossing where all three singleton third-Beta masses vanish.

Run `python3 -B gate.py` and `sha256sum -c manifest.sha256`. The standard-library checker accepts the research-directory path as an optional first argument; the preserved dyadic data are untrusted inputs to the whole-box calculation. The numerical helper that originally located the box is not part of its verification. This packet does **not** infer any of the remaining rooted order-nine conditions from the interval box or claim one more physical stage has been completed.
