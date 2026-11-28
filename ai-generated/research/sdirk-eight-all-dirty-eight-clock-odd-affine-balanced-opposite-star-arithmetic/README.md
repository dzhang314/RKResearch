# Opposite doubled endpoints: balanced star/arithmetic is impossible

Assume a strict ten-stage SDIRK method over any characteristic-zero field, ordinary order at least eight, ten physical nonzero quadratic defects, and exactly eight distinct clock labels. The physical endpoints are the two distinct doubled labels \(-h,h\), each three-row end prefix sees only its own D and two S, and their true phases are one star and one arithmetic. This packet excludes the case for either allowed degree of \(M\). Neither balanced arithmetic/arithmetic nor shared endpoint clocks are claimed.

The genuine weighted mirror orients the star to the front and arithmetic to the rear. Use [odd-affine opposite D ingress](../sdirk-eight-all-dirty-eight-clock-odd-affine-both-d/README.md): \(h=m-1\ne0,\ f=F/B=\sigma t\ne0\), \(D=t^2-h^2\), and
\[
 L=L_4(h)\ne0,\quad b=h^2-3m^2/5\ne0,\quad
 \sigma=b/L,\quad R=6m^2/7+1/\sigma-h^2,\quad
 N=(L_3-fL_4)/D=-\sigma t(t^2-R).
\]
The front star pair's sum is \(-S\) for \(S=2(h-1)\); write \(a=h-1\), \(H=R-S^2\), \(p\) for its product, and \(g=(2-a^2+p)/2\) for its common actual defect. The paid two-pair cubic comparison is as in the [balanced two-star proof](../sdirk-eight-all-dirty-eight-clock-odd-affine-balanced-opposite-stars/README.md), here used on just the front pair:
\[
             M(0)=-\sigma p S/g,\qquad
             M'=\sigma(H+p)/g .
\]
Thus \(S,p,g\ne0\) since \(M(0)\ne0\) by \(N(0)=0\) and genuine coprimality. Also \(H\ne0\): otherwise \(M\) would have its root at \(S\) with \(R=S^2\), common to \(N\). This excludes the actual graph-rank loss, not a denominator by convenience. A constant \(M\) has \(p=-H\). A linear one keeps \(H+p\ne0\).

In the rear arithmetic phase, with gap \(v\), the original centered rear S clocks are \(x=h-v,\ y=h-2v\), and their respective normalized defects are \(\kappa(v)/2,-\kappa(v)C(v)/(2D_0(v))\), with
\[
 \kappa(v)=1+2v-v^2,\quad D_0(v)=-2+v+4v^2-v^3,\quad
 C(v)=4v^3-12v^2+3v+2.
\]
All the prescribed gaps, denominators and actual nonzero defects are kept. At \(-h\) and \(h\) the observed actual endpoint defects are \(1/2,\lambda/2\), respectively, with \(\lambda\ne0\) the true weighted mirror scale; these are not the other two D copies. There is no assumption of paired mass noncancellation at either D.

## Common front quadratic reconstruction

Let \(P_f(t)=t^2+St+p\). Its roots are the two front S, distinct from both endpoint labels and the actual rear S. A notation independent of the star's physical order is
\[
 A_2=A_0-B T,\qquad
 Q_f=(L_4\bmod P_f)/g,\qquad
 A_0=Q_f+\frac{2L-Q_f(-h)}{P_f(-h)}P_f,\qquad
 T=g+\frac{1/2-g}{P_f(-h)}P_f.
\]
This is genuine interpolation on the front pair and endpoint: at \(P_f=0\) the actual U observation is \(A_2=L_4/g-Bg\), and at \(-h\) it is \(2L-B/2\). No root extraction or permutation is used. Each actual rear S must pass U with \(g=N/M\); its \(h\)-endpoint U uses \(\lambda/2\).

The [uniform paid coefficient trace](../sdirk-eight-all-dirty-uniform-trace/README.md) gives another affine equation in \(B\), without any grouped-mass division. If \(A_2=a_0+a_1t+a_2t^2\), the ingredients here are \(d_3=M'+\sigma a_2,\ d_1=-h^2M'+\sigma a_0\).

## Constant denominator: exact guarded quintic

Now \(p=-H=S^2-R\) and \(G=N/M=K t(t^2-R)\), \(K=(2-a^2+p)/(2Sp)\ne0\), so \(G\equiv g\bmod P_f\). The trace is \(E_0(h)+B E_1(h)=0\), with \(E_0\) from \(A_0\), \(E_1\) from \(-T\) since \(M'=0\). Their exact guarded gcd is a unit. Thus no trace rank-zero fibre is lost: an actual scale needs both \(E_0,E_1\ne0\), since \(B\ne0\), and \(B=-E_0/E_1\).

The two rear S reads eliminate \(\lambda\) to
\[
 \Phi(v)=\frac{D_0(v)N(y)+C(v)N(x)}{v}=0 .
\]
The numerator is exactly divisible by \(v\), and the true nonzero arithmetic gap allows cancellation. The leading \(v\) coefficient is \(-4\sigma\) in degree five, with no true degree drop. From the first graph read \(\lambda=2G(x)/\kappa(v)\). The two actual rear S must vanish on
\[
 E_1L_4-(E_1 A_0+E_0 T)G+E_0G^2
\]
after removal of the two known front S factors \(P_f\). This polynomial division is exact; the new rear S do not coincide with those labels. The additional actual rear D endpoint U, scaled by \(E_1\kappa^2\), is
\[
 E_1 L\kappa^2-(E_1 A_0(h)+E_0 T(h))G(x)\kappa+E_0G(x)^2=0.
\]
Compute the exact quotient norms modulo the guard-leading \(\Phi\). The two S equations give guarded univariate norms of degree 119 each and unit gcd; the independent endpoint norm has guarded degree 145. Pseudo-remainders scale each column by powers of the genuine leading coefficient only, so a specialized common root in an extension would force the determinant to vanish. The arithmetic and all label/physical copy guards are audited, including denominator support and nonzero \(B\); no higher or fourth tap is assumed.

## Linear denominator: graph eliminates the true product, then rank-safe affine minors

Here \(M(t)=(\sigma/g)[H t+p(t-S)]\) has nonzero slope. Put \(n(t)=t(t^2-R)\), \(Q_p(t)=H t+p(t-S)\). The two actual rear graph reads give
\[
 D_0 n(y)Q_p(x)+C n(x)Q_p(y)=0 .
\]
Both \(n(x),n(y)\ne0\). For exact polynomial normalization let
\[
  \mathcal R=bR,\quad \mathcal H=bH,\quad
  \widehat n(t)=b n(t),\quad
  X=\frac{D_0\widehat n(y)x+C\widehat n(x)y}{v},\quad
  Y=\frac{D_0\widehat n(y)+C\widehat n(x)}{v}.
\]
Each numerator is exactly divisible by \(v\). Thus the graph equation is \(H X+p(X-SY)=0\). If \(X-SY=0\), then \(X=Y=0\) since \(H,S\ne0\). The equations for \(D_0\widehat n(y),C\widehat n(x)\) then have determinant \(x-y=v\ne0\), making both vanish, contradiction. Hence the linear product pivot is **always genuine**. Define
\[
 Q=b(X-SY),\quad P=-\mathcal H X,\quad u=2-a^2,\quad K=uQ+P .
\]
Then \(p=P/Q\), \(\kappa_f=K/Q\ne0\). The exact first rear graph read reduces to
\[
 \lambda=\frac{K}{b\kappa\,\mathcal H S C}.
\]
For example \(Q_p(x)= -H S C\widehat n(x)/(X-SY)\), so dividing actual \(N(x)/M(x)\) by \(\kappa/2\) gives this expression, with only true nonzero factors. The three actual rear defect values (two S and the outer D) are thus \(K/d_i\) with respective denominators
\[
          2b\mathcal H S C,\qquad
          -2b\mathcal H S D_0,\qquad
          2b\kappa\,\mathcal H S C .
\]
This calculation does not exclude \(\lambda=\pm1\).

For clarity the remaining cleared polynomial rows are specified here. Write
\[
 W(t)=Q(t^2+St)+P,\quad W_0=W(-h),\quad
 D_*=S^2-6m^2/7,\quad C_0=3m^4/35,\quad
 r(t)=P^2-D_*PQ+C_0Q^2+Q S(2P-D_*Q)t .
\]
The front interpolation scaled by \(W_*=QKW_0\ne0\) has coefficients
\[
 A_0^\#=2W_0 r(t)+2(LQK-r(-h))W(t),\qquad
 T^\#=\tfrac K2\big(KW_0+(Q-K)W(t)\big).
\]
That these are \(W_* A_0,W_*T\) follows by inserting \(p=P/Q,\ g=K/(2Q)\) in the genuine front reconstruction. Similarly \(L W_* M'=2QW_0(\mathcal H Q+bP)\). These clear the affine trace row by \(12m^4 L W_*\). At the three actual rear observations \((t_i,K/d_i)\) the cleared affine U rows are
\[
 \bigl[QW_0 d_i^2 L_4(t_i)-A_0^\#(t_i)d_i\bigr]
     +B\bigl[T^\#(t_i)d_i-QK^2W_0\bigr]=0 .
\]
The scaling is \(W_*d_i^2/K\); this is a true unit. An independent exact rational readback checks the graph, all scales and all four affine rows in the replay.

No affine \(B\) coefficient is canceled. Every actual diagram forces all six pairwise compatibility minors of the four rows to vanish, even if all of their \(B\) coefficients vanish. Their exact polynomial gcd stripping uses only **actual** nonzero factors: phase gaps and defects, split and interpolation denominators, \(W(\pm h),W(x),W(y)\) by the distinct S roles, nonzero \(M'\), and \((pS)^2-R(H+p)^2\ne0\) by genuine coprimality. These are polynomial divisions by factors of the displayed guard polynomials; no candidate is removed for grouped pure mass at either endpoint or a repeated root of the original projection.

After this stripping the six minors have \(v\) degrees \(5,6,6,7,10,10\). Take full nominal exact resultants with the degree-five one, using only nonzero \(h\) guards afterward. If an actual \(v\) made a pair vanish, evaluation at \(v\) would be a nonzero covector annihilating the specialized Sylvester image, forcing the resultant to vanish. This argument remains valid if a leading coefficient drops; no such drop is filtered by division. The successive common \(h\) projection degrees are \(143,128,14,14,0\). Thus there is no \(h\)-fibre left, including singular-coefficient or affine rank-zero cases, without an assumed favourable splitting or a resultant search over numerical points.

Run **SYMPY_GROUND_TYPES=flint python check_constant.py** and **SYMPY_GROUND_TYPES=flint python check_linear.py** (SymPy 1.14, Python-FLINT 0.8). Both rely on exact rational arithmetic and proof-supported denominator factors, not floating trials. Together with the [balanced both-star exclusion](../sdirk-eight-all-dirty-eight-clock-odd-affine-balanced-opposite-stars/README.md), **opposite D endpoints now force both literal end triples to be arithmetic**. This is scoped source proof and exact replay, not an end-to-end Lean theorem or general stage-floor increase.
