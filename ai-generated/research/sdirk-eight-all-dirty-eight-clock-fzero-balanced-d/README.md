# Eight-clock F=0: balanced doubled endpoints, both shared and opposite

Assume a strict ten-stage SDIRK method over a characteristic-zero field, of ordinary order at least eight, all literal quadratic defects nonzero, and exactly eight distinct clocks. The two three-row end prefixes have one D each, and both physical endpoints are D. In the [\(F=0\) graph](../sdirk-eight-all-dirty-eight-clock-fzero-sss/README.md), the two D labels and the unused root \(\rho\) are the three Gaussian roots of \(L_3\). Write \(2m=1/\gamma\), centered normalized endpoint clocks \(d_f=1-m,\ d_r=m-1\), and \(g=(t-\rho)/M(t)\) at each S, where \(M\) is linear with nonzero slope and \(M(\rho)\ne0\).

Each end's two later labels are S with distinct clocks, hence distinct defects by injectivity. A star would give equal later defects, so both actual prefixes are arithmetic. Their other clocks are \(d_f+u,d_f+2u\) and \(d_r-v,d_r-2v\) in the original centered coordinate. The respective measured defects are \(1/2,\ \kappa(u)/2,\ q(u)/2\), or the same with \(v\) in the true mirror, where
\[
 \kappa(x)=1+2x-x^2,\quad D_0(x)=-2+x+4x^2-x^3,\quad
 C(x)=4x^3-12x^2+3x+2,\quad q(x)=-\frac{\kappa(x)C(x)}{D_0(x)} .
\]
This is the [literal arithmetic phase](../clock-localized-tail/tied-stage-floor/FIRST-THREE-ROWS-AND-PHYSICAL-LEVEL-OBSTRUCTIONS.md); the last factorization is checked exactly. True phase guards include \(x,3x-2,D_0(x),\kappa(x),C(x)\ne0\). The four measured S clocks are all different and avoid every Gaussian root.

The two front S readings uniquely determine \(M\) from \(M(t)=(t-\rho)/g_{\rm f}(t)\). All three front readings fix \(A_2=A_0-BT_2\), with \(A_0,T_2\) the degree-two interpolants of \(L_4/g_{\rm f}\) and \(g_{\rm f}\), respectively. In both endpoint cases the [uniform normalized trace](../sdirk-eight-all-dirty-eight-clock-fzero-sss/README.md#uniform-f0-trace-retaining-canceled-doubled-masses) is then an affine row
\[
                 E_0(u)+B E_1(u)=0.
\]
The exact \(K[u]\) gcd of the two numerators, saturated only by nonzero front phase, role and graph guards, is a unit. Thus there is no trace rank-zero branch: if \(E_1=0\) then \(E_0=0\); if \(E_0=0\) then \(E_1=0\) since \(B\ne0\). For either actual endpoint chart the trace fixes \(B=-E_0/E_1\) with both factors nonzero. The coefficient field \(K=\mathbb Q(\sqrt{15})\) holds the forced Gaussian data; norm/gcd arguments remain valid after arbitrary characteristic-zero field extension.

## Shared endpoint D: exact guarded cubic and one algebraic fibre

If the two physical endpoint clocks coincide, they are centered zero, \(m=1\), and \(\rho=a,\ a^2=3/5\); the other D clock is \(-a\). Let \(\lambda\neq0\) convert mirror defects to original defects. Both endpoints have respective normalized defects \(1/2\). Their actual distinct physical pairs require \(\lambda\ne1\), and their paid \(U\) product fixes
\[
 J=B\lambda=-4L_4(0)=-12/35,\qquad
                   \lambda=-J E_1/E_0 .
\]
No other double is required to have nonzero pure aggregate.

For rear \(i=1,2\) among its two S observations write \(t_1=-v,\ t_2=-2v\) and \(g_{\rm r}(t_i)=n_i(v)/d_i(v)\), with \((n_1,d_1)=(\kappa,2)\), \((n_2,d_2)=(-\kappa C,2D_0)\). Its exact graph equation, cleared only by true guards, is
\[
 H_i=(-J E_1)\,M(t_i)n_i-E_0(t_i-\rho)d_i=0 .
\]
The first of these is a cubic in \(v\), with nonzero leading coefficient \((-J E_1)M'\). We also use both actual rear \(U=0\) tests, scaled to
\[
 Y_i=(-J E_1)\big(A_0(t_i)n_i d_i+J n_i^2\big)
          -E_0\big(J T_2(t_i)n_i d_i+L_4(t_i)d_i^2\big)=0 .
\]
These follow from \(\lambda A_2=\lambda A_0-JT_2\); no division by a \(v\)-variable coefficient is used after clearing the guarded phase denominator.

The cubic quotient norms for \(H_2,Y_1,Y_2\) have raw degrees \(122,86,206\), with respective guarded degrees \(43,40,88\). Their common projection is degree eight. The remaining irreducible degree-eight coefficient-field fibre has exactly a linear \(v\) gcd after imposing all equations simultaneously. The sole root is \(v=0\), forbidden by literal clock distinctness. The checker performs the full algebraic fibre calculation over \(K[u]/(p)\), where \(p\) is this irreducible factor; it does not restrict the residual \(v\) root to the base field. The choice \(a=-\sqrt{3/5}\) is the Galois conjugate of the checked sign.

## Opposite distinct D endpoints: exact guarded quartic and unit projection

If the endpoint clocks differ then they are opposite noncentral Gaussian roots. Thus \(\rho=0\), \(d_f=a m,\ d_r=-a m,\ m=1/(1+a)\), \(a^2=3/5\). The two sign choices are conjugate. For the two rear S clocks \(t_1=d_r-v,\ t_2=d_r-2v\), the first graph read gives
\[
                  \lambda=\frac{2t_1}{M(t_1)\kappa(v)} .
\]
All factors needed here are nonzero on the actual S phase. Eliminating \(\lambda\) from the second graph read, canceling only the paid factors \(\kappa(v)\) and \(v\neq0\), yields the polynomial
\[
 \Phi(v)=
 \frac{-t_1 M(t_2)C(v)-t_2 M(t_1)D_0(v)}{v}=0 .
\]
Its exact quartic degree and leading coefficient \(-6M'\ne0\) are checked after the common denominators are cleared. No true rank-drop in \(v\) is removed.

Using \(A_2=A_0+(E_0/E_1)T_2\), the singleton nodal condition is
\[
 E_1 L_4(t)M(t)^2-(E_1 A_0(t)+E_0 T_2(t))\,t M(t)+E_0 t^2=0 .
\]
It has the two exact known front S roots. Divide only their linear factors, using exact synthetic division on the coefficient polynomial \(K[u]\) after multiplying by the supported common denominators. The resulting quartic must vanish at both true rear S labels, because a singleton occurs only once. Separately substitute the actual scale into the rear endpoint D's paid \(U=0\) equation, multiplying by the square of its nonzero denominator and by \(E_1\). This provides a third necessary polynomial. The guarded norms of the two S equations have degrees 46 and 45, and their exact gcd is a unit. The independently checked endpoint D norm has guarded degree 57.

## Why the norm and fibre tests are complete

For any true \(u\) the cubic or quartic has its nominal leading coefficient nonzero; each rational-function denominator and each retained leading guard is explicitly audited. Computing the multiplication determinant in \(K[v]\) modulo the specialized graph polynomial is therefore valid in a finite algebra of the stated dimension. If there is a common root of the graph and another equation in any coefficient-field extension, multiplication by that equation has zero determinant: evaluation at the common root is a nonzero annihilating linear functional after extending scalars. The actual implementation uses polynomial pseudo-remainders instead of dividing by the \(u\)-leading coefficient. Each column then differs from the true quotient multiplication column by a power of that coefficient, a true unit at any specialization. This works even when an intermediate coefficient drops exactly. Subsequent removal of \(u\) factors uses only literal nonzero guards. Any true root of an irreducible retained \(u\) factor has an embedding of its exact finite quotient field, so the final common-polynomial and phase-guard gcd checks cover all \(v\), not just splitting roots in \(K\).

Run **SYMPY_GROUND_TYPES=flint python check_shared.py** and **SYMPY_GROUND_TYPES=flint python check_distinct.py** (SymPy 1.14, Python-FLINT 0.8); the common exact quotient/norm and fibre code is in **norm_tools.py**. No modular-only or floating calculation is used. This packet is an exact source proof and replay, not an end-to-end Lean theorem. It covers characteristic zero with signed weights and possible grouped cancellations, not finite characteristics.
