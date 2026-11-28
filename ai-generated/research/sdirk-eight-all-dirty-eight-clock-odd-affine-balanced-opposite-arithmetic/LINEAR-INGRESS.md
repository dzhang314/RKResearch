# Opposite doubled endpoints, arithmetic/arithmetic: exact linear-graph ingress

Assume a strict ten-stage SDIRK method over a characteristic-zero field, ordinary order at least eight, all physical quadratic defects nonzero, and exactly eight distinct labels. The physical endpoints are the two distinct D labels \(-h,h\), each literal end triple visits just its own D and two S, and both phases are true arithmetic. This packet treats the remaining **linear** \(M\). It excludes equal gaps, and proves that in every unequal-gap case \(h\) must be algebraic over \(\mathbb Q\), of degree at most 9550, with necessary nonzero projections specified below. It does **not** exclude the roots of those projections or the remaining linear chart.

Use the [opposite-endpoint ingress](../sdirk-eight-all-dirty-eight-clock-odd-affine-both-d/README.md) and the separate [constant \(M\) exclusion](CONSTANT.md). Put \(m=1+h,\ L=L_4(h),\ b=h^2-3m^2/5,\ R_b=(6m^2/7-h^2)b+L,\ n(t)=t(bt^2-R_b)\); then \(D=t^2-h^2\), \(f=(b/L)t\), \(N=-n/L\). These variables have \(h,m,L,b\ne0\); repeated roots of \(q\) are not disallowed. Let \(x_w=-h+w,\ y_w=-h+2w\) be the local centered S readings for arithmetic gap \(w\). The front uses \(w=u\), and the true mirror \(w=v\), so the original rear S are \(-x_v,-y_v\). Write
\[
 \kappa(w)=1+2w-w^2,\quad D_0(w)=-2+w+4w^2-w^3,\quad
 C(w)=4w^3-12w^2+3w+2 .
\]
The measured defects are \(1/2,\kappa(w)/2,-\kappa(w)C(w)/(2D_0(w))\). Preserve the actual gaps, phase factors, S numerators and physical label differences as true guards.

## The exact linear graph and affine mirror invariants

Let \(\alpha_w,\beta_w\) be the intercept and slope of the exact polynomial
\[
 \widetilde M_w(t)=
 \frac{C(w)n(x_w)(t-y_w)+D_0(w)n(y_w)(t-x_w)}{w}.
\]
The numerator has an exact factor \(w\). This is \(L\kappa(w)C(w)M_w(t)/2\), where \(M_w\) is reconstructed by the two actual local S reads \(M_w(t)=N(t)/g(t)\). In both orientations \(\alpha_w,\beta_w\ne0\) (coprimality at \(0\), and linear degree). Their genuine pole is \(-\alpha_w/\beta_w\). The other coprimality guard is \(b\alpha_w^2-R_b\beta_w^2\ne0\), without assuming that the roots of \(n\) are simple. The true mirror relation \(M_v(t)=-\lambda M_u(-t)\) forces
\[
           \alpha_u\beta_v+\alpha_v\beta_u=0.
\]
If \(u=v\) this is \(2\alpha_u\beta_u=0\), impossible. Thus all retained divisions by \(u-v\) are genuine. They do not suppress an equal-gap rank loss.

Put \(K=-1/(L M')\), so the original singleton graph is \(g=K n(t)/(t-\text{pole})\). Set \(X=K A_2,\ J=B K^2\). Under the true weighted mirror \(K\) goes to \(K/\lambda\), \(A_2\) to \(\lambda A_2(-t)\), and \(B\) to \(\lambda^2B\). Therefore \(X\) transforms by \(t\mapsto-t\) and \(J\) is invariant. In each local normalized orientation the three exact scaled defect values \(g/K\) at \(-h,x_w,y_w\) are
\[
 -\beta_w/(\kappa C),\quad -\beta_w/C,\quad \beta_w/D_0 .
\]
They are all nonzero, including the end D observation, which does not use the actual rational graph at a D. Interpolate \(X=(F_w-JT_w)/E_w\) in degree two by applying \(L_4/z-Jz\) to each scaled defect \(z\). The code uses \(E_w=2w^2\beta_w\kappa C D_0\), a genuine unit: \(F_w/E_w\) interpolates \(L_4/z\) and \(T_w/E_w\) interpolates \(z\). Thus the three coefficients of \(X_u(t)=X_v(-t)\) give three affine-in-\(J\) rows. The two even rows are alternating in \(u,v\); divide them exactly by \(u-v\), leaving symmetric rows. The odd row is already symmetric.

For the [uniform paid coefficient trace](../sdirk-eight-all-dirty-uniform-trace/README.md), scaling by \(K\) gives the fixed \(KM'=-1/L\), hence
\[
 K d_3=-1/L+(b/L)[t^2]X,\qquad
 K d_1=h^2/L+(b/L)X(0).
\]
The trace is linear in the scaled even coefficients plus an explicit function of \(h\). Take the sum of the two genuinely scaled trace rows with their interpolation denominators cross-multiplied to obtain a fourth symmetric affine row. There is no division by an affine \(J\) coefficient or \(\lambda\pm1\).

As a separate useful reconstruction for later work, the two observed endpoint equations alone fix \(X(\pm h)=L/z_{\pm}-Jz_{\pm}\) with true scaled end defects \(z_{\pm}\). Together with the normalized trace they usually recover all three coefficients of \(X\) affine in \(J\): after the endpoint interpolation the remaining \(X_2\) pivot is \(c_2-h^2c_0\) where \(c_0,c_2\) are the two even trace coefficients. Its possible rank loss is univariate in \(h\), not a new assumed nonzero quantity. This optional observation is not used in the projections below.

## Exact symmetric fold and why the common curve is not discarded

Every actual point makes all six two-by-two minors of the four affine rows vanish, even if \(J\) has rank zero. Strip only factors dividing genuine guards: \(h,m,b,L\), both sets of actual phase and clock guards, \(\alpha,\beta,b\alpha^2-R_b\beta^2\) in each orientation, the gap difference, and actual cross-end singleton label differences. None is a grouped pure mass or a supposition of distinct roots of \(q\). Pairwise symmetric products are true guards. Fold the resulting symmetric polynomials into \((h,s,p)\), \(s=u+v,\ p=uv\), by \(u^i v^j+u^j v^i=p^j P_{i-j}(s,p)\) for \(i>j\), with \(P_0=2,P_1=s,P_j=sP_{j-1}-pP_{j-2}\). This is an exact identity at every actual pair. The graph has degree five in \(p\) and the reduced minors have \(p\) degrees between 10 and 13.

Project each minor against the graph by its full nominal exact \(p\)-resultant, stripping only supported \((h,s)\) guards. Necessity remains valid at a degree drop: a common finite root annihilates the specialized Sylvester image. The six \(p\)-resultants have common product \(J_0(h) C_*(h,s)^2\) up to a nonzero scalar, where \(J_0\) factors with degrees \(12,3,3,12\), and \(C_*\) is irreducible of bidegree \((15,10)\). The replay identifies \(C_*\) as the nontrivial factor of the \(p\)-resultant of
\[
 B_0=\beta_u+\beta_v,\qquad B_1=(\beta_u-\beta_v)/(u-v).
\]
This is the pair-sum curve of two zero raw slopes. **A pair-sum identification does not by itself forbid an actual point on that curve**: a legitimate pair with the same \(h,s\) could have a different \(p\). The next steps explicitly preserve that branch.

## Separate nonzero projections, including the genuine leading loss

If \(J_0(h)=0\) then \(h\) is already algebraic of degree at most 12. On \(J_0(h) C_*(h,s)\ne0\), divide the six \(p\)-resultants by their exact common product. Two reduced projections have bidegrees \((111,35)\), \((146,40)\); their \(s\)-resultant is a **nonzero** polynomial in \(h\) of degree at most \(40\cdot111+35\cdot146=9550\). To certify that it is nonzero, reduce these exact polynomials at the prime 10009 and substitute \(h=2\). Both keep their full nominal \(s\) degrees and have unit gcd. Denominators are checked at the prime. This witnesses a nonzero characteristic-zero resultant, not the exclusion of its algebraic roots.

For \(C_*=0\), form the exact linear polynomial \(L_p\) by canceling the quadratic terms of \(B_0,B_1\):
\[
          L_p=[p^2]B_1\,B_0-[p^2]B_0\,B_1 .
\]
Let \(\ell=[p]L_p\). Its possible zero on the actual curve is a separate branch. The exact resultant of \(C_*,\ell\) in \(s\), after true \(h\) factors, is the square of one irreducible degree-27 \(h\) polynomial, thus this branch also forces algebraic \(h\). On \(C_*=0,\ell\ne0\), the pseudo-remainders of \(B_0,B_1\), and of the graph polynomial, modulo \(L_p\) are exactly divisible by \(C_*\). If \(L_p(p)=0\) at the actual point, then \(B_0=B_1=0\) there, implying both actual nonzero slopes vanish, contradiction. Via the exact pseudo-division identity, the graph equation therefore gives a degree-four quotient \(G_4\) in \(p\), after removing only further supported factors. This is a legitimate graph reduction on the curve, not a blanket division by the curve factor.

Take the nominal \(p\)-resultant of \(G_4\) and minor \((0,1)\), then its nominal \(s\)-resultant with \(C_*\). The inner operands have degrees \((31,20,4)\) and \((23,12,12)\) in \((h,s,p)\), so this nested \(h\) polynomial has degree at most
\[
     15(12\cdot20+4\cdot12)+10(12\cdot31+4\cdot23)=8960 .
\]
It is nonzero: at the exact reduction \(h=2\bmod10009\) the inner operands preserve their nominal \(p\) degrees, \(C_*\) has degree ten and is coprime to \(\ell\); the inner resultant has unit gcd with \(C_*\). Since \(C_*\) has true full degree there, this also certifies the outer nominal resultant nonzero even if the other operand's \(s\) degree drops. No absence of actual algebraic roots is inferred from this specialization.

These branches exhaust the actual \((h,s,p)\) possibilities, giving the advertised finite algebraic \(h\) projection of degree at most 9550. The univariate factors and their genuine finite coefficient fibres are not yet resolved. In particular this is not a new order-eight stage bound, nor an end-to-end Lean theorem.

Run **SYMPY_GROUND_TYPES=flint python check_linear_fold.py** (SymPy 1.14 and Python-FLINT 0.8). All bivariate common factors and pseudo-division divisibilities are exact characteristic-zero calculations; the finite place only certifies nonzero polynomials, not a characteristic-zero solution census.
