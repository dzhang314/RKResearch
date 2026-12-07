# Both singular first-score subcharts of the nonzero fourth-label repeat are impossible

**Theorem.** Retain the solitary-defect, zero-spreading-quadratic real neutral aligned full-spread late-surplus nineteen-stage ERK12 chart with one length-one adjoint escape and a single-clock second adjoint. In the [nonzero fourth-label clean-repeat case](../erk12-late-surplus-one-adjoint-solitary-four-cubic-fourth-repeat-status/README.md), let $A,C,A_0,C_0$ be exactly the polynomials defined in the [regular exclusion](../erk12-late-surplus-one-adjoint-solitary-four-cubic-clean-repeat-regular-exclusion/README.md), from $A(x,y)V+C(x,y)=0$ (actual repeated-row rank) and $A_0(y,Y)x+C_0(y,Y)=0$ (first compensated nodal primitive). The cases $A=0$ and $A_0=0$ are both impossible. Together with the regular exclusion this **eliminates the entire $y\ne0$ solitary case**. All remaining solitary charts have the exact early prefix $0,f/s$ (dirty), $1,2,2,x,x,0$ with changed origin at physical stage 8. The unrestricted real ERK12 interval remains 19–20.

We use the actual scalar models $M,G$ and pure determinants of the regular packet *before* either regular-division assumption. In particular $x,y$ are nonzero and distinct from one another, 1 and 2, $V\ne0$ and $S_8=B(y)-(y-2)V\ne0$. The actual pure difference per ninth-row tap $\ell\ne0$ has values
\[
 \delta_v=-V[Q(y)+2S_8]/[(y-x)B(y)],\quad
 \delta_u=(y-2)\delta_v,\quad\delta_g=(y-x)\delta_u,
 \quad\delta_k=5[Q(y)+\delta_g]/4.
\]
Independence of the two $y$ pure pairs gives $\Delta=k_8\delta_u-(y-2)V\delta_k\ne0$. The first two positive compensated fixed scores $w=sY,z_*=srY$ (physical 10 and 11) are distinct interior Lobatto nodes, with $Y\ne0$. Their exact primitive equations, and the original marker, are
\[
 I_M(Y)=I_G(Y)=0,\quad M(Y)I_G(rY)-G(Y)I_M(rY)=0,
 \quad \delta_u F(sy)-B_m(y)\Delta=0.                            \tag{1}
\]
These were proved using actual strict predecessor taps and compensated rows, not an assumption of individual truth or any regular division. The last equation uses $s=w/Y$, with $B_m$ the affine interpolation of $F(2s)/J(2),F(xs)/J(x)$ at $2,x$; all these denominators are nonzero. We will use the same exact guards in the singular branches.

## Vanishing repeat-rank slope forces $x=3,y=4$, which contradicts independence

If $A(x,y)=0$, then $C(x,y)=0$. Their exact resultant in $y$ is, up to nonzero scalar,
\[
 x^4(x-3)(x-2)^4(3x-5)^2(3x^2-15x+20)(9x^2-46x+60)
                       (9x^3-39x^2+50x-12).
\]
The factors $x=0,2$ are disallowed and the two quadratics have negative discriminants. Work in the characteristic-zero field of each of the remaining irreducible factors: $x=3$, $x=5/3$ and the cubic. Specialize $A,C$ in that field, take their exact gcd in $y$, and saturate only by $y(y-1)(y-2)(y-x)$, known nonzero at the intended candidate. The replay obtains the monic saturated gcds $y-4,1,1$, respectively. The cubic-field calculation covers all its conjugates, without choosing one real numerical representative. Thus only $x=3,y=4$ remains.

For those two labels the first actual primitive is
\[
 I_M(Y)=Y^2(Y-4)^2(2Y^2-8Y+9)/12.
\]
The last quadratic is positive on the reals, and $Y\ne0$, hence $Y=4=y$. This equality was ruled out in the regular case only after division by $A$, so it must genuinely be checked here. Direct substitution into the pre-division formulas gives
\[
                  I_G(4)=8(7V-8)/3,qquad
                  \Delta=-2V(7V-8)/3 .
\]
The required zero primitive forces $7V=8$, contradicting $\Delta\ne0$. This excludes $A=0$, including any simultaneous first-primitive singularity. It did not use the marker residual or a modular root approximation.

## Vanishing first-primitive slope is a single exact quartic field calculation

Suppose $A\ne0$ but $A_0(y,Y)=0$, so $C_0(y,Y)=0$. Their exact resultant in $y$ is
\[
    Y^2H_4(Y),\qquad H_4(Y)=6Y^4-60Y^3+225Y^2-360Y+200.
\]
Because $Y\ne0$, it gives the quartic field $H_4(Y)=0$. At $Y=2$, $A_0=4$ so $Y-2\ne0$ under this singularity. Since the coefficient of $y$ in $A_0$ is $15(Y-2)^2$, we may now substitute the **different** exact formula
\[
                y=\frac{12Y^3-45Y^2+40Y}{15(Y-2)^2},\qquad
                V=-C(x,y)/A(x,y).
\]
Here $x$ is left completely free throughout the substitution; no division by the vanished $A_0$ or recovery of $x$ from it is made. In particular the previous regular polynomial support table is not used to presume anything about this subchart.

The replay constructs the same rational functions $G,M,\Delta$, their primitive and cross, and marker in (1) by sparse exact rational polynomial arithmetic in the variables $x,Y,r,w$ with these formulas. It keeps all raw numerators and uses only exact denominator cancellations. This is a direct reconstruction of (1), not an approximation using a nearby regular branch. In the characteristic-zero field $\mathbb Q[Y]/(H_4)$ specialize the first actual numerator $I_G(Y)$ (initial degree seven in $x$). The quartic is irreducible over $\mathbb Q$ and has two distinct real roots, verified exactly. Saturate the polynomial by the actual nonzero guards: $x,x-1,x-2$, and the numerators and denominators of $x,y,V,A,\Delta,S_8,x-1,x-2,x-y$. They are genuinely nonzero at the proposed stage state; no such polynomial is identically zero in this field. The resulting nonzero polynomial has **degree six** in $x$. Make it monic over the characteristic-zero field.

Every coefficient of the latter polynomial has an exact rational power-basis representation of degree at most three in $Y$. Their rational coefficient denominators are units at both split primes 1321 and 10000019. The quartic retains degree four at each prime, so any actual $Y$ is integral at any extension place above either. Consequently the monic $x$ candidate also has integral coefficients there and any root $x$ is integral. Evaluate the original remaining cross and marker **raw polynomial numerators** (without extra modular saturation) in all residue fields of the irreducible factors of $H_4\bmod p$. For each factor its finite-field generator is a root, and all conjugates are covered. Enumerate the 20 ordered distinct interior fixed-node residue pairs $w,z_*$, $r=z_*/w$, in each field. The gcd of the reduced monic degree-six candidate, raw cross numerator and raw marker numerator is one in every case. The exact check covers 40 residue-field/pair assignments at 1321 and 20 at 10000019. No arbitrary real $x$ is reduced before the monic characteristic-zero polynomial makes it integral. Thus no such actual candidate exists above either prime. This excludes the remaining singular $A_0=0,A\ne0$ case.

Both singular divisions of the regular formula have now been independently accounted for. The earlier first-advance theorem excluded all late-discrepancy zero-spreading cases, the rank-one-fourth packet excluded nonzero rank-one $y$, the fourth-repeat-status packet excluded truthful and dirty ninth repeats at nonzero rank-two $y$, and the regular packet plus this one exclude every remaining independent clean repeat there. Hence all still-open solitary charts have $y=0$. This written exact proof does not imply a new unrestricted stage bound or native Lean endpoint.
