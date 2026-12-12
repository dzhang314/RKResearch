# Later zero-pool pair: a good place at seven for the fourth clock before a retained origin

**Exact statements.** Work with an original real ordinary DIRK14 tableau of width twenty, rank tuple \((12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), hidden cubic, zero-\(\xi\)-pool active double, two ordinary weighted exterior cleans and a literal exterior unweighted first ghost. Use the same principal array as the pinned [first-three theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-finite-prefix-fourth-read/README.md), deleting only the other exterior pure axis.

1. If the first physical pole follows the third proper retained debut, then at every place over seven of the actual algebraic first-three parameter field, \(u,h,D,r,e,t\) defined below are units. This is a new place, not a revision of the [p643 first-three result](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-first-three-good-place/README.md).
2. If the first physical pole follows the fourth proper retained debut \(d\), with an additional actual retained origin strictly between \(d\) and that pole, then \(d,\lambda,\alpha,\alpha_0,\mu_0\) are units at every extending seven-adic place and \(\kappa\) is integral. In addition the reductions of \(r,e,t\) are distinct and none is \(1/2\). The conclusion does **not** assert \(d-\rho\) or \(P_4(d)\) to be a residue unit, where \(\rho\) denotes the pole. In particular the fourth-clock collision residue remains in scope and unexcluded. The no-extra-origin fifth and sixth pole charts are not covered by statement 2.

## 1. First-three equations and the local field

Set \(S=r+e,\ P=re,\ u=P/S^2,\ h=1/S,\ D=6u-1,\ \tau=t/S=u/D\). Let \(Jf(x)=\int_0^x f\) and \(p_0=x(x-r)(x-e)\). The pinned first-three theorem earns all the actual nonzero factors \(S,P,D,r,e,t\), the live primitive multiplier \(\lambda\) with \(Jp_0(c)=\lambda P_4(c)\) at \(c=r,e,t\), and the finite algebraicity of the first-three parameters. Here \(P_4\) is the monic quartic whose roots are the four fixed shifted Gauss labels complementary to the distinct pole and exterior clean labels. The [finite first-four theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-finite-fourth-prefix/README.md) pays algebraicity of the actual \(d\) wherever it is used. Work at any place of the Gauss splitting field over seven, extended to the actual algebraic parameters. We write \(v(7)=1\), and bars for reduction of integral values, in the residue field of the extending place. Transferring the place does not relabel or reorder the actual tableau.

By the [scaled Gauss line, §2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-eighth-exclusion/README.md#2-the-gauss-quartet-never-obeys-2), the seven \(y=2x-1\) are zero and the six roots of the seven-Eisenstein \(429y^6-693y^4+315y^2-35\). All ordinary Gauss \(x\) reduce to \(1/2\), so \(\rho\) is a unit and \(\overline{(\sigma_1,\sigma_2,\sigma_3,\sigma_4)}=(2,5,4,4)\) for the elementary symmetric coefficients of \(P_4\). For one noncentral \(y\)-root \(\pi\), \(v(\pi)=1/6\) and the seven \(y/\pi\) have the distinct residues \(\mathbb F_7\). In fact the six unit ratios solve the monic reduction \(X^6-1\) obtained by subtracting the equation of \(\pi\) and dividing by \(429\pi^6\); it is split and simple. These facts concern the fixed Gauss clocks; no integrality is assumed yet for actual predecessor clocks.

Use the exact equality \(C_i=\lambda R_i\) for all three coefficients of the normalized cubic remainders. They are the remainders of \(Q(x)=Jp_0(Sx)/S^4=x^4/4-x^3/3+ux^2/2\) and \(P_4(Sx)/S^4\), respectively, modulo \(V_3=x^3-(1+\tau)x^2+(u+\tau)x-u\tau\):
\[
\begin{aligned}
 R_2&=1+\tau+\tau^2-u-\sigma_1h(1+\tau)+\sigma_2h^2,&
 12C_2&=-1-\tau+3\tau^2+3u,\\
 R_1&=-u-\tau-\tau^2+\sigma_1h(u+\tau)-\sigma_3h^3,&
 12C_1&=u+\tau-3\tau^2,\\
 R_0&=u\tau(1+\tau-\sigma_1h)+\sigma_4h^4,&
 12C_0&=u\tau(-1+3\tau).
\end{aligned}
\tag{1}
\]

## 2. Unit cover through the third proper clock

The valuation steps common with the p643 proof are given here with their seven-adic guards.

* If \(A=v(u)<0\), then \(\bar\tau=1/6\), \(v(C_2)=A\), and \(C_1/C_2,C_0/C_2\) reduce to \(1/3,-1/36\). For integral \(h\), the residues of \(R_2/u,R_1/u,R_0/u\) are \(-1,-1+\overline{\sigma_1 h},(1+1/6-\overline{\sigma_1 h})/6\). The linear ratio requires \(\overline{\sigma_1h}=2/3\); the constant ratio would then require \(1/12=1/36\), false at seven. For \(H=v(h)<0\), the only candidate lowest orders of \(R_1\) are \(H+A,3H\), because \(\sigma_1,\sigma_3\) are units. Unless tied, the minimum is below \(\min(A,2H)\le v(R_2)\), incompatible with the unit ratio \(C_1/C_2\). With \(A=2H\), the sole lowest term in \(R_0\) is \(\sigma_4h^4\) of order \(4H\), while \(v(R_2)\ge2H\), incompatible with its unit ratio. Thus \(u\) is integral.
* If \(v(D)>0\), then \(\bar u=1/6,\ L=v(\tau)<0\), \(v(C_2)=2L\), and \(12(C_1+C_2)=4u-1\) is a unit. The sum \(R_1+R_2=1-2u-\sigma_1h(1-u)+\sigma_2h^2-\sigma_3h^3\) would have order \(3H\) for \(H=v(h)<0\). But \(v(R_2)\ge2\min(L,H)\), whence proportionality gives \(3H\ge2\min(L,H)-2L\), impossible whether \(H\ge L\) or \(H<L\). Thus \(h\) is integral in this case.
* If \(D\) is a unit and \(H=v(h)<0\), orders \(4H,3H,\ge 2H\) for \(R_0,R_1,R_2\) would force \(\bar C_1=\bar C_2=0\) and \(\bar u=1/4\); the integral \(C\) vector has a unit since \(12 C_0\) reduces to \(1/16\) there. Now
\[
 12D^2 C_1=9u^2(4u-1),\qquad
 12D^2 C_2=(4u-1)(27u^2-12u+1).
\]
The factors besides \(4u-1\) are units (the second reduces to \(-5/16\)). So \(C_1,C_2\) have equal order unless both vanish exactly; either case contradicts \(v(R_1)=3H<v(R_2)\). Thus \(h\) is integral also here.
* If \(u\) had positive order, \(D\) is a unit. For \(h\) a unit the constant ratio immediately fails because \(R_0\equiv\sigma_4h^4\), but \(C_0/C_2\) has positive order. Otherwise the linear ratio has leading terms \(-4u^2-\sigma_3 h^3\) after moving all terms to one side, requiring \(3v(h)=2v(u)\). In the constant ratio the common terms \(-u^2+\sigma_1h u^2\) cancel; only \(\sigma_4h^4\) has order as small as \(8v(u)/3\), since all other terms have factors \(u^3,h u^3,h^2u^2\). These expansions follow from (1) using \(\tau=-u-6u^2+O(u^3)\), \(C_1/C_2=9u^2+O(u^3)\), \(C_0/C_2=-u^2+O(u^3)\); their denominators are units at these residues. This is impossible. So \(u\) is a unit.
* If \(D\) is a unit and \(\bar h=0\), the two remainders say that \(Q\) is proportional to \(x^4\) in the residue quotient by \(V_3\). The \(C_i\) have at least one unit as above, so the proportionality is meaningful. The constant of \(V_3\) is a unit. Cancel \(x^2\) in that quotient; the resulting polynomial has degree at most two and nonzero linear coefficient \(-1/3\), impossible. This proves \(h\) is a unit in the \(D\)-unit case.

**Separate seven-adic \(D\)-nonunit exit.** The simpler p643 comparison in this case is not used at seven. Allow \(\bar h=0\) initially, with \(\bar u=1/6\) as above. Evaluate the normalized ratio \(Q/(P_4(Sx)/S^4)\) at \(x=\tau\), which has a pole. All normalized coefficients are integral; the leaders give \(\bar\lambda=1/4\). The normalized \(r/S,e/S\) are roots of \(x^2-x+u\), hence integral, and their reductions are distinct since the reduced discriminant is \(1/3\). Thus \(P_4(Sx)/S^4-4Q(x)\) has zero remainder over the residue field modulo \(x^2-x+1/6\). Its two equations are
\[
 14-15\sigma_1h+18\sigma_2h^2-18\sigma_3h^3=0,\qquad
 1-\sigma_1h+\sigma_2h^2-6\sigma_4h^4=0
\tag{2}
\]
in residue, as seen by \(x^2=x-1/6,\ x^3=5x/6-1/6\). The second disallows \(\bar h=0\). Multiply by \(S^3,S^4\), respectively, and use the Gauss coefficient residues. Up to a unit the first becomes \(S^2+4S+1=0\); the second is \(S^4-2S^3+5S^2+4=0\), whose remainder modulo the first is \(6S+4\). Its only root \(S=4\) does not satisfy the first. This contradiction rules out the \(D\)-nonunit case. In particular \(h,S,P,u,D,\tau,t\) are units. The two actual \(r,e\) are integral roots of \(x^2-Sx+P\) and have unit product. This proves statement 1.

## 3. Actual fourth and retained-origin equations

Now assume the chronology in statement 2, so the [late-origin read](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-fifth-late-origin-read/README.md) applies and the [early-origin exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-origin-before-fourth-exclusion/README.md) pays \(\mu_0\ne0\) in characteristic zero. Let \(W_3=(x-r)(x-e)(x-t)\), \(p_1=xW_3\), and use the pinned exact quotients
\[
 U=\frac{Jp_0-\lambda P_4}{W_3},\qquad
 V=\frac{Jp_1-\mu P_4}{W_3}.
\]
Here \(U,V\) are polynomials of degrees at most one and two, not residue divisions. Write
\[
 \alpha=\frac{S u}{5(9u-2)},\quad
 \kappa=\frac{-6(1-4u)}{5(9u-2)},\quad
 \alpha_0=\alpha-t=\frac{3S u(3-13u)}{5(9u-2)D},\quad
 \mu=\lambda(\alpha_0+\kappa x),\quad \theta=\frac15-\frac{\kappa}4 .
\tag{3}
\]
Indeed \(J(xp_0)/Jp_0\) at \(r,e\) has affine interpolant \(\alpha+\kappa x\): for \(z=r/S,e/S\) its value divided by \(S\) is \(z(5-8z)/[5(2-3z)]\), reduced using \(z^2-z+u=0\). The denominators are nonzero in characteristic zero by the earned \(Jp_0(r),Jp_0(e)\ne0\); equivalently \(9u-2=(2e-r)(2r-e)/S^2\ne0\). The fit at \(t\) follows from the pinned affine \(\mu\). The polynomial \(J(xp_0)-(\alpha+\kappa x)Jp_0\) has the three proper roots and a double root at zero. With its exact leading coefficient, it is \(\theta x^2 W_3\), also if \(\theta=0\). Consequently
\[
\begin{aligned}
 U&=(1/4-\lambda)x+c,\quad c=\lambda\sigma_4/(Pt),\\
 V&=\theta x^2+(\alpha_0+\kappa x)U,\quad
 V_2=1/5-\lambda\kappa,\quad V_0=\alpha_0c,\\
 V_1&=-(S+t)/20-\lambda\alpha_0+\lambda\kappa(\sigma_1-S-t).
\end{aligned}
\tag{4}
\]
Here \(\mu_0=\mu(0)=\lambda\alpha_0\). The third line is also obtained by comparing the \(x^4\) coefficient before dividing by the monic \(W_3\).

Let \(\delta\) be the actual fourth diagonal and \(\delta_o\) the actual interposed origin diagonal:
\[
\begin{aligned}
 \delta &= V(d)/d,& \delta(d+U(d))&=(d-t)U(d),\\
 \delta_o&=-t-\alpha_0(1+U(d)/d),&
 \mu_0(d+\delta+\delta_o)
    &=\frac{\delta^2 d W_3(0)(d-\rho)}{\rho P_4(d)},\\
 d+\delta+\delta_o&=d(1+\theta+\kappa U(d)/d)-\alpha .
\end{aligned}
\tag{5}
\]
The first row is the true finite-fourth relation without earlier extra origin, the second is the actual late-origin commutator, and the last follows from (4) and the first two. In characteristic zero, \(d\ne0,t,\rho\), \(P_4(d)\ne0\) by the live fourth head, and \(W_3(0)=-Pt\) is a unit; also \(d+U(d)\ne0\) by the first row, since otherwise \(U(d)=-d\ne0\) and \(d=t\). No division by \(d-\rho\) is made in the proof. We will use \(v\) of the exact right-hand side or reduce (5) only after a named rescaling.

The multiplier cannot have positive order: at least one of \(Jp_0(r)=r^3(2e-r)/12,\ Jp_0(e)=e^3(2r-e)/12\) is a unit, since \(r,e\) are units and \(2e=r,\ 2r=e\) cannot both hold in residue. Its corresponding \(P_4\) value is integral. Thus \(v(\lambda)\le0\).

## 4. The branch in which \(\lambda\) has a pole

Write \(L=v(\lambda)<0\). The monic division identity \(W_3\mid P_4-\lambda^{-1}Jp_0\) reduces to \(\bar r=\bar e=\bar t=1/2\) since \(\bar P_4=(x-1/2)^4\). Therefore \(\bar S=1,\ \bar u=1/4,\ \bar\kappa=0,\ \bar\alpha=1/5,\ \overline{\alpha_0}=-3/10\); the latter two are units. We have \(v(\mu_0)=L\) and
\(\overline{U/\lambda}=-(x-1/2)\) by (4).

**If \(H=v(d)<0\):** By (4), \(\overline{U(d)/(d\lambda)}=-1\). By the first row of (5), \(\overline{\delta/d}=1\), and \(\overline{\delta_o/\lambda}=\overline{\alpha_0}\). The right-hand side of the origin equation has order zero: \(v(d-\rho)=H,\ v(P_4(d))=4H\). The left requires cancellation of the negative leading terms in \(d+\delta+\delta_o\), and hence \(H=L\) and \(\overline{d/\lambda}=-\overline{\alpha_0}/2\). Now
\(\delta/d=V_2+V_1/d+V_0/d^2\), where \(V_1/\lambda\) reduces to \(-\alpha_0\) and \(V_0/d^2\) has strictly positive order. Thus \(V_1/d\) reduces to 2, forcing \(V_2\) to reduce to \(-1\). In particular \(\lambda\kappa\) would be a unit, with residue \(6/5\).

Here is a local Gauss obstruction to \(\lambda\kappa\) being a unit in this branch. Put \(B=v(r-e)>0\); then \(v(\kappa)=2B\) by (3), and \(v(P_4(r))=2B\) by the unit primitive value and \(v(\lambda)=-2B\). Also \(v(t-S/2)=2B\) because \(\tau-1/2=(1-4u)/(2D)\); hence \(v(t-r)=v(t-e)=B\).
If \(T=v(r-1/2)<1/6\), every complementary Gauss root has distance of order \(T\) from \(r\), so \(2B=4T\). Then \(e\) has the same leading centered part as \(r\). The divided difference of \(P_4\) at \(r,e\) has order \(3T\): all four product terms have the same leading part and 4 is a unit. Thus \(v(P_4(e)-P_4(r))=B+3T=5T\). On the other hand this difference equals \(\lambda^{-1}(Jp_0(e)-Jp_0(r))\), of order at least \(2B+3B=10T\); the primitive difference has factor \((e-r)^3\) with integral residual, by substituting \(x=r+(e-r)z\). Contradiction.

If \(v(r-1/2)\ge1/6\), each complementary factor has order at least \(1/6\), so \(B\ge1/3\). The three scaled nodes \(z=(2x-1)/\pi\), \(x=r,e,t\), are integral with the **same** residue. Put \(\Delta=e-r\). The exact primitive difference \(Jp_0(r+\Delta z)-Jp_0(r)=\Delta^3 H_0(z)\) has integral polynomial \(H_0\), because the substituted integrand before the \(dx\) factor is \((r+\Delta z)\Delta^2 z(z-1)\). At \((r,e,t)\) the local \(\Delta\)-scale coordinates are \(0,1,(t-r)/\Delta\) with distinct residues \(0,1,1/2\). Its first and second divided differences in the original variable have orders at least \(2B,B\) respectively. The equality \(P_4=\lambda^{-1}Jp_0\) at the three nodes therefore gives orders at least \(4B,3B\) for those of \(P_4\). The normalized monic quartic \(f(z)=P_4((1+\pi z)/2)/(\pi/2)^4\) has integral coefficients, with simple roots a four-element subset of \(\mathbb F_7\) in residue. Its first and second divided differences at the scaled nodes are the previous ones divided by \((\pi/2)^3,(\pi/2)^2\); both reduce to zero. Polynomial divided differences specialize at coincident arguments to \(\bar f'\) and \(\bar f''/2\), as follows on monomials by the sums of all monomials of the appropriate residual degree in the arguments. Thus the common residue is a repeated root of the cubic \(\bar f'\). It must belong to \(\mathbb F_7\), even if the extending place has a larger residue field: a repeated separable irreducible factor of degree at least two would have degree at least four with multiplicity, and irreducible polynomials over \(\mathbb F_7\) are separable. It cannot be a root of \(\bar f\), whose roots are simple. Send this omitted residue to zero and one of the two other omitted residues to one by an affine change over \(\mathbb F_7\). Exchanging the latter two leaves the ratio representatives \(j=2,3,6\) up to inverse. The complementary monic quartic is \((z^6-1)/[(z-1)(z-j)]\). Its coefficients of \(z^2,z\), computed by monic division, are respectively \((0,1),(6,5),(1,0)\). The first and second derivatives cannot both vanish at zero for these pairs. Contradiction. This proves the claimed obstruction, and thus \(H<0\) is impossible.

**If \(v(d)>0\):** \(U(d)\) is dominated by \(c\) of order \(L\). The first row of (5) gives \(\bar\delta=-\bar t\), whereas \(V(d)\) is dominated by \(V_0=\alpha_0c\) of order \(L\) (the other coefficients have order \(\ge L\)). Its ratio \(V(d)/d\) has negative order, contradiction.

**If \(d\) is a unit:** If \(\bar d\ne1/2\), \(U(d)\) has a pole and the first row of (5) makes \(\delta\) integral. But (4) gives \(\overline{V(d)/\lambda}=-\overline{\alpha_0}(\bar d-1/2)\ne0\), contradiction. Thus \(\bar d=1/2\). If \(U(d)\) had a pole, \(\delta=(d-t)U(d)/(d+U(d))\) would have positive order, while \(\delta=\theta d+(\alpha_0+\kappa d)U(d)/d\) would have a pole, contradiction. Hence both \(U(d),\delta\) are integral. Then \(\lambda P_4(d)=Jp_0(d)-W_3(d)U(d)\) is a unit: the primitive reduces to \(1/192\) and \(W_3(d)\) to zero. The last line of (5) now reduces to \((1/2)(1+1/5)-1/5=2/5\), a unit. Its late-origin left-hand side has order \(L\). The right has order \(2v(\delta)+v(d-\rho)+L>L\), because \(\bar d=\bar\rho\). This contradiction uses, rather than discards, the positive order of \(d-\rho\). Altogether the \(\lambda\) pole is impossible.

## 5. The branch with \(\lambda\) unit and \(\alpha\) nonintegral

Now \(v(\lambda)=0\). If \(\alpha\) has a pole, set \(A=v(\alpha)<0\). By (3) \(\bar u=2/9\), and \(\alpha_0,\kappa,\mu_0\) all have order \(A\): \(t\) is integral, and \(1-4u\) reduces to \(1/9\). Thus \(U\) has integral coefficients and unit constant, \(v(V_2)=A\), and the other \(V\) coefficients have order \(\ge A\).

If \(H=v(d)<0\), \(\delta=V(d)/d\) has order \(A+H\). Then \(\delta/d=(1-t/d)(U(d)/d)/(1+U(d)/d)\) requires \(U(d)/d\) to be a unit and \(v(1+U(d)/d)=-A\). Thus \(\delta_o\) is integral and the late-origin equation has left order \(2A+H\) versus right order \(2A\), contradiction. If \(H=v(d)>0\), \(U(d)\) is a unit, \(\delta\) is a unit by the first row of (5), and \(\delta_o\) has order \(A-H\). The two sides then have orders \(2A-H\) and \(H\), contradiction.

For unit \(d\), the reduced normalized cubic \(V_3\) has roots \(1/3,2/3,2/3\); these are the two roots of \(x^2-x+2/9\) and \(\bar\tau=2/3\). From \(V_3\mid \lambda(P_4(Sx)/S^4)-Q(x)\), the reduced derivative at the repeated \(2/3\) forces \(\bar h/2=2/3\). Indeed \(Q'=x(x^2-x+u)\) vanishes there and the derivative of the reduced quartic is \(4(x-\bar h/2)^3\). The other read at \(1/3\) gives \(\bar\lambda=1/4\). Thus \(\bar S=3/4\), the actual residue clocks are \(1/4,1/2,1/2\) (with the third \(1/2\)), and \(\bar U=1/4\). Formula (3) gives \(\overline{\kappa/\alpha_0}=-4\), so the exact monic \(W_3\) division gives
\[
 \overline{V/\mu_0}
     =-\frac{(1-4x)(x-1/2)^4}{(x-1/4)(x-1/2)^2}
     =4(x-1/2)^2 .
\]
All coefficients before reducing the monic quotient are integral after this rescaling. Divide the fourth equation by \(\mu_0\) to deduce \(\bar d=-1/4\) or \(1/2\), since the right-hand side reduces to zero and \(\bar d\ne0\).

If \(\bar d=-1/4\), then \(\overline{\delta/\mu_0}=-9\), \(\overline{\delta_o/\mu_0}=0\), and \(P_4(d)\) is a unit. Divide the exact origin equation by \(\mu_0^2\). Its left reduces to \(-9\), and its right to \((-9)^2(-2/27)=-6\), since \(d W_3(0)(d-\rho)/(\rho P_4(d))\) reduces to \(-2/27\). They differ in characteristic seven.

If \(\bar d=1/2\), \(d+U(d)\) is a unit and \(v(\delta)>0\). The ratio \(\mu(d)/\mu_0\) reduces to \(1-4\bar d=-1\), a unit. In this residue \(Jp_1(d)\) is the primitive of \(x(x-1/4)(x-1/2)^2\) at \(1/2\), namely \(-1/3840\), a unit. The exact identity \(\mu(d)P_4(d)=Jp_1(d)-\delta d W_3(d)\) then gives \(v(P_4(d))=-A\). The factor \(1+U(d)/d\) in \(\delta_o\) is a unit with residue \(3/2\), whence the late-origin left-hand side has order \(2A\). Its right has order \(2v(\delta)+v(d-\rho)+A>A\). Contradiction. This separately resolves both unit-\(d\) residue possibilities for the \(\alpha\) pole.

## 6. Integral \(\alpha\), and the fourth unit

We are left with \(\lambda\) unit and \(\alpha\) integral. The denominator \(9u-2\) in (3) must now be a unit since \(S,u\) are units. Hence \(\alpha\) is a unit and \(\kappa\) is integral. A useful direct residue obstruction is \(\bar u\ne4\). For \(\bar u=4\), \(\bar\tau=2\) and (1) gives \((\bar C_2,\bar C_1,\bar C_0)=(0,3,1)\). The \(R_2\) equation is \(5h^2+h+3=0\), so \(\bar h=-1\) or \(-2\). At these, the values of \((\bar R_1,\bar R_0)\) are \((3,2)\) and \((5,1)\). Neither is proportional to \((3,1)\), contradiction. In particular \(3-13u\) is a unit, so \(\alpha_0,\mu_0\) are units by (3).

If \(v(d)>0\), the cleared fourth relation \(d(d-t)U(d)-(d+U(d))V(d)=0\) would have unit constant \(-\alpha_0 c^2\) and all its other terms of positive order, impossible. If \(H=v(d)<0\), put \(\ell=\overline{1/4-\lambda}\). The ratio \(\delta/d\) is integral by (4). The equality \((\delta/d)(1+U(d)/d)=(1-t/d)U(d)/d\) forces \(1+\ell\ne0\), since otherwise the right side is a unit. Its residue is
\[
      (1/5-\bar\lambda\bar\kappa)(1+\ell)=\ell ,
      \qquad\text{so}\qquad \bar\kappa(1+\ell)=4/5 ,
\]
where we canceled only the unit \(\lambda\). If \(\ell=0\), (3) would give \(\bar u=1/6\), contrary to \(D\) unit. Thus \(\delta\) has order \(H\), and \(\delta_o\) is integral. The exact origin right-hand side has order zero (\(v(P_4(d))=4H\)); since \(\mu_0\) is a unit, the two negative leading terms \(d,\delta\) must cancel. This means \(\ell/(1+\ell)=-1\), hence \(\ell=-1/2\) and \(\bar\kappa=8/5\). Equation (3) gives \(\bar u=5/24=4\), already ruled out. Therefore \(d\) is a unit.

To verify the additional first-three distinctness claim in statement 2, if \(\bar u=1/4\) then the reduced \(V_3=(x-1/2)^3\) and \(Q'(1/2)=0\). Reducing the exact monic division \(\lambda(P_4(Sx)/S^4)-Q(x)\) and reading its derivative at \(1/2\) forces \(\bar h/2=1/2\), but \(Q(1/2)=1/192\ne0\) there. Thus \(\bar u\ne1/4\). The two normalized \(r,e\) are distinct by their discriminant. The third is distinct from them because
\(\tau^2-\tau+u=u(9u-2)(4u-1)/D^2\) is a unit. The two primitive reads at \(r,e\) are units because \(9u-2\) is a unit. At \(t\) the normalized primitive is \(Q(\tau)=\tau^2 u(9u-2)(24u-5)/(12D^2)\), also a unit since \(5/24=4\) in residue. As \(\lambda\) is a unit, all three \(P_4\) reads are units and none of these clocks reduces to \(1/2\).

The exact late-origin equality can finally be kept as
\[
  \rho P_4(d)\,\mu_0(d+\delta+\delta_o)
                   =\delta^2 d W_3(0)(d-\rho).
\]
The cleared equation is valid at a collision residue even when both displayed factors \(P_4(d),d-\rho\) reduce to zero. The proof does not divide by either in residue or discard that branch. No selector was run, and no remaining pole placement or unrestricted stage bound is excluded by this proof.
