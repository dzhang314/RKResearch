# Complete five-active, two-rank-two late-discrepancy exclusion

**Theorem.** In the real neutral aligned full-spread late-surplus nineteen-stage order-twelve chart with one length-one adjoint escape and single-clock second adjoint, the solitary-defect spreading relation cannot have nonzero quadratic multiplier and two rank-two pure fibres **if four distinct nonzero clean abscissae are aligned before the first clean discrepancy**. The [two-nonfixed exclusion](../erk12-late-surplus-one-adjoint-solitary-five-active-late-two-nonfixed-exclusion/README.md) already covered both exceptional fibres nonfixed; here we eliminate every placement where either or both are fixed. This is an original-stage theorem for that entire late-discrepancy branch, independent of total numerical abscissae and every donor's recipient count. It does not exclude the earlier-discrepancy branch, the other pure-rank patterns, or all nineteen-stage tableaux. Real ERK12 remains 19–20.

Use the normalized solitary-defect notation and true inputs of the [late-discrepancy chronology](../erk12-late-surplus-one-adjoint-solitary-five-active-late-discrepancy/README.md) and preceding two-nonfixed proof. There are precisely five cubic-active abscissae $1,2,x,y,h$; $2,h$ are the two rank-two pure fibres. The first nonzero true $\mathbf S=B(\mathbf z)-B(f/s)d/d_f-(Z-2I)v$, and the first nonzero $\mathbf U=L\mathbf S$, both occur at $h$, at physical rows $p,q$ respectively. The previous algebra of these consecutive exceptional profiles, including the dirty alternative for $q$, did not assume either exceptional label is nonfixed. Retain $B=X^2(X-2)^2/4,\ H=I_B,\ J=5H/4$, with $I_f(X)=\int_0^X f(t)\,dt$. Write $\phi=x+y,\pi=xy\ne0,\ M=X(X-1)(X-2)(X^2-\phi X+\pi)$ and use its masked actual input $\mathbf M=M(\mathbf z)-M(f/s)d/d_f$. The two genuine grade-five inputs are
\[
     \mathbf W=(Z-hI)\mathbf S,\qquad
     \mathbf G=\mathbf S-r\mathbf U+\delta\mathbf M/M(h).
\]
Here $\delta=u_p-B(h)\ne0$, where $u=(Z-2I)v$, and $r$ is the relative cubic-change parameter of the preceding algebra (zero for dirty $q$). Their scalar models are $W=(X-h)B$, $G=B-rH+\delta M/M(h)$, with the precise rational formulas for $r$ and $\delta/M(h)$ previously proved.

The previous packet's proof that $\mathbf G$ vanishes on the **whole** exceptional fibres used them both being nonfixed. We do not make that assertion here. Instead we prove it vanishes on the necessary original prefix through the first truthful fixed row.

## The remaining independent row on each fixed exceptional fibre must be late

The earlier chronology theorem shows $\mathbf W=0$ on every dirty or nontruthful clean stage, and $\mathbf W=W(z_i)$ on every truthful clean stage. Let $i_Y$ be the first individually truthful nonzero clean physical row and $Y=z_{i_Y}$. Its original abscissa $w=sY$ is a positive fixed Lobatto node. Such a row exists because at least one of the six positive fixed labels is outside the five active pure labels, and every fixed label has a clean stage. We already proved $I_W(Y)=0$, $h\notin\{0,1,2,Y\}$, $0<sh<w\le1$, and $Y\ne2$.

For a positive original fixed abscissa $a$, the scalar primitive $I_W(a/s)$ can vanish only when $a=w$. In physical units the zero is equivalent to
\[
                  sh=\frac{\int_0^a v B(v/s)\,dv}{\int_0^a B(v/s)\,dv}.
\]
The denominator is strictly positive for $a>0$. The right side is strictly increasing with $a>0$: on enlarging the integration interval, every point of the added interval exceeds the old weighted mean, and the added nonnegative polynomial weight is positive except at isolated zeros. This argument treats either sign of the normalization $s$.

Every actual $L\mathbf W$ up to and including row $i_Y$ is zero by strictness, since earlier sources $\mathbf W$ vanish. For each positive fixed label $a\ne w$, the actual compensated evaluation of $L\mathbf W$ is its nonzero fixed mass times $I_W(a/s)\ne0$. Thus that label has a nonzero compensated score **strictly after** $i_Y$. In particular at least four of the five interior fixed labels have a nonzero score strictly after $i_Y$. The original reverse pivot chronology proves that all four zero-compensated pivots lie strictly after $i_Y$. Hence every physical row up to and including $i_Y$ is a nonpivot, not just those up to the earlier index $q$.

Recall that at each numerical fibre its nonpivot evaluations form a basis of its local $E_6$ feature space. At each of the nonfixed exceptional labels $2,h$, the earlier two independent nonpivot profile rows (the two clean resonance classes, or the rows $p,q$ at $h$), plus the initial dirty row if the labels are shared, already exhaust the basis. At a fixed exceptional label the same earlier observations use all but **one** local nonpivot row. Since this label differs from $Y$, its remaining nonpivot cannot occur at or before $i_Y$: otherwise the entire compensated weight there would be on stages with $L\mathbf W=0$, in contradiction to its exact nonzero primitive. This uses **all** its nonpivot positions, not an assumption that a single nonzero compensated score is individually truthful. The case of a dirty $q$ is included in the count, as the initial dirty stage was counted separately.

Thus there are no unsampled exceptional profiles at any physical row before $i_Y$, whether fixed or nonfixed. At their already observed profiles $\mathbf G=0$ by its definition and the exact relative-change formula. At every ordinary rank-one nontruthful clean fibre its unique nontruthful profile is the earlier aligned one, so $\mathbf G=0$ there as well. At the truthful origin $G(0)=0$; on other dirty stages the quadratic proportionality $\chi\propto v=0$ gives $\mathbf G=0$. Consequently $L\mathbf G=0$ on row $i_Y$, and its truth through grade six implies
\[
                            I_G(Y)=0 .                            \tag{1}
\]

## The first primitive and terminal marker still apply

The exact first-primitive computation in the [preceding packet](../erk12-late-surplus-one-adjoint-solitary-five-active-late-two-nonfixed-exclusion/README.md#the-first-two-true-fixed-rows-force-a-degree-ten-polynomial) uses only $I_W(Y)=I_G(Y)=0$ for its **first row**. In that notation set
\[
 n=Y(5Y^2-24Y+30),\qquad d_0=2(3Y^2-15Y+20),\qquad h=n/d_0 .
\]
It gives the characteristic-zero equation $A_1(Y)(\phi-2)+B_1(Y)\pi=0$, with $\gcd(A_1,B_1)=1$. Since $\pi\ne0$, $A_1(Y)\ne0$.

The [marker-membership proof](../erk12-late-surplus-one-adjoint-solitary-five-active-late-two-nonfixed-exclusion/README.md#the-terminal-marker-removes-the-remaining-amplitude) also used only the *previously observed* nontruthful profiles on $1,2,x,y,h$, not a second truthful fixed row or any global constancy of the two exceptional fibres. In particular the terminal marker has the same value at the two early resonance classes, regardless of their being fixed, since both are preterminal. It also has the same value on the two original clean $h$ rows $p,q$, or on stage two and the dirty $q$ if those are the two dirty reads. All these stages precede the first nonzero compensated endpoint score at 19. The proof of the relation on the marker coefficients therefore applies without change: with $m=uE_2+kD_1$, $k=\chi+(Z+7I)u/4$, it gives $(4r/5)E_2(h)+D_1(h)=0$, using the relative changes $r\kappa,5\kappa/4$ at clean $p,q$ or $D_1(h)=0$ at the dirty change.

At the sampled nontruthful profiles the two inputs vanish; also $(z-h)k=(z-h)J(z)$ there, since all old ordinary profiles and the early resonance have $U=0$ and the factor kills $h$. Splitting $E_2,D_1$ at $h$ proves exactly the same scalar polynomial membership
\[
           F(sX)\in\operatorname{span}\{G,W,XW,(X-h)J,(X-h)M\},
           \qquad F=X(132X^5-330X^4+300X^3-120X^2+20X-1).
\]
This only tests the initial sampled scalar values, hence it does not assert the marker vanishes on subsequent nontruthful fixed peers. All polynomials vanish at the origin, and the difference vanishes at six distinct interpolation nodes as before. The first primitive, $A_1\ne0$ and $\pi\ne0$ allow the same elimination of $\phi,\pi$ and give the same necessary zero determinant of the polynomial columns
\[
       G_*,\ \widetilde W,\ X\widetilde W,\ (d_0X-n)J,\ M_*,\ Y^6F((w/Y)X)
\]
in coefficient degrees $1,\ldots,6$. All definitions of these columns are the pinned exact expressions of the preceding packet. **The degree-ten equation from its second fixed row is not used here.**

## The fixed exceptional placements each give a finite simpler candidate equation

At least one exceptional label is now fixed in physical units. Let $a$ be that physical fixed label (a positive node distinct from $w$), and put $b=a/w$. There are precisely thirty ordered distinct positive-node pairs $(w,a)$, including the endpoint. If the resonance $2s=a$ is fixed, the candidate equation for $Y$ is simply
\[
                                Y=2/b .
\]
If the fifth label $sh=a$ is fixed, then $h=bY$; its weighted-mean formula and $Y\ne0$ yield
\[
                    (5-6b)Y^2+(-24+30b)Y+30-40b=0 .
\]
This uses neither a second truthful fixed row nor unknown coefficients at the remaining exceptional peers. If both exceptional labels are fixed, either necessary equation may be used.

Use the good split prime $10{,}000{,}019$. The fixed-node polynomial has five distinct simple nonzero roots different from 1. For every one of the thirty ordered residue pairs, in **each of the two placements**, the verifier checks the linear or quadratic candidate retains its full degree with unit leading coefficient. It computes the above terminal determinant in the full polynomial quotient by this candidate; the determinant is a unit in **all sixty** quotients. The certificate reuses the pinned exact first-row and marker construction rather than changing their normalizations.

The proof has already removed every denominator involving the candidate abscissa in characteristic zero: the necessary marker determinant now has polynomial entries with rational coefficients, whose coefficient denominators are units at this place. In particular no division by a guard is performed **after reducing the candidate**. This matters because a collision forbidden in characteristic zero can still occur at a good residue. As an independent additional check at 1321, all thirty fixed-resonance placements and twenty-nine of the thirty fixed-fifth placements have determinant gcd one. At the remaining ordered residue pair $(378,944)$ the determinant gcd is $Y$; no exclusion at that place is asserted for that pair. The primary place above $10{,}000{,}019$ covers every characteristic-zero candidate without this exceptional residue.

As before, a hypothetical characteristic-zero candidate belongs to an algebraic extension of the fixed-node field and is integral above the primary place because its candidate polynomial has unit leading coefficient. Its reduced value would be a root of the corresponding quotient polynomial, contradicting the nonzero marker determinant there. No free tableau coefficient needs reduction. Both fixed placements are excluded; the earlier two-nonfixed theorem excludes the complementary placement. Thus the entire stated late-discrepancy, five-active, two-rank-two chart is empty. This is a written mathematical argument with exact replay, not a native Lean proof.
