# A late first discrepancy with five cubic-active labels cannot have both exceptional labels nonfixed

**Theorem.** Retain the hypotheses of the [five-active late-discrepancy theorem](../erk12-late-surplus-one-adjoint-solitary-five-active-late-discrepancy/README.md) in the real neutral aligned full-spread late-surplus nineteen-stage order-twelve chart with one length-one adjoint escape and single-clock second adjoint. In particular the solitary forward defect has nonzero quadratic multiplier in its spreading relation, there are two pure rank-two fibres $2,h$, and the first clean discrepancy occurs after four aligned distinct nonzero clean abscissae $1,2,x,y$. Then **at least one of $2,h$ must be fixed in original physical units**. This exclusion covers both clean and dirty first advances at $h$ and does not restrict the other three active labels, the number of recipient pools, or the total number of numerical clocks. No unrestricted stage-count change is claimed.

Write $z=c/s$, $Z=C/s$, $L=A/s$ and use the actual $v,\chi,u=(Z-2I)v,k=\chi+(Z+7I)u/4$, and $\mathbf S,\mathbf U=L\mathbf S$ of that theorem. Put
\[
\begin{aligned}
 P(X)&=X^2(X-2)/4,& B(X)&=(X-2)P(X),\
 H(X)&=I_B(X),& J(X)&=5H(X)/4,\
 K_0(X)&=-X^2(6X^2-23X+21)/12,& I_f(X)&=\int_0^X f(z)\,dz .
\end{aligned}
\]
There are exactly five active labels $1,2,x,y,h$. They are pairwise distinct and nonzero. The first four have aligned profiles $u=B,\chi=K_0$, including both observed cubic values at 2. Let $p$ denote the original first clean mismatch at $h$ and $q$ the original first nonzero $U$ row, also at $h$, as proved in the previous packet. With
\[
 \delta=u_p-B(h)\ne0,\qquad \ell=L_{qp},\qquad \kappa=\ell\delta\ne0 ,
\]
the true row relations give $k_p=J(h)$ and $U_q=-\kappa$. If $q$ is clean put $\delta_q=u_q-B(h)$; then $k_q-J(h)=5\kappa/4$. If $q$ is dirty, its original dirty mark is $\chi_q=5\kappa/4$, and $f/s=h$.

## The two consecutive rows determine their relative defect change

The scalar parameters used below are $\phi=x+y$, $\pi=xy\ne0$, and
\[
 M=X(X-1)(X-2)(X^2-\phi X+\pi),\qquad N=XM .
\]
For a polynomial $F\in X^2\mathcal P_4$ there is a unique expression $F=BQ_2+K_0D_1$ of degrees $\deg Q_2\le2$, $\deg D_1\le1$. Write $\widehat F=uQ_2(Z)+\chi D_1(Z)$ for its actual clean lift. This is the injective polynomial correspondence of the [five-dimensional interpolation](../erk12-late-surplus-one-adjoint-fourteen-clock-exclusion/README.md#the-five-dimensional-interpolation-and-the-two-remaining-values), using the coprime quadratics after division by $X^2$. A sixth-grade defect constant on the two early resonance classes has this clean representation, since its cubic multiplier vanishes at 2. Its comparison on the four aligned labels leaves exactly the one-dimensional ambiguity spanned by $\widehat N$.

Take the two true sixth-grade vectors $Y_0=L\chi+v$, $Y_1=LZ u-2v/3$. Both have equal values on the two early classes at 2 and vanish at stage two. Their actual incoming clean inputs before $p$ are the polynomials $F_0=K_0$ and $F_1=XB-M/4$, respectively. The latter is their degree-four interpolant, with the leading fifth-degree term removed and zeros of the correction precisely at the observed five clean labels. Their input errors at stage $p$ are
\[
                   \epsilon_0=-(h+7)\delta/4,\qquad
                   \epsilon_1=h\delta+M(h)/4 .
\]
No other earlier input error is present at row $q$: the prior theorem gives literally one earlier mismatching source, and all earlier dirty $\chi=0$.

For a polynomial $T=\sum_{j=1}^4 t_jX^j$, its actual clean incoming sum at a clean target $(z,v,\chi)$ is
\[
 I_T(z)+[2t_1+4t_2/3+(2-z)t_3]v
       +(4t_4/5)[\chi-(4/3+z^2-2)v].
\]
This is the true [original moment formula](../erk12-late-surplus-one-adjoint-fourteen-clock-exclusion/README.md#three-genuine-sixth-grade-vectors-give-three-linear-equations); earlier dirty scalar sums have already been removed. Apply it to $F_0,F_1$ and add the final terms in $Y_0,Y_1$. Their aligned polynomial outputs are denoted $V_0,V_1$. Thus the actual grade-six representation of $Y_j$ on clean rows is $\widehat V_j+\lambda_j\widehat N$. At $p$, the difference from $\widehat V_j$ and its value of $\widehat N$ are respectively $\alpha_j\delta$ and $N(h)+a\delta$, where $a=Q_N(h)-(h+7)D_N(h)/4$, using $Q_N,D_N$ from the polynomial lift of $N$. The five-profile rank lemma in the previous proof guarantees
\[
                       \mathcal N_p=N(h)+a\delta\ne0.
\]
Hence $\lambda_j=\alpha_j\delta/\mathcal N_p$.

If $q$ is clean, its two corresponding values are $\alpha_j\delta_q+\beta_j\kappa$ and $N(h)+a\delta_q+(5/4)D_N(h)\kappa$. The coefficients obtained by the displayed scalar formula and the one actual error term $\ell\epsilon_j$ are
\[
\begin{array}{ll}
 \alpha_0=h(h-2)/4,&\beta_0=-3(h-1)/2,\\
 \alpha_1=(-h\phi+2h+\pi)/4,&
 \beta_1=h+(\phi-6)/4+M(h)/(4\delta).
\end{array}
\]
Comparison of the two evaluations, eliminating $\lambda_j$, gives
\[
 \alpha_j N(h)r+\beta_j\mathcal N_p-(5/4)\alpha_jD_N(h)\delta=0,
 \qquad r=(\delta_q-\delta)/\kappa .                              \tag{1}
\]

For dirty $q$ the same equation holds with $r=0$. To see this rather than treating it as a clean row, compare its incoming clean moments with stage two. The first three positive-degree moments vanish and the fourth is $4\chi_q/5=\kappa$, by the [original dirty subtraction](../erk12-late-surplus-one-adjoint-thirteen-dirty-rank-exclusion/README.md#a-nonzero-dirty-fifth-grade-value-must-intervene-before-every-positive-fixed-row). Its marked output changes by $\kappa([X^4]F_j+\epsilon_j/\delta)$. In the true defect representation the dirty $v$ vanishes; the $d$ coefficient cancels against stage two (in fact is zero). Thus its change is $(5/4)\kappa(D_{V_j}(h)+\lambda_jD_N(h))$. Rearrangement gives $(5/4)\lambda_jD_N(h)=\beta_j$, precisely (1) with $r=0$. This explicitly handles mixed dirty and clean stages at $h$.

Since $\mathcal N_p\ne0$, (1) for the two vectors implies $\alpha_0\beta_1-\alpha_1\beta_0=0$. Write
\[
 d=4h^3-5h^2\phi-2h^2+6h\pi+4h\phi-6\pi.
\]
The cross product times $16\delta$ is $d\delta+h(h-2)M(h)$. All factors in its second term are nonzero. In particular $d\ne0$ and
\[
       \delta/M(h)=-h(h-2)/d .
\]
Since $\alpha_0,N(h)$ are also nonzero, (1) determines the remaining relative change without choosing $\kappa$. Exact algebra gives
\[
 r=R/[h(h-2)d],\quad
 R=3\left[h^4(\pi-2\phi+4)+h^3(-6\pi+10\phi-20)
                   +h^2(14\pi-18\phi+36)-8h\pi+4\pi\right].     \tag{2}
\]
For dirty $q$ this formula necessarily gives $R=0$, as its relative-change parameter is zero. All preceding identities have been verified with rational polynomial coefficients in the accompanying script.

## Two true inputs vanish on every nontruthful stage

Suppose now for contradiction that **both $2,h$ are nonfixed**. Form the grade-five inputs and models
\[
\begin{aligned}
 \mathbf W&=(Z-hI)\mathbf S,& W&=(X-h)B,\\
 \mathbf G&=\mathbf S-r\mathbf U+\frac{\delta}{M(h)}\mathbf M,
 &G&=B-rH+\frac{\delta}{M(h)}M,
\end{aligned}                                                     \tag{3}
\]
where $\mathbf M=M(\mathbf z)-M(f/s)\mathbf d/d_f$ is the actual polynomial input vanishing on every dirty stage. No grade-six defect is being advanced beyond its budget.

The earlier theorem proved that $\mathbf W$ vanishes on all dirty and all nontruthful clean stages. We verify the same assertion for $\mathbf G$, not just at sampled representatives. It is zero at the initial dirty and initial origin rows and on the three aligned rank-one pure labels $1,x,y$ at their unique nontruthful clean profiles. It is zero at both early clean resonance classes. On the nonfixed rank-two resonance these two evaluations, plus the initial dirty one if shared, span the full local space. Thus it is zero at every occurrence there.

At the first clean mismatch $p$, (3) is zero because $S_p=-\delta$, $U_p=0$. At $q$, if clean, its value is $-(\delta_q-\delta)+r\kappa=0$ by the definition of $r$. If dirty, it is zero since both $S,M$ vanish there and $r=0$. These two new physical evaluations, and the initial dirty one if $f/s=h$, span the full nonfixed local space at $h$: all rows through $q$ are distinct independent nonpivots by the previous theorem. Consequently $\mathbf G$ is zero on that whole fibre. Other dirty stages have $v=\chi=0$, hence $S=M=U=0$ (unless sharing the two exceptional fibres, already covered). All remaining nontruthful clean profiles have already been covered. On individually truthful clean stages $\mathbf W,\mathbf G$ take exactly their scalar values.

Let $Y,Z_*$ be the first occurrences of two distinct individually truthful nonzero fixed abscissae in physical forward order, expressed in normalized units. They exist: there are six nonzero fixed labels, both exceptional labels are nonfixed, and at most three of the other fixed labels can carry any nonzero pure $v,\chi$. Each fixed fibre contains a clean representative. The only truthful predecessor of the first such row can be the origin; at the second, only the first nonzero truthful label and the origin are available, even if physical rows repeat. Their two original input evaluations therefore force
\[
 I_W(Y)=I_G(Y)=0,\qquad
 W(Y)I_G(Z_*)-G(Y)I_W(Z_*)=0 .                                    \tag{4}
\]
These do not divide by either input at $Y$. The first of them gives
\[
 h=n(Y)/d_0(Y),\qquad
 n(Y)=Y(5Y^2-24Y+30),\quad d_0(Y)=2(3Y^2-15Y+20)>0 .
\]
This follows by integrating $XB$ and $B$; $I_B(Y)\ne0$ for $Y\ne0$.

## The first two true fixed rows force a degree-ten polynomial

Using (2), multiply $G$ by the known nonzero $h(h-2)d$. The resulting scalar polynomial
\[
 G_{\rm poly}=h(h-2)d B-R H-h^2(h-2)^2 M
\]
is affine in $\phi,\pi$. On substituting $h=n(Y)/d_0(Y)$, clear its denominators by $d_0(Y)^5$. Denote the resulting polynomial by $\widetilde G$ and put $\widetilde W=(d_0 X-n)B$. The last two equations of (4) become two affine equations in $(\phi,\pi,1)$ with $Z_*=aY$, where $a$ is the ratio of two distinct positive physical fixed nodes. The common factors of the first and second coefficient rows can be removed:
\[
  Y^4(Y^2-6Y+10)^2(3Y^2-15Y+20)/3,\qquad
  Y^7 a^2(Y^2-6Y+10)(3Y^2-15Y+20)/3 .
\]
They are nonzero for the admitted real $Y$ and $a$. Let the resulting rows be $(A_i,B_i,C_i)$. The exact calculation gives $C_i=-2A_i$ on both rows, as follows also from
\[
 \widetilde G|_{\phi=2,\pi=0}=-4n^2(n-2d_0)^2\widetilde W
\]
and the zero first primitive of $W$. The remaining two equations are homogeneous in $(\phi-2,\pi)$, a nonzero pair because $xy\ne0$. Their determinant factors as
\[
 -\frac3{32}Y^2(Y-2)^2(a-1)^2(5Y^2-24Y+30)^2(n-2d_0)^2\mathcal K(Y,a).
\]
Here $\mathcal K$ is the integer polynomial constructed by exact division in the verifier; its bidegree is $(10,2)$ and its $Y^{10}$ coefficient is $375a^2$. All removed factors are genuinely nonzero: $h\ne2$, $a\ne1$, $Y\ne0,2$ (the first truthful row cannot be the resonance), and the quadratic has negative discriminant. Thus every real candidate satisfies $\mathcal K(Y,a)=0$, of degree ten for each fixed ratio $a$. The exact first-row coefficient gcd in $\mathbb Q[Y]$ is $\gcd(A_1,B_1)=1$, so $A_1(Y)\ne0$: otherwise its equation and $\pi\ne0$ would force $B_1(Y)=0$ too.

## The terminal marker removes the remaining amplitude

Use the original marker $m=F(\mathbf c)-\mathbf e_{19}\in F_6$, where $F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)$. On clean stages it is $vQ_3(Z)+\chi D_1(Z)$. The two early resonance classes have the same marker and the same nonzero $\chi$, but different $v$, implying $Q_3(2)=0$. Rewriting with $u,k$, we get $m=uE_2(Z)+kD_1(Z)$.

At clean $p,q$ the marker is unchanged (same label, preterminal), and their changes are $r\kappa,(5/4)\kappa$ in $u,k$. Hence
\[
                        (4r/5)E_2(h)+D_1(h)=0.                    \tag{5}
\]
If $q$ is dirty, compare its marker with stage two at the same numerical label $h$: $d$ is constant, $v=0$, and its nonzero dirty change in $\chi$ forces $D_1(h)=0$, which is (5) because $r=0$. Write $E_2=e+(X-h)L_1$ and $D_1=-4re/5+(X-h)d_1$. On every one of the initial nontruthful profiles at the five active labels, (3) and the aligned/exceptional values yield
\[
             u-4rk/5=G(z),\quad (z-h)u=W(z),\quad (z-h)k=(z-h)J(z).
\]
The last relation holds at the ordinary aligned labels and resonance ($U=0$) and identically at $h$. Therefore $F(sz)$ agrees with $eG(z)+L_1(z)W(z)+d_1(z-h)J(z)$ on those five labels. All polynomials vanish at the origin, and their degrees are at most six. Their difference is thus a multiple of the six-root nodal polynomial $(X-h)M$. We have proved
\[
 F(sX)\in\operatorname{span}\{G,W,XW,(X-h)J,(X-h)M\}.              \tag{6}
\]
No division by $r$ was used, so the dirty advance and a constant-cubic clean advance are both included.

To remove the still unknown nonzero amplitude $\pi$, use $A_1(\phi-2)+B_1\pi=0$. Set
\[
 G_* = A_1\partial_\pi\widetilde G-B_1\partial_\phi\widetilde G,\qquad
 M_*=(d_0X-n)(A_1\partial_\pi M-B_1\partial_\phi M).
\]
The baseline values at $(\phi,\pi)=(2,0)$ are multiples of $\widetilde W$ and $4(X-1)\widetilde W$, respectively, as $M|_{2,0}=4(X-1)B$. Thus in (6) replace the first and last columns by $G_*,M_*$, using $\pi/A_1\ne0$ and the nonzero scalings. This proves the necessary six-by-six coefficient determinant is zero, with columns
\[
                   G_*,\ \widetilde W,\ X\widetilde W,\ (d_0X-n)J,\ M_*,\ Y^6F((w/Y)X)
\]
in the coefficient basis $X,\ldots,X^6$. Here $w$ is the first physical truthful fixed node, so $s=w/Y$. No unknown continuous tableau coefficient remains in these columns.

## Two independent good places certify the contradiction

At each of 1321 and $10{,}000{,}019$, the five fixed interior roots are distinct simple values different from zero and the endpoint 1. In the characteristic-zero splitting field they are integral because their defining polynomial has unit leading coefficient. At a chosen place all possible ordered pairs of distinct positive physical fixed nodes $w,z_*$ reduce to the thirty ordered residue pairs. For each pair form the full quotient of $\mathbb F_p[Y]$ by $\mathcal K(Y,z_*/w)$; the verifier checks its degree ten is preserved (leading coefficient $375a^2$ is a unit). It computes the displayed six-column determinant by a division-free subset recurrence in that quotient, which need not be a field or reduced. The determinant has gcd **one** with $\mathcal K$ for all thirty pairs at both primes. The verifier additionally checks the relevant scalar guards and first-row coefficients are units in every quotient.

If a real candidate $Y$ existed, its degree-ten equation would make it algebraic over the fixed-node field and integral at any extension of the chosen place, since the leading coefficient is a unit. Its residue would be a root of the full reduced polynomial, and the polynomial marker determinant, which necessarily vanished in characteristic zero by (6), would have to vanish at that residue. The computed gcd precludes this. No reduction of $x,y,\delta,r$ or any arbitrary tableau coefficient was required. This completes the stated late five-active two-nonfixed exclusion. The complementary fixed-exceptional case and other solitary configurations are not excluded by this packet; it is a written proof with exact replay, not a native Lean certificate.
