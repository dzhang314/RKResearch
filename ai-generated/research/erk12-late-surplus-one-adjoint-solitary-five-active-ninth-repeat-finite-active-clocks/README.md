# Finite active abscissae in the remaining five-active chart

**Theorem.** In the solitary-defect, nonzero-spreading-quadratic, two-rank-two-fibre case of the real neutral aligned full-spread late-surplus nineteen-stage order-twelve chart with one length-one adjoint escape and single-clock second adjoint, the [earlier-origin closure](../erk12-late-surplus-one-adjoint-solitary-five-active-early-first-origin-complete-exclusion/README.md) leaves the original chronology
\[
                    0,\ f/s\ ({\rm dirty}),\ 1,2,2,x,x,Y,Y,b ,
\]
where the ninth row is the first individually truthful nonzero clean row, and the eighth and tenth rows are the ordinary nontruthful active profiles at $Y$ and $b$, both nonzero. The scalar state $(v_b,\chi_b)$ of the tenth physical row is uniquely rational in $Y,b$, with no singular exception: its apparent singular locus is impossible on the real chart. Moreover the five active physical abscissae $s,2s,sx,sY,sb$ belong to a **finite algebraic set** (the union of explicitly defined root sets over the fixed Lobatto node field). This holds whether either exceptional label is fixed or both are nonfixed, without a three-pool or total-clock hypothesis. It does **not** assert that all candidate roots are feasible, that all original coefficients or the dirty abscissa $f$ are finite, or that real nineteen-stage order-twelve methods are impossible. The unrestricted interval remains 19–20.

## The scalar states of the last active label have no singular case

Use the functions and notation of the [exact ninth-repeat continuation](../erk12-late-surplus-one-adjoint-solitary-five-active-ninth-repeat-next-profile/README.md). In particular $x=Y(Y-2)(2Y-5)/D(Y)$ with $D=3Y^2-15Y+20$, $u=(Z-2I)v$, $k=\chi+(Z+7I)u/4$, and $g=(Z-xI)u$. The original scale determines $u_8,k_8,v_8$ uniquely; all denominators in the exact two affine equations $E_0(z,v,k)=E_2(z,v,k)=0$ for the tenth row have been audited in characteristic zero. The pure active labels $1,2,x,Y,b$ are pairwise distinct and nonzero, with $Y,x\ne0$.

Divide the coefficients of $v$ in the two affine rows by $(X-2)(X-x)$ to use unknowns $g,k$, leaving scalar terms unchanged. This division is valid at the target $b\notin\{2,x\}$. Write the resulting rows as
\[
                 A_0g+B_0k+C_0=0,\qquad A_2g+B_2k+C_2=0 .
\]
Here all coefficients are exact rational functions in $X,Y$, $X$ denoting the proposed tenth-stage label. Their two-by-two coefficient determinant has numerator
\[
                             (X-Y)\mathcal L(X,Y),
\]
where $\mathcal L$ has bidegree $(1,18)$ as checked by exact calculation. Its two coefficients in $X$ have gcd one in $\mathbb Q[Y]$.

Suppose this determinant vanished at the actual $X=b\ne Y$. Then both direct Cramer numerators
\[
                   B_0C_2-C_0B_2,\qquad A_2C_0-A_0C_2
\]
would vanish there too, by the actual linear equations. Take their polynomial numerators and remove factors of the following *guard product* to saturation in $\mathbb Q[X,Y]$: $X(X-1)(X-2)(X-Y)(D(Y)X-Y(Y-2)(2Y-5))$, and the known nonzero $Y$ factors from the previous packet (including $Y,Y-1,Y-2,2Y-5,D,C,Y^2-10Y+20,Y^2-6Y+10,D(Y)^2D(x)$ and the numerators of $x-1,x-2$). All removed factors are actual nonzero factors on the chart, by the distinctness of the five active labels and the previous exact amplitude calibration. Here $C=6Y^4-60Y^3+225Y^2-360Y+200$.

The exact two resultants in $X$ of these two saturated numerators with $\mathcal L$ have gcd, up to a nonzero rational constant, the product of two irreducible polynomials of degree 8 and 14. The verifier constructs them directly (no modular substitution in this step). This is a necessary resultant condition even if either polynomial's specialized leading coefficient vanishes: a common finite root makes the Sylvester resultant zero.

The degree-eight factor has **no real roots**, by exact Sturm count. The degree-fourteen factor divides $\mathcal L(1,Y)$ and is coprime to the coefficient of $X$ in $\mathcal L$. Thus on any of its roots the only finite zero of the affine polynomial $\mathcal L(X,Y)$ is $X=1$. The actual $b\ne1$, excluding that factor as well. No singular case is possible.

Consequently the actual $g_b,k_b$ equal the uniquely determined rational functions obtained by direct Cramer:
\[
                         g(X,Y)=\frac{B_0C_2-C_0B_2}{A_0B_2-A_2B_0},
 \qquad                 k(X,Y)=\frac{A_2C_0-A_0C_2}{A_0B_2-A_2B_0}.
\]
At $X=b$, $u_b=g_b/(b-x)$ and $v_b=u_b/(b-2)$; $\chi_b=k_b-(b+7)u_b/4$. These identities no longer depend on either of the unknown initial cubic differences at $2,x$, or on an individual origin or dirty coefficient.

## Two fixed-supported inputs determine the fifth label rationally if both exceptions are nonfixed

Write $Q=X(X-1)(X-2)(X-x)$, $J_Q=I_Q$, $M=(X-Y)Q$, and $I_F(X)=\int_0^X F(t)\,dt$. Define
\[
 G_0=X(X-2)(X-x)\left[-\tfrac14
                    +(X-1)\frac{v_8/Y+1/4}{Y-1}\right].
\]
It interpolates the observed actual $g$ at all earlier nontruthful labels $0,1,2,x,Y$; the value at 1 is $(1-x)/4$ and at $Y$ is $(Y-x)u_8$. Since $M(b)\ne0$, put
\[
 a=\frac{g(b,Y)-G_0(b)}{M(b)},\qquad
 \eta=\frac{J_Q(b)-g(b,Y)+4k(b,Y)/5}{M(b)}.
\]
These are actual known rational functions: the true identity $LQ=(Z-xI)S-U=J_Q(\mathbf z)-g+4k/5$ on clean stages shows $\eta=(LQ)_{10}/M(b)$.

Let $G=G_0+aM$ and $J^\ast=J_Q-\eta M$. Use the genuine input $\mathbf G=G(\mathbf z)-G(f/s)d/d_f-g$, and $\mathbf J^\ast=LQ-\eta\mathbf M$ with $\mathbf M=M(\mathbf z)-M(f/s)d/d_f$. Both have grade at most five and these scalar models. They vanish on the observed ordinary nontruthful profiles (including the new fifth $b$) and on the two profiles of each exceptional label, as well as the initial dirty row. If both exceptional labels $2,x$ are nonfixed, those observations, plus the initial dirty row if its numerical label is shared, span the full local feature space there. On the ordinary rank-one label the entire nontruthful profile is fixed by the genuine $v^2$ identity and the marker. On other dirty labels $v=\chi=0$, hence $LQ=0$. Thus both inputs vanish on **every** dirty or nontruthful clean stage and have their scalar values on each individually truthful row.

At the first truthful $Y$, $M(Y)=0$ and $J_Q(Y)\ne0$ because its actual nonzero tap to stage 8 is $J_Q(Y)/Q(Y)$. Set $\rho=G_0(Y)/J_Q(Y)$. The true input $\mathbf G-\rho\mathbf J^\ast$ also vanishes at every truthful $Y$ and at the origin. There is a second distinct truthful nonzero physical fixed label: with both exceptional labels nonfixed, at most the three ordinary active labels can remove positive fixed labels from the individually truthful set, leaving at least three. Denote this next distinct truthful label by $Z_*=rY$, where $r$ is the ratio of two distinct interior fixed nodes (neither is the terminal endpoint as at least three such labels are truthful and that endpoint is stage 19). Its original strict predecessors have zero values of this genuine input. Consequently
\[
                 I_{G_0-\rho J_Q}(rY)+(a+\rho\eta) I_M(rY)=0 .     \tag{1}
\]
The rational expressions for $a,\eta$ in a proposed label $X$ are exact by the nonsingular state law. The verifier forms (1) as a rational function in $X,Y,r$ and clears its denominators (all nonzero on any actual candidate). Removing only the nonzero factors $r^2(r-1)^2Y^4$ from its polynomial numerator gives a polynomial of multidegree $(1,27,2)$, affine in $X$:
\[
                           C_1(Y,r)X+C_0(Y,r)=0 .                  \tag{2}
\]
For each of the twenty ordered ratios of distinct physical interior fixed nodes, the $Y$ degrees of $C_1,C_0$ are 26 and 27, as proved by the degree-preserving reduction at each of the two split primes 1321 and $10{,}000{,}019$. Their gcd is one in every reduced pair, so the characteristic-zero specialized polynomials have no common root (the resultant is nonzero, without reducing an arbitrary real $Y$). Hence at an actual candidate $C_1(Y,r)\ne0$, and the fifth label is the rational function $b=-C_0(Y,r)/C_1(Y,r)$.

## The marker cuts the possibly continuous scale to a finite algebraic set

Let $w=sY$ be the interior physical first truth node, and $F=X(132X^5-330X^4+300X^3-120X^2+20X-1)$. Its actual terminal marker on clean stages has the representation $uA_m+kB_m$, with quadratic/affine multiplier degrees. The coefficients fitted on the earlier profiles are exactly
\[
 B_m(2)=F(2s)/J_B(2),\quad B_m(x)=F(xs)/J_B(x),\quad
 A_m(x)=0,\quad A_m(1)=4[F(s)-J_B(1)B_m(1)],\quad
 A_m(Y)=-k_8B_m(Y)/u_8 ,
\]
where $J_B=5I_B/4$, $s=w/Y$. The last equation uses the nontruthful eighth row at the physical interior fixed node $w$; $F(w)=0$. These interpolation formulas were proved in the previous packet also when some exceptional label is fixed. The actual tenth row is preterminal, so its original marker equation is
\[
                     A_m(b)\frac{g(b,Y)}{b-x}+B_m(b)k(b,Y)-F(sb)=0. 	ag{3}
\]
This only uses the actual old observations and the exact rational state at the new fifth row, not constancy on any later exceptional peers.

When both exceptional labels are nonfixed, substitute the just determined rational function $b(Y)$ from (2) into (3). For each fixed pair $w,z_*$ (with $r=z_*/w$), the result is a rational function of $Y$ over the fixed-node field. It is **not identically zero**. The verifier proves this nonidentity by the single rational test value $Y=3$: at each split prime, in every one of the twenty ordered physical pairs, the coefficient $C_1(3,r)$ is a unit, all needed rational-function denominators at $b(3)$ are units, and the value of (3) is nonzero. If that characteristic-zero rational function were identically zero, every well-defined such reduction would vanish. This use of a test point is a *polynomial nonidentity certificate*, not an exclusion or exhaustive test of candidate abscissae. Thus any admitted $Y$ is a root of a nonzero univariate polynomial over an algebraic number field, namely the numerator of the rational function in (3) after substitution. It has finitely many roots; the fifth $b$ is determined by $Y$.

When either exceptional label is fixed, (2) was not required because $\mathbf J^\ast$ might not vanish on later nontruthful exceptional profiles. But $Y$ is already finite: if $2s=a_*$ is fixed then $Y=2w/a_*$, and if $sx=a_*$ is fixed then
\[
 (2-3r)Y^2+(-9+15r)Y+10-20r=0,qquad r=a_*/w .
\]
The necessary equations use only $x=x(Y)$. The fifth $b$ is still constrained by (3), and this rational function of $b$ is **not identically zero for any real candidate $Y$**. The verifier checks this in the full quotient by the linear or quadratic $Y$ equation at the two split primes. These equations retain degree and have unit leading coefficient. There are 25 ordered possibilities with first $w$ interior and a different positive exceptional node $a_*$ (including 1); in the fixed-resonance case the pair $(w,a_*)=(1/2,1)$ is disallowed since it gives $Y=1$ contrary to distinctness. The residue of this pair is uniquely identified because all five interior roots remain distinct and include the midpoint at the chosen places. For all other pairs in each placement, evaluating the exact rational function (3) at the integer $b=3$ or $6$ gives a unit in the full candidate quotient, with every relevant denominator a unit. A hypothetical actual candidate $Y$ is algebraic and integral there by its linear or quadratic equation. In any extension place its reduction gives nonzero evaluation at the chosen integer, so (3) cannot be identically zero as a rational function of $b$ at that actual $Y$. Hence it likewise has finitely many possible roots for the fifth label. No integrality of the unknown candidate $b$ is needed for this nonidentity claim.

In every placement we now have a finite algebraic root set containing $Y,b$. The observed $x$ is the stated rational function of $Y$, and the physical scale $s=w/Y$ with $w$ among five fixed nodes. This proves the claimed finiteness of the five active physical abscissae without imposing any rationality assumption on them in advance. No finite root has been called a tableau or excluded merely by these nonidentity checks; full elimination of the remaining root sets and possible continuous dirty/coefficient variables is still necessary. This is a written exact reduction, not a native Lean certificate.
