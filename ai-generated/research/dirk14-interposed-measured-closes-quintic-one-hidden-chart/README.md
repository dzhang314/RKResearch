# An interposed measured row does not rescue the one-hidden quintic chart

**Theorem (real, chart-specific).** No order-fourteen DIRK tableau has the full real [quintic double-pole geometry and earned marked contexts](../dirk14-quintic-both-squares-forbid-fourth-forward-direction/README.md) with twenty physical stages: one zero initial measured origin, four further distinct nonorigin measured sites, fourteen distinct nonzero-mark rough sites and one hidden zero-weight stage. A rough site may share a clock with a measured site, or with the hidden stage. The genuine grade-three reverse context for $bg$ and genuine grade-four forward defect with weighted values $f=(c-\tau)g$ remain **assumptions of this chart**, not universal consequences of DIRK order. No unrestricted order-fourteen bound changes.

The kernel and two-square theorem forces each grade-six zero-model weighted vector into $f\mathcal P_2(c)$. Multiplication by enough powers of $c$ then bounds grade-five defects by $f\mathcal P_1$, grade four by $\mathbb R f$, and forces every grade-at-most-three defect to vanish on all weighted sites; fourteen distinct rough abscissae and nonzero marks justify comparing the two low-degree polynomials. The new ingredient is chronological: without assuming the hidden row is trapezoidal or placed second, these consequences force that placement, exactly three initial rough stages, and a uniquely positioned measured donor. Neither a rough nor a measured stage can follow.

## The first nontrivial forward action is earned, not assumed

Let $d=Ac-c^2/2$, using entrywise powers. The weighted entries of both $d$ and $Ad$ vanish by their grades, two and three. If $d$ were nonzero on the unique hidden site, $Ad$ would force every weighted row's tap to that site to be zero. Consider the earliest weighted stage with nonzero clock $t$; it exists because the scalar quadrature has nonorigin measured nodes. With no hidden tap and all earlier weighted clocks zero, its order-two and order-three weighted scalar equations would give $a_{ii}t=t^2/2$ and $a_{ii}t^2=t^3/3$, which are inconsistent. Thus $Ac=c^2/2$ holds on **all** rows.

No nonorigin measured stage can precede the hidden row, by the same earliest-nonzero-clock argument. Nor can a rough stage precede it: before the hidden stage all clocks would then be zero, so every nonleaf stage-weight vector is zero there by the rooted-tree recurrence and lower triangularity. A genuine zero-model formal combination also has zero constant term, and hence cannot attain the nonzero rough mark. The unique hidden row is therefore second. Its clock $r$ cannot be zero: if it were, the earliest nonzero weighted clock would again have only earlier zero-clock donors. The hidden row is trapezoidal by $Ac=c^2/2$. In particular
$$
 h=Ac^2-c^3/3,\qquad h_r=r^3/6\ne0
$$
is supported only there. The genuine grade-four vector $Ah$ is a constant multiple of $f$ on weighted sites. This multiple is nonzero, since otherwise all weighted taps to the hidden stage would again be zero. For the rest of the proof **use $Ah$ as the normalized mark**; this merely rescales the common nonzero rough marks, fixes its previously unconstrained hidden entry, and preserves the necessary cost-five and six forms. Consequently $Af=fL(c)$ and $A(cf)=fV(c)$ on weighted sites for an affine $L$ and a quadratic $V$. The scalar defects in costs four, five and six are $kf,fB(c),fU(c)$, respectively, with constant $k$, affine $B$, quadratic $U$. At each measured row these defects are zero.

The first nonorigin measured stage cannot have at most two rough predecessors: its tap to the hidden row is zero because $Ah=f$ vanishes there, and the moments against $f,cf$ remove all taps to at most two distinct nonzero-mark roughs. Only origin and current measured stage then remain, impossible for the first two scalar moments at a nonzero clock. The [preceding exact inlet theorem](../dirk14-pure-quadratic-four-consecutive-rough-inlet-exclusion/README.md) rules out four consecutive rough predecessors, including a shared measured origin. Thus there are exactly three rough stages first, normalized to $1,x,y$; then comes the first nonorigin measured clock $e$. In particular $e$ may coincide with one of the rough clocks: do not divide by any such clock difference.

## Annihilating two marked inputs fixes the first measured clock

Let $H=(X-1)(X-x)(X-y)$ and write the normalized three marks as $f(t)/f(1)$. The two measured equations $Af=A(cf)=0$ imply that the measured row's three rough tap coefficients are $\lambda/[ (f(t)/f(1))H'(t)]$, since the cardinal weights span the annihilator of constants and linears on three distinct sites. The scalar taps at $0,e$ are free in this reduction and the hidden tap is zero. Define
$$
 N_j=\sum_{t\in\{1,x,y\}}\frac{t^j}{(f(t)/f(1)) H'(t)}.
$$
The measured scalar moments on $X^{j+1}(X-e)$, $0\le j\le3$, give
$$
 \lambda(N_{j+2}-eN_{j+1})=-e^{j+3}/((j+2)(j+3)).
$$
These equations impose no nonzero assumption on an individual measured diagonal. Substitute the exact third-site shape and actual normalized marks, including the singular case from the preceding theorem. Eliminating the one common scale from the four displayed equations gives the following: after the forbidden earlier aliases and zero marks, the only real parameter satisfies $x^2-3x+1=0$. The irreducible positive factor $x^2-x+1$ contributes no real solution. In the quadratic algebra modulo $x^2-3x+1$, the first residual in $e$ is a nonzero multiple of $(e-x-1)^2$, and $y=x+1$. Thus **the first nonorigin measured row shares precisely the last rough clock**. The two conjugate real shapes give the reversed ordering of the same two internal Lobatto points after normalizing the measured endpoint to one.

## Keep the separate physical donor, and test both kinds of next row

For a candidate fresh rough clock $z$ let $F=f_z/f(1)$. Form its scalar residual $E(F)$ and two marked residuals $K_0(F),K_1(F)$ just as in the four-consecutive-rough proof, temporarily assigning all mass at $y$ to the rough donor there. (Both marked residuals are normalized by $f(1)$.) Now allow the actual free transfer of a tap $\delta$ from the rough donor at $y$ to the new measured donor at $y$. This does **not** change any scalar moment, but changes $K_0,K_1$ by $-\delta f(y)/f(1),-y\delta f(y)/f(1)$, respectively. Thus we must impose $E(F)=0$ and $K_1(F)-yK_0(F)=0$, not both of the old marked residuals individually. At the two allowed Lobatto shapes the resultant in $F$ is a nonzero scalar multiple of
$$
 z^4(z-1)^2(z-x)^2(z-y)^5 .
$$
The last three abscissae are existing roughs. For $z=0$ the original scalar equations on $X(X-1)(X-x)(X-y)$ and $X^2(X-1)(X-x)(X-y)$ exclude it, as in the [preceding calculation](../dirk14-pure-quadratic-four-consecutive-rough-inlet-exclusion/README.md); these inputs also vanish on the new measured donor $y$. Hence no next rough stage exists.

Could a second distinct nonorigin measured stage $m$ intervene instead? Its three rough taps are again on the same cardinal line. The unmarked taps at the separate origin, measured $y$, and candidate measured $m$ are left arbitrary. Test the scalar moments using $T=X(X-y)(X-m)$ and $XT$. Their values on all three unmarked donors vanish, so elimination of the one common rough scale yields the necessary minor
$$
 (JT)(m)\sum_t\frac{tT(t)}{(f(t)/f(1))H'(t)}
 -\big(J(XT)\big)(m)\sum_t\frac{T(t)}{(f(t)/f(1))H'(t)}=0,
 \qquad (Jp)(m)=\int_0^m p(s)\,ds .
$$
Modulo the same Lobatto quadratic the numerator is a nonzero multiple of $m^3(m-y)^3$. Both possibilities repeat a measured scalar node. This computation also covers a purported $m$ equal to either nonterminal rough abscissa; those values were not discarded in its derivation. No next measured stage exists either.

There must be a seventh physical stage, necessarily rough or nonorigin measured since the unique hidden stage and the origin have already occurred. Both possibilities are impossible. This excludes the entire specified one-hidden quintic chart at order fourteen, **not** other twenty-stage supports, other reverse contexts, or measured/rough constructions with distinct upper cost structure. The [order-thirteen construction](../dirk14-isotropic-delayed-quintic-real-order-thirteen/README.md) remains valid. Run **python -B replay.py** with Python 3 and python-flint 0.9.0; the [transcript](expected.txt) is exact rational and quadratic-field elimination on the actual causal rows. This is not a Lean-native order-fourteen theorem.
