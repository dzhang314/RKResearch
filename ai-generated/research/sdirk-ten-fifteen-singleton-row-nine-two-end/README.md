# The three-singleton star also forces a doubled label at the opposite end

**Scope.** Use the companion proof's assumptions: fifteen-stage strict SDIRK of rooted-tree order at least ten over a characteristic-zero field; one vanishing quadratic defect; nine distinct dirty abscissae; and the first three physical rows in the chosen chronology form a star at three singleton dirty labels. The last physical row is at a doubled label. If the fourth-row clock is different from that last clock, the two polynomials of the singleton feasibility reduction are determined by the two normalized clocks at rows two and four. This is a necessary reduction, not a claim of interpolation feasibility, a row-nine exclusion, or a change to the real interval 15–17.

## 1. Force the opposite endpoint to be doubled

Keep the companion notation: normalized \(X=c/\gamma-1\), \(Z=2g/\gamma^2\), \(u=X_2\), \(w=2-u\), \(\kappa(X)=1+2X-X^2\), \(k=\kappa(u)\ne0\), and \(U(X)=X(X-u)(X-w)\). The second complete-intersection equation has its singleton graph \(Z=\kappa(X)\). The fourth singleton has normalized clock \(v\) determined by
\[
       R_0+R_1X\coloneqq r(X)\bmod\kappa(X),
       \qquad v=2-R_1/R_0 .
 \tag{1}
\]
Here \(r(X)=r_0(\gamma(1+X))\) is the normalized degree-four trace with the single clean Gauss node omitted.

The first row after genuine weighted transposition has abscissa \(\gamma\) and equals the reflection of the last abscissa before transposition. The actual last clock in the chosen chronology is therefore
\[
              \ell\coloneqq 1/\gamma-2 .
 \tag{2}
\]
The clean index is in rows six through ten by the singleton reduction, so row fifteen is dirty. It cannot revisit any of the first three singleton labels. If it were a singleton, it would consequently have clock \(v\). But
\[
     \gamma R_0(v-\ell)=(4\gamma-1)R_0-\gamma R_1 .
 \tag{3}
\]
The right-hand side is nonzero at all five Gauss nodes, by the exact guard below. Thus the last row is doubled, without sorting any stages by abscissa. For original physical row nine with the star read in reverse, this certifies that the original first row is at a doubled label.

## 2. Conditional two-clock reconstruction, without a feasibility assertion

Let \(s\) be the normalized fourth-row clock, already known to be doubled. Its deviation from the singleton graph, \(d\), is forced by the first-four-row chronology:
\[
 d\coloneqq \frac{4U(s)}{(k+4)s-4k},
 \qquad z_4\coloneqq \kappa(s)+d .
 \tag{4}
\]
Indeed the first three singleton clocks are distinct from \(s\), so \(U(s)\ne0\) and the uncleared row-four identity ensures its denominator is nonzero. Also \(z_4\ne0\) since row four is dirty. The first polynomial is \(P(X,Z)=r(X)-ZQ_0(X)-qZ^2\). The companion proof gives its restriction to the graph, and hence
\[
 \begin{aligned}
 F(X)&\coloneqq P(X,\kappa(X))=\frac{R_0}{k}U(X)(X-v),\\
 H(X)&\coloneqq \frac{r(X)-F(X)}{\kappa(X)}=Q_0(X)+q\kappa(X),\\
 q&=\frac{r(s)-z_4H(s)}{z_4d},\qquad Q_0=H-q\kappa .
 \end{aligned}
 \tag{5}
\]
The exact polynomial division in \(H\) also follows from (1), which identifies the two remainders. The scalar \(R_0/k\) is fixed by the trace, not a chosen leading coefficient. Thus \(P\) is fixed for given \(u,s\); it remains necessary to check \(q\ne0\).

For the second polynomial, use the normalization \(T=S+ZD\) with \(\deg D\le5\), \(S=\rho+rL\), and \(\rho(X)=\rho_0(\gamma(1+X))\) for the fixed monic cubic \(\rho_0\) in the original clock. In passing from the unnormalized defect \(g\) to \(Z\), \(D\) includes the factor \(\gamma^2/2\); the scalar trace \(S\) is simply composed with \(c=\gamma(1+X)\). The singleton graph and the nine-clock factorization give \(S=-\kappa D\). If \(\beta_j\) for \(1\le j\le4\) are the normalized retained Gauss nodes, none of \(\kappa(\beta_j)\) or \(D(\beta_j)\) vanish, since \(\rho(\beta_j)\ne0\). In particular neither doubled clock in (4) and (2) is a retained Gauss node. The prescribed values are
\[
         D(\beta_j)=-\rho(\beta_j)/\kappa(\beta_j),
         \qquad D(s)=D(\ell)=0 .
 \tag{6}
\]
If \(s\ne\ell\), these are six evaluations at distinct clocks and determine \(D\), including its scale; then \(S=-\kappa D\) determines \(T\). If \(s=\ell\), there are only five independent interpolation evaluations and an affine line of possible degree-at-most-five \(D\)'s before the remaining feasibility tests. This case is not discarded. Neither interpolation asserts fourteen distinct simple intersections, all admissible real roots, or the subsequent chronological tests.

## Exact guard

Run `python3 -B check.py ../sdirk-ten-fifteen-singleton-row-nine-star | diff - exact-replay.log`. The checker verifies the companion's manifest and arithmetic replay, reuses its five \(R_0,R_1,\gamma\) triples at each split prime, and tests the additional guard (3). Every denominator is a unit by the companion audit; a nonzero residue at each reduction makes the algebraic number nonzero in characteristic zero. No unknown stage clock, defect, or star gap is reduced. The companion's files are unchanged.
