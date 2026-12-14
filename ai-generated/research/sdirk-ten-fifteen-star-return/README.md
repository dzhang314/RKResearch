# A star opening cannot return to its quadratic graph before a clean seventh stage

**Theorem.** Consider a fifteen-stage strict SDIRK tableau of order at least ten over a characteristic-zero field, with exactly one vanishing quadratic stage defect. Choose either the original or the weighted-transpose chronology. Suppose row three has zero coefficient at column two (a star opening). If the clean stage is row seven, then none of rows four through six lies on the quadratic graph through the opening three pairs.

In particular, with the clean stage at original row nine and nine distinct nonzero-defect abscissae, if the reversed opening is a star at three singleton labels, the fourth singleton is **after** the clean stage in that chronology. The [previous coincident-clock exclusion](../sdirk-ten-fifteen-singleton-row-nine-coincident/README.md) additionally required the fourth and last abscissae to coincide. The theorem itself requires no abscissa-count assumption. This is a written proof with exact arithmetic, not a Lean certificate or a change to the real interval 15–17.

## 1. Two pure columns determine the fifth stage up to a dichotomy

Use the [singleton feasibility reduction](../sdirk-ten-fifteen-singleton-feasibility/README.md), which justifies reversal, gives distinct pairs, and identifies the pure space of grade four. In the chosen chronology let \(a\) be the clean Gauss node and \(\gamma\) its Gauss half-weight. Use normalized variables
\[
 X\coloneqq c/\gamma-1,\quad Z\coloneqq 2g/\gamma^2,\quad
 N\coloneqq A/\gamma-I,\quad
 \kappa(X)\coloneqq1+2X-X^2,\quad \Delta\coloneqq Z-\kappa(X).
 \tag{1}
\]
Matrix operations on polynomials mean actions on evaluated stage columns. The opening pairs are \((0,1),(u,h),(2-u,h)\), with \(h\coloneqq\kappa(u)\ne0\) and distinct clocks. The singleton primitive formulas give
\[
 2NX=\Delta,\quad NZ=XZ/h,\qquad
 4X(Z-h)=h\bigl((4-X)\Delta+3N\Delta\bigr).
 \tag{2}
\]
The last identity follows by substituting the formulas for \(N1,NX,NX^2,NZ\) into \(N\Delta\). Thus row four cannot have \(\Delta_4=0\): triangularity gives \((N\Delta)_4=0\), so (2) would repeat one of the opening pairs.

Write \(s\coloneqq X_4,\ t\coloneqq X_5,\ z_s\coloneqq Z_4,\ z_t\coloneqq Z_5\). The key is that any pure grade-four column vanishing on the first three rows is a multiple of \(Z\Delta\). Indeed it belongs to \(Z\,\mathrm{span}\{1,X,X^2,Z\}\); on the three distinct opening clocks the quotient vanishes after substituting \(Z=\kappa(X)\). Apply this to
\[
 N(XZ),\qquad 4N(X\Delta)-(3X-2)N\Delta+\Delta.
\]
Both are pure: replace \(Z\) by zero and \(N\) by the primitive from \(-1\) minus the identity, and both scalar polynomials vanish. They vanish at the first three rows by the star. At row four, \(N(XZ)=hNX\) since \(XZ=hX\) on its predecessors. The second column equals \(\Delta_4\) there. Hence globally
\[
 2N(XZ)=hZ\Delta/z_s,\qquad
 4N(X\Delta)-(3X-2)N\Delta=\Delta(Z/z_s-1).
 \tag{3}
\]
Apply \(N\) to the last equation of (2) and use (3) to eliminate the right-hand product. This yields the **global star identity**
\[
 3N(X\Delta)=2X\,N\Delta+N^2\Delta .
 \tag{4}
\]
Since \(\Delta\) first becomes nonzero at row four, (4) and (3) at row five give
\[
 (3s-2t)(N\Delta)_5=0,\qquad
 (4-s)(N\Delta)_5=2\Delta_5(z_t/z_s-1).
 \tag{5}
\]
The latter follows also from \(X(Z-h)=h(4-s)\Delta/4\) on the first four rows. Thus a nonzero fifth-row value of \(N\Delta\) forces \(t=3s/2\); if that value is zero, (2) and distinctness give \(\Delta_5\ne0\), so \(z_t=z_s\).

## 2. A return to the graph has a prescribed clock

The first complete-intersection polynomial has trace
\[
 r(X)\coloneqq \left.\frac{L_5(c)}{c-a}\right|_{c=\gamma(1+X)},\qquad
 R_0+R_1X\coloneqq r(X)\bmod\kappa(X),
 \tag{6}
\]
where \(L_5\) is monic shifted Legendre. Its restriction to \(Z=\kappa(X)\) has degree at most four and remainder \(R_0+R_1X\), with \(R_0\ne0\) by the replay. Any fourth nonzero-defect pair on the graph has clock distinct from all three opening clocks; hence the restriction is proportional to \(X(h-\kappa(X))(X-v)\) for that clock \(v\). Reducing modulo \(\kappa\) gives
\[
 v=2-R_1/R_0\ne6.
 \tag{7}
\]
At such a row \(j\), (2) gives \((N\Delta)_j\ne0\). Equations (3) and (4) there yield
\[
 (N(X\Delta))_j=\tfrac{3v-2}{4}(N\Delta)_j,\qquad
 (N^2\Delta)_j=\tfrac{v-6}{4}(N\Delta)_j .
 \tag{8}
\]
In particular \(j=5\) is impossible since \(N^2\Delta\) vanishes through row five. This part does not use the clean position, only that the first five rows are dirty.

## 3. At row six, two quadratics in the fourth clock would have to agree

Suppose \(\Delta_6=0\) and row seven is clean. Its primitive is exact on all grade-through-four inputs. Removing its unit diagonal in \(A/\gamma\) gives the scalar functional and three moments
\[
 b\coloneqq a/\gamma-1,\qquad
 \mathcal L f\coloneqq\int_{-1}^{b} f(X)\,dX-f(b),\qquad
 (m,n,o)\coloneqq(\mathcal L\kappa,\mathcal L(X\kappa),\mathcal L(X^2\kappa)).
 \tag{9}
\]
On the first six rows \(\Delta\) is now supported only at four and five. Since the scalar trace of \(\Delta\) is \(-\kappa\) and \(Z\Delta\) is pure, putting \(d_j\coloneqq-N_{7j}\Delta_j\) gives
\[
 (m,n,o)=d_4(1,s,s^2)+d_5(1,t,t^2),\qquad
 d_4 z_s+d_5 z_t=0 .
 \tag{10}
\]
The exact guards are \(m\ne0\) and \(n^2-mo\ne0\). Hence \(s\ne t\), both masses are nonzero, and \(z_s\ne z_t\). By (5), \((N\Delta)_5\ne0\) and \(t=3s/2\). Substituting this into \(o-(s+t)n+stm=0\) gives
\[
 F(s)\coloneqq 3ms^2-5ns+2o=0 .
 \tag{11}
\]

A second condition comes from the same rows acting on the sixth. Subtract \(s(N\Delta)_6\) from the first equality of (8); the second equality uses only the fifth column of \(N\) there:
\[
 (t-s)N_{65}\Delta_5=(\tfrac{3v-2}{4}-s)(N\Delta)_6,\qquad
 N_{65}(N\Delta)_5=\tfrac{v-6}{4}(N\Delta)_6 .
\]
Multiply the second identity by \(4-s\), use (5), and substitute \(z_t/z_s-1=-m(t-s)/(n-ms)\) from (10). Cancelling \((N\Delta)_6\ne0\) gives
\[
 G(s)\coloneqq 2m(4s-3v+2)-(v-6)(4-s)(n-ms)=0 .
 \tag{12}
\]
But \(F,G\) are coprime for all five Gauss choices. This proves the theorem. In the nine-clock corollary the singleton graph is exactly \(Z=\kappa(X)\) by the [three opening singleton labels](../sdirk-ten-fifteen-singleton-row-nine-star/README.md); therefore none of rows four to six can carry the remaining singleton.

## Exact replay

Run `sha256sum -c SHA256SUMS`, `python3 ../../tools/verify-inputs-v1.py .` and `python3 -B check.py | diff - exact-replay.log`. The shared verifier and the singleton feasibility argument are taken at the revision in `SOURCE-REVISION`. At each split prime 313 and 1997 the checker uses every root of \(L_5\), computes the corresponding Gauss half-weight and verifies all scalar guards and the nonzero resultant of (11) and (12). The monic polynomial has integral coefficients locally at either prime; the denominators defining all the subsequent constants are units there by the checks. Thus a vanishing resultant at any characteristic-zero Gauss choice would reduce to zero at one of the five tested roots, which it does not. No unknown clock, stage entry or star gap is reduced. The argument does not require \(s\) to be algebraic a priori.
