# A clean seventh stage forces an arithmetic opening at the strict SDIRK10 floor

**Theorem.** Let a fifteen-stage strict SDIRK tableau over a characteristic-zero field have rooted-tree order at least ten and exactly one zero quadratic stage defect. In either the original or the weighted-transpose chronology, if that zero is at row seven then the third row must have a nonzero coefficient at column two. Its first three abscissae form an arithmetic progression.

In particular a unique zero at original row nine forces the arithmetic opening **in reverse**. This excludes the entire star opening, not just a placement of the fourth singleton among nine dirty clocks. No count or ordering of the abscissae and no sign assumption is needed. This is a written proof with exact arithmetic; it neither excludes the arithmetic opening nor narrows the unrestricted real interval 15–17.

**Idea.** Under a star opening a certain weight vector vanishes on rows one through three. Its first three iterated images under a strictly triangular matrix must then travel through rows four, five and six to reach the clean stage. Exact evaluation there fixes six moments. Three applications of the *same* grade-four interpolation argument turn these moments into a cubic for the fourth clock. At every root the three intervening rows require incompatible values of two scalars.

## 1. One interpolation argument for three columns

Use the [singleton feasibility reduction](../sdirk-ten-fifteen-singleton-feasibility/README.md), which supplies the genuine reversal, the Gauss abscissa \(a\) of the clean stage, the common diagonal \(\gamma=\omega_a/2\) and exact scalar evaluation at that stage through grade five. In the chronology with clean stage seven use
\[
 X\coloneqq c/\gamma-1,\quad Z\coloneqq 2g/\gamma^2,\quad
 N\coloneqq A/\gamma-I,\quad \kappa(X)\coloneqq1+2X-X^2,\quad
 \Delta\coloneqq Z-\kappa(X).
 \tag{1}
\]
Expressions acted on by matrices stand for columns evaluated on the actual stages; products of columns are entrywise. In a scalar representative \(Z\) is zero, and \(N\) acts by
\[
 (\mathcal J f)(X)\coloneqq\int_{-1}^X f(y)\,dy-f(X).
 \tag{2}
\]

Assume the opening is a star: \(A_{32}=0\). The first three normalized pairs are \((0,1),(u,h),(2-u,h)\) with distinct clocks and \(h\coloneqq\kappa(u)\ne0\). The primitive formulas (13) of the singleton reduction give
\[
 2NX=\Delta,\quad NZ=XZ/h,\qquad
 4X(Z-h)=h\bigl((4-X)\Delta+3N\Delta\bigr).
 \tag{3}
\]
For the last equality expand \(N\Delta\) using (1). In particular \(\Delta_4\ne0\): otherwise \((N\Delta)_4=0\) by triangularity, so (3) would repeat one of the opening pairs, contrary to pair distinctness.

**Interpolation.** Any pure column of grade at most four vanishing at the first three rows is a multiple of \(Z\Delta\). Indeed the pure space is \(Z\,\mathrm{span}\{1,X,X^2,Z\}\). Substituting \(Z=\kappa(X)\) into the quotient by \(Z\) gives a quadratic vanishing at three distinct clocks.

Apply this to \(N(XZ)\) and \(4N(X\Delta)-(3X-2)N\Delta+\Delta\). Both vanish on the opening, and both are pure by (2); in particular \(-4\mathcal J(X\kappa)+(3X-2)\mathcal J\kappa-\kappa=0\). At row four, \(N(XZ)=hNX\) since \(XZ=hX\) on its predecessors. The second column equals \(\Delta_4\) there. Hence
\[
 2N(XZ)=hZ\Delta/Z_4,\qquad
 4N(X\Delta)-(3X-2)N\Delta=\Delta(Z/Z_4-1).
 \tag{4}
\]
Apply \(N\) to the last equation of (3) and use (4) to obtain two global identities:
\[
 \begin{aligned}
 3N(X\Delta)&=2X\,N\Delta+N^2\Delta,\\
 3\Delta(Z/Z_4-1)&=(6-X)N\Delta+4N^2\Delta.
 \end{aligned}
 \tag{5}
\]

The third application incorporates the clean coordinate. Let \(\mathcal P_5\) be the monic shifted Legendre polynomial. Define
\[
 r(X)\coloneqq\left.\frac{\mathcal P_5(c)}{c-a}\right|_{c=\gamma(1+X)},\qquad
 R_0+R_1X\coloneqq r(X)\bmod\kappa(X),\qquad
 V(X)\coloneqq R_0(X-2)+R_1 .
 \tag{6}
\]
As \(XV\equiv r\bmod\kappa\) and \(3\mathcal J\kappa=(X-4)\kappa+4X\), the following is a quadratic:
\[
 K(X)\coloneqq \frac{3V(X)\mathcal J\kappa(X)-4r(X)}{\kappa(X)} .
 \tag{7}
\]
The column \(K(X)\Delta-3V(X)N\Delta\) has scalar representative \(4r\). By (3) of the singleton reduction the same is true of the grade-four column supported at row seven with value \(4r(a/\gamma-1)\). Their difference is pure and vanishes on the three opening rows. Calibrating at row four as before yields, with \(s\coloneqq X_4\), on all rows except seven
\[
 K(X)\Delta-3V(X)N\Delta=K(s)Z\Delta/Z_4 .
 \tag{8}
\]
In particular we need no equation for a second complete-intersection curve.

## 2. The clean stage determines the intervening clocks

Write \(t\coloneqq X_5,\ w\coloneqq X_6,\ b\coloneqq a/\gamma-1\). Use the following constants, computable from \(a\) alone:
\[
 m_i\coloneqq[\mathcal J(X^i\kappa)](b)\ (0\le i\le2),\qquad
 n_i\coloneqq[\mathcal J(X^i\mathcal J\kappa)](b)\ (0\le i\le1),\qquad
 e\coloneqq[\mathcal J^3\kappa](b).
 \tag{9}
\]
Exactness through grade five and the vanishing on the opening give, with \(\lambda_j\coloneqq-N_{7j}\),
\[
 m_i=\sum_{j=4}^6\lambda_j X_j^i\Delta_j,\qquad
 n_i=\sum_{j=4}^6\lambda_j X_j^i(N\Delta)_j,\qquad
 e=\lambda_6(N^2\Delta)_6 .
 \tag{10}
\]
The replay verifies \(e\ne0\), so \((N\Delta)_5\ne0\) since \((N^2\Delta)_6=N_{65}(N\Delta)_5\). At row five the first equation of (5) gives \(t=3s/2\). In particular \(s\ne t\), since \(s=0\) would force \(\Delta_4=0\) by (3). Also \(\Delta_5\ne0\): otherwise (5) forces \(t=6\) and (8) forces \(V(6)=0\), contrary to the guard.

Set
\[
 H(s)\coloneqq m_2-(s+t)m_1+st\,m_0,\qquad
 W(s)\coloneqq e+2(n_1-tn_0),\qquad
 L\coloneqq (N\Delta)_5/\Delta_5 .
 \tag{11}
\]
Here and below \(t=3s/2\) in polynomials in \(s\). From (10),
\[
 H(s)=\lambda_6(w-s)(w-t)\Delta_6,\qquad
 n_1-tn_0=\lambda_6(w-t)(N\Delta)_6 .
 \tag{12}
\]
It follows that \(w\ne t\): otherwise \(s=2n_1/(3n_0)\) and \(H(s)=0\), whereas the replay verifies \(n_0\ne0\) and \(H(2n_1/(3n_0))\ne0\).

At row six, write \(N(X\Delta)=sN\Delta+(t-s)N_{65}\Delta_5\) and use the first identity of (5). Multiplication by \(\lambda_6\) and (12) give \(LW(s)=3(t-s)e\). At row five the remaining identities of (5) and (8) give
\[
 K(t)-K(s)=\bigl((4-s)K(s)/2+3V(t)\bigr)L.
\]
Eliminating \(L\) yields a cubic, since the divided difference of the quadratic \(K\) is affine:
\[
 P(s)\coloneqq W(s)\frac{K(t)-K(s)}{t-s}
       -3e\bigl((4-s)K(s)/2+3V(t)\bigr)=0 .
 \tag{13}
\]
To find the sixth clock, multiply the first sum of (10) by the coefficients of \((X-s)(X-w)\) and the second by those of \(X-w\). Only row five contributes in each case. Thus
\[
 L[m_2-(s+w)m_1+swm_0]=(t-s)(n_1-wn_0),\qquad
 w=\frac{n_1 W(s)-3e(m_2-sm_1)}{n_0 W(s)+3e(sm_0-m_1)} .
 \tag{14}
\]
The replay verifies \(W(s)\), \(H(s)\) and the denominator of (14) are nonzero at every root of (13). In particular \(\Delta_6\ne0\) by (12).

## 3. The three rows cannot share the two remaining scalars

For \(j=4,5,6\) use
\[
 L_j\coloneqq(N\Delta)_j/\Delta_j,\quad
 M_j\coloneqq(N^2\Delta)_j/\Delta_j,\quad
 z_j\coloneqq Z_j/Z_4,\quad y_j\coloneqq 3L_j+4-X_j .
 \tag{15}
\]
All are now fixed by \(s\). Indeed \(L_4=M_4=M_5=0,\ L_5=L\), and (10), (12) and (5) give
\[
 L_6=\frac{(n_1-tn_0)(w-s)}{H(s)},\qquad
 M_6=\frac{e(w-s)(w-t)}{H(s)},\qquad
 z_j=1+\frac{(6-X_j)L_j+4M_j}{3}.
\]
The last equation of (3) divided by \(hZ_4\) says the three rows
\[
 \bigl(y_j z_j,\quad 4X_j-y_j\kappa(X_j),\quad -4X_jz_j\bigr)
 \tag{16}
\]
all annihilate \((1,1/Z_4,1/h)^\top\). But the determinant of (16) is nonzero at every root of (13), a contradiction. The other opening is arithmetic by (12) of the singleton reduction.

## Exact replay

Run `sha256sum -c SHA256SUMS`, `python3 ../../tools/verify-inputs-v1.py .` and `python3 -B check.py | diff - exact-replay.log`. The shared verifier and the singleton feasibility argument are taken at the revision in `SOURCE-REVISION`.

At each split prime 313 and 1997 the checker uses every root of the monic shifted Legendre polynomial. It verifies all scalar guards, the nonzero leading coefficient of (13) and the required units in the **entire quotient by the cubic**, by inverting multiplication matrices. The cubic need not split or be squarefree. The Gauss node is integral locally at either prime and the checked denominators are units. The cubic has unit leading coefficient, so any characteristic-zero root is integral at a place over the prime as well. A zero of a checked denominator or of the final determinant would therefore give a zero at a root of the reduced cubic in a residue extension, impossible for a tested unit. Neither \(u\) nor any unknown tableau coefficient is reduced.
