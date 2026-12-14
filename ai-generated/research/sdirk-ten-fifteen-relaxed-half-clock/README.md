# A real relaxed central chart passes the cross-cut tests but fails row two

**Proposition.** There exist exact real algebraic singleton moment data with its clean pair designated for the eighth position, all fourteen other defects nonzero, and both seven-stage halves of grades three and four having ranks six and seven respectively. The data satisfy both global intersection relations, all weighted moments through degree nine, the prescribed first and last pairs, and the three cross-center primitive tests of the [half-clock result](../sdirk-ten-fifteen-half-clock/README.md). Yet **no** other pair can be physical row two, even if the pairs are reordered. These data are not a Runge–Kutta method.

## 1. Choose the profiles and their link

Take the clean Gauss node \(a=1/2\), \(\gamma=32/225\), and work in \(Y=2x-1\) with actual (not rescaled) quadratic defect \(z\). Put
\[
 t=\text{the root in }(1.0163,1.0164)\text{ of }
             11025t^4+5100t^3-4490t^2-8628t-3711 .
\]
The bracket has exact rational endpoints. Define
\[
 d=45t+25,\quad k_2=-\frac{35t^2+66t+27}{d},\quad
 k_0=-\frac{2t}{3}-\frac{k_2}{2}-\frac25,\qquad
 f_L(Y)=Y(k_0+tY+k_2Y^2+Y^3),\quad f_R(Y)=f_L(-Y).
\]
Both vanish at \(Y=0\). The choice of \(k_0\) makes the right-half integral of \(f_L\) and the left-half integral of \(f_R\) zero. Direct integration gives
\[
 \int_{-1}^1 f_L f_R
    =\frac{5(11025t^4+5100t^3-4490t^2-8628t-3711)}{9450d^2},
 \qquad
 \int_{-1}^1 f_L(Y)\int_{-1}^Y f_R(Z)\,dZ\,dY=0 .
\]
The second identity uses the stated \(k_2\). The product \(f_L f_R\) is even, so the pairing with \(x=(1+Y)/2\) vanishes as well. Thus these are exactly the profile equations of the half-clock result. For the four retained Gauss nodes the monic orthogonal cubic \(\rho\) in \(Y\) is odd. The link multiplier \(H\) cannot vanish by that result's Gauss partition test, and symmetry forces \(H(Y)=\lambda Y\), \(\lambda\ne0\). In particular the common extra clock will be the **clean clock**.

## 2. Give the intersection equations

Set \(z_1=\gamma^2/2,\ \Gamma=2\gamma-1,\ r(Y)=Y^4-(10/9)Y^2+5/21\). The four roots of \(r\) are the retained Gauss nodes in \(Y\). Define
\[
 \begin{gathered}
 q=\frac{r(0)}{z_1^2},\quad k=\frac{r(\Gamma)-r(0)}{\Gamma z_1},
 \quad P=r-kYz-qz^2,\qquad
 \varepsilon=2^{-30},\quad \beta=-\frac{f_R(\Gamma)}{\Gamma z_1},\\
 Q_L=z(z-z_1)+\varepsilon(f_R+\beta Yz),\qquad
 Q_R(Y,z)=Q_L(-Y,-z).
 \end{gathered}
\]
Here \(Q_L\) vanishes on the early half, so its trace is the supported late profile, and conversely for \(Q_R\). The early relation contains both \((\Gamma,z_1)\) and \((0,z_1)\); the latter is a virtual point, not a stage. The reflected late relation contains their reflections \((-\Gamma,-z_1)\), \((0,-z_1)\).

Reduce \(Q_L Q_R\) modulo the quadratic \(P\) in \(z\), obtaining a polynomial linear in \(z\) of weight at most eight. Its coefficients vanish at \(Y=0\) because \(P(0,z)=q(z_1^2-z^2)\) and \(Q_L(0,z)Q_R(0,z)=z^2(z^2-z_1^2)\). Define \(T\) by dividing the reduction by \(\varepsilon^2\lambda Y\). It is linear in \(z\), has weighted degree at most seven, and its trace agrees with \(\rho\) modulo \(r\): this is \(f_L f_R\equiv\lambda Y\rho\bmod r\). In the original clock coordinate, \(P/16,T/8\) have the monic Gauss trace normalizations of the [singleton reduction](../sdirk-ten-fifteen-singleton-feasibility/README.md).

## 3. Eight exact real points per half, including the two virtual points

Modulo \(P\), write \(Q_L=F+zD\). Its clock norm is \(F^2-(kY/q)FD-(r/q)D^2\), a polynomial of degree at most eight. The rational interval check brackets \(t\) and proves opposite norm signs at the ends of **eight disjoint rational windows**. Thus the norm has degree eight and eight simple real roots. At each such root \(D\ne0\); otherwise both coefficients would vanish and the norm would have a multiple root. The intersections are therefore eight distinct real pairs, one per window. The late count is the reflection.

The two lists cannot share a point on \(P\). In fact simultaneous zeroes of \(Q_L,Q_R\) satisfy
\[
             (z+\varepsilon\beta Y/2)^2+
             \varepsilon Y^2(t+Y^2-\varepsilon\beta^2/4)=0 ,
\]
which forces \(Y=z=0\) by the tested strict sign, and that is not on \(P\). At a retained Gauss clock \(f_L f_R=\lambda Y\rho\ne0\), so neither list uses a zero defect. On deleting the two virtual points at \(Y=0\), all fourteen nonzero-defect real pairs satisfy \(P=T=0\). The coprime traces \(r,\rho\) give the same weighted Bézout argument as in the singleton reduction: after \(z=s^2\) these are already all 28 distinct intersections, so the two equations have full degrees, are simple there, and have no intersections at infinity.

Use the singleton reduction's Jacobian weights at these fourteen dirty points and append the Gauss pair \((a,0)\) with its Gauss mass. All the weights are nonzero and satisfy \(\sum_i b_i U(x_i,z_i)=\int_0^1 U(x,0)\,dx\) for every polynomial \(U(x,z)\) of weighted degree at most nine. These are weighted **pair** moments, not an assertion about actual Runge–Kutta weight vectors for a matrix. The two supported quartics give the chosen profiles up to the common factor \(\varepsilon\), and the three cross-cut tests then follow from §1.

Each half has seven distinct clocks. Its grade-three evaluation space has rank six: a kernel polynomial would have form \(F_3(Y)+zD_1(Y)\), with degrees at most three and one. Its norm, of degree at most six, would vanish at seven distinct clocks and hence identically. But \(P\) is irreducible over \(\mathbb R(Y)\): its discriminant, up to a positive constant, is the monic even quartic \(Y^4+(k^2/(4q)-10/9)Y^2+5/21\), and the square of its quadratic coefficient is not \(4(5/21)\). Thus the kernel polynomial must be zero. If grade four did not increase the rank, multiplication by \(Y\) would preserve the grade-three evaluation space containing \(1\), contrary to having seven distinct clocks. So the grade-four rank is seven.

## 4. The actual second row cannot be fitted

In a lower triangular tableau with common diagonal \(\gamma\), the first two clocks fix the actual second-row quadratic defect, independently of later rows:
\[
 z_2=z_1(1+2X-X^2),\qquad X=x_2/\gamma-1=(Y_2-\Gamma)/(2\gamma).
\]
In the early list the first point is the sole root in its window and the virtual point is deleted. For **each** of the other six windows the exact interval computation gives
\[
       Q_L\bigl(Y,z_1(1+2X-X^2)\bigr)>0
\]
throughout the window. The mandatory first clock \(\Gamma\)
is outside all reflected windows, so the first pair is fixed even
if the displayed partition is dropped. For each of the seven
nonvirtual reflected windows, the same interval computation shows
\(Q_R(Y,z_1(1+2X-X^2))\ne0\). The clean pair cannot be second either:
at \(x_2=1/2\) the prescribed defect is
\(\gamma-\gamma^2-1/8=-1217/405000\), not zero. Thus no reordering
can satisfy the necessary row-two relation. This isolates a small
actual triangular test that the global moments and all three
cross-center tests do not enforce.

**Replay.** Run `sha256sum -c SHA256SUMS`, `python3 ../../tools/verify-inputs-v1.py .` and `python3 -B check.py | diff - exact-replay.log`. The standard-library checker verifies the primitive identities by degree-bounded rational interpolation, the norm sign brackets, the discriminant and separation guards, and all thirteen dirty row-two signs by rational interval arithmetic. No numerical root finding is needed.
