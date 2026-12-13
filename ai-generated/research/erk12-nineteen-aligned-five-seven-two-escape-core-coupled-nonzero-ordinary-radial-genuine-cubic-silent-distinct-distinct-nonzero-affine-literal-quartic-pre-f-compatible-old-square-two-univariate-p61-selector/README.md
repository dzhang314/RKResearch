# A fixed degree-five/degree-seven obstruction for the compatible old-square rank drop

Keep the **actual** separated old late clocks and the pre-\(F\) harmonic-cubic secants on the nonmidpoint literal quartic. Assume the true old square rank drops compatibly, \(d\ne0\), and **actual \(\Phi\ne0\)** as in the [rank-one reduction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-pre-f-compatible-old-square-rank-one/README.md). No regular old determinant, genuine tenth quadratic or canonical \(F\) is taken as ingress. If the earlier old plus calibration has not been paid, the actual \(\Phi=0\) branch is separate; the formulas below do not discard a \(\Phi\ne0\) point just because \(\bar\Phi=0\).

## Clear the original \(\zeta\) coefficient without a projection

Use \(H_0=2+b_1X+b_2X^2+b_3X^3\) from the [literal formulas](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/replay.py#L109-L129), \(w=H_0(2),\ A=D_5(2t)\), and set
\[
\begin{split}
 z&=2-r,\qquad f_r=r^2z,\qquad
 h=2+b_1r+(b_2+2b_3)r^2=f_rh_2,\\
 j_h&=-2rz=h j,\qquad q_h=w r^2=h q,\qquad
 g_h=h+q_h-j_h/4=h g,\\
 M_h&=q_h+2g_h,\qquad Z_{0h}=\tfrac52h+2q_h-j_h/2 .
\end{split}
\]
The \(j_h,q_h\) equalities are the original cubic evaluated at 0 and 2. Since \(q=4-2e+j\), the old \(\xi,n\) become \(\xi=(2z+wr)/(4z)\), \(n=-wr/(2z)\), and \(g=1+q-j/4\). The last two displayed expressions are precisely \(hM,hZ_0\) of the rank-one reduction.

Write \(\mu=3+4b_3/A,\ K_t=A(8+\mu)/4\). The true \(D_1=a-\mu\), \(a=4h/(Af_r)\), follow from \(3A\kappa f_r=H_0(r)\); the literal marker gives \(D(1)=-8\). Therefore the original coefficient equation \(D(2)+ag(\xi r-1)+ar n\zeta=0\) gives
\[
 r n\zeta=K_t f_r/h-1-g(\xi r-1).
\]
Insert \(rn=-wr^2/(2z)\), \(\xi r-1=(wr^2-2z^2)/(4z)\). The exact polynomial identity
\[
 2h z-g_h z^2=r^2z\{b_1+2+(b_2+2b_3-\tfrac12)r-wz\}
\]
removes the apparent \(r^2\) divisor. With
\[
 N=-\tfrac2w\{b_1+2+(b_2+2b_3-\tfrac12)r-(w+2K_t)z\},
 \qquad Z=(g_h-zN)/2 ,
\]
we have \(Z=h\zeta\) and \(zN=h(g-2\zeta)\) before reducing anything. This uses only true \(r,z,h,A,w\ne0\), from the harmonic ingress and literal-place guard, not their residues. In particular \(w=H(2)\ne0\) and \(A\ne0\) are already established by the [pre-\(F\) place check](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-pre-f-true-secant-leader/README.md).

For the actual product relation \(d=cs\) with \(s=1/\pi\), use the literal polynomials
\[
 C=4N/A=rc,\qquad D=4(h-Z)/A-\mu f_r=f_r d .
\]
Indeed \(c=ar(g-2\zeta)=4N/(A r)\). Since the actual late product \(\pi\) and \(d\) are nonzero, \(c\ne0\), so \(C,r,z\) are all **actually nonzero**. Thus \(D=rzCs\) is valid independently of any residue division.

## Two exact low-degree eliminants, including the projective ingress

Multiply the exact affine rank law \(2n(\zeta-Z_0)+M(\xi-2s)=0\) by \(4zh\). This gives
\[
 A_0-8z M_hs=0,\qquad A_0=M_h(2z+wr)-4wr(Z-Z_{0h}).
\]
This and \(D=rzCs\) are both polynomial rows of bidegree at most \((3,1)\) in \((r,s)\). Their joint elimination has a factor \(z\); it cancels at the actual \(z\ne0\), giving
\[
                          F_5(r)=rC A_0-8M_hD=0 .                            \tag{4}
\]
The caps \(\deg C\le1,\ \deg A_0,\deg D\le3,\ \deg M_h\le2\) give a true degree cap of five. The elimination precedes reduction, so a pole of \(r\) or \(s\) has not been discarded.

For the other compatibility condition of the rank-one proof, put \(\beta_h=h-j_h s=h+2rzs\). Multiply (2) there by \(4h^3\), use \(g_h-2Z=zN\), \(\xi z=(2z+wr)/4\), \(nz=-wr/2\), and cancel the actual nonzero \(r\). The result is
\[
 (2zs-wr-z/2)\mathcal K+2w^2r^2N(h-Z+2rzs)=0,\qquad
 \mathcal K=2M_hg_h+wr(M_h+4Z_{0h})N .
\]
For the first term, the bracket before simplification is \(4M_hZ+[(2z+wr)M_h+4wrZ_{0h}]N\); it becomes \(\mathcal K\) by \(2Z=g_h-zN\). Its prefactor is from \(\beta_h-g_h=r(2zs-wr-z/2)\). The second term comes from the minus sign in \(-(\beta-\zeta)n q z_0\) and \(q_h=w r^2\). This is another actual linear-in-\(s\) row, because the exact old \(\zeta\) has already been fixed as \(Z/h\). Multiply it by the actual \(rC\), use \(rzCs=D\), and obtain
\[
  G_7(r)=\{2D-rC(wr+z/2)\}\mathcal K+
          2w^2r^2N\{rC(h-Z)+2rD\}=0 .                                      \tag{5}
\]
Here \(\deg \mathcal K\le4\), the first brace has cap three, and the second brace cap four; thus the true degree is at most seven. Equivalently, if \(L_0+L_1s\) is the displayed compatibility row, \(rzC L_0+D L_1=zG_7\) as polynomials. The two cleared equations (4) and (5) are necessary even when a residue denominator disappears. Neither uses a \(\Phi\)-inverse. Common support alone is not a lift, an exact determinant, or a physical coexistence result.

## One fixed-place exact check, held

Use the simple place \(\bar t=7\) on each exact quartic conjugate, extended to the actual data as in the pre-\(F\) place argument. Its unit \(\bar A=42,\ \bar w=2\) makes every displayed polynomial coefficient integral. No premise about integral \(r,s\) is used in making these polynomials. At this place the exact coefficient reads give
\[
 \bar C=39+40R,\quad \bar D=42+21R^2+6R^3,\quad
 \overline{M_h}=4+58R+38R^2,\quad \bar A_0=16+2R+16R^2+5R^3 .
\]
The degree-five leader of \(\bar F_5\) is \(40\cdot5-8\cdot38\cdot6=23\) modulo 61. This **earns** actual \(r\)-integrality: infinity is not a root of the true fixed-degree homogenization, or equivalently the highest term would be the unique lowest-valuation term at a pole. At \(R=0,2,28\) the values of \(\bar F_5\) are \(59,52,53\), respectively. These are exactly the three zeros of \(R(2-R)\bar C\), so \(rzC\) is a unit at any actual solution. Consequently \(s=D/(rzC)\) is integral, even if \(s\) reduces to zero. The old \(h\)-nonunit residues, \(\bar d=0\), and \(\bar\Phi=0\) are not saturated away; no residue inverse of any of them was used. These checks cover both projective boundaries before the affine gcd is interpreted.

The held stdlib program reads only a hash-pinned polynomial helper slice. It verifies the literal harmonic and old guards and both elimination multiply-backs, then a single Euclidean gcd of \(\bar F_5,\bar G_7\) with exact quotient checks. A constant gcd would exclude the **entire** stated actual \(\Phi\ne0\) compatibility branch, not just a generic component. Any positive support, even an identically zero \(\bar G_7\), or any failed guard remains **OPEN**. No scan, factorization, canonical \(F\), earlier residue replay, or assertion about actual \(\Phi=0\) without its older moment. CPU two seconds soft/three hard, 128 MiB, wall five seconds. No worker execution.

    sha256sum --strict -c SHA256SUMS
    sha256sum --strict -c JOIN_INPUTS.sha256
    timeout -k 2s 5s python -B replay.py
