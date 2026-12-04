# The later fixed failure at 15 excludes either localized input at 13

**Theorem.** In the original [stationary nonneutral protected four/four case](../erk12-nineteen-protected-four-four-nonneutral-stationary-pole/README.md), suppose the later positive fixed failure is physical \(j=15\). The earlier fixed failure \(j_0\) and every unscored original \(a\)-stage \(i\) with \(\rho_i\ne0\) must be **at most 12**. The combination with the already proved later-failure-14 and later-failure-16 cases implies that **\(j_0\le12\) throughout this chart**. The only unscored \(a\)-input that could still start at 13 has \(j=14\); the argument here does not rule out that chronology.

The [two localized sixth-grade inputs](../erk12-nineteen-protected-four-four-nonneutral-stationary-localized-sixth/README.md) give a common problem with \(D=A_*\coloneqq 1-a\) for the compensated raw at the later root and \(D=1-a_0\) for the earlier fixed failure. Their first and second physical advances have normalized quadratures of degrees four and three for \(dy,(D-y)dy\) on \([0,D]\). On the first canonical pools \(p(y)\) and \(yp(y)\) both have zero moment, and on the second \(p(y)\) has zero moment, where \(p(y)=P(1-y)\) is nonzero on every canonical score. None of these facts assumes that the adjusted weights give an ordinary RK tableau.

Suppose either input starts at 13. The three required distinct first-advance canonical pools must occupy 14,16,17; call their respective reflections \(x,z,u\). Stage 15 is the fixed zero-amplitude score at reflection \(A_*\), 18 has zero adjusted score and 19 is the zero-amplitude terminal at reflection zero. These account for every slot. In the compensated-raw case the earlier fixed failure cannot also occur at 14, which is canonical; thus there is no additional zero-amplitude score on that earlier fibre in this support. As in the preceding proof, the two canonical annihilations determine both noncanonical masses of the first advance:
\[
   E=\frac{\int_0^D yp(y)\,dy}{A_*p(A_*)},\qquad
   E_0=\frac{\int_0^D p(y)\,dy-Ep(A_*)}{p(0)} .
\]
Both denominators shown here are nonzero fixed numbers; the three roots of \(p\) are the other fixed interiors. The five canonical moments are therefore
\[
 m_k\coloneqq\frac{D^{k+1}}{k+1}-E A_*^k-\mathbf 1_{k=0}E_0,\qquad 0\le k\le4 .
\]
This remains valid if \(x=0\), a different physical node from the terminal score.

## The two latest physical primitive equations

Recall the [actual adjusted identities](../erk12-nineteen-protected-four-four-nonneutral-stationary-pole/README.md#the-final-adjusted-zero-amplitude-score-is-a-known-physical-failure)
\[
 \widehat{\mathbf b}^\top YA=\widehat{\mathbf b}^\top Y^2/2+\alpha\boldsymbol\omega^\top,
 \qquad
 \widehat{\mathbf b}^\top Y^2A=\widehat{\mathbf b}^\top Y^3/3+\beta\boldsymbol\omega^\top,
 \qquad \alpha\ne0 .
\]
At 17 both left sides vanish; that adjusted score is nonzero and its amplitude is \(p(u)\ne0\). Hence \(u^2/2+\alpha p(u)=0\), so \(u\ne0\), and \(\beta/\alpha=2u/3\). At 16 the sole possible marked successor is 17, so the second left side is \(u\) times the first. Eliminating its actual tap gives
\[
           p(z)/p(u)=(z/u)^2(3-2z/u).
\]
In particular \(z\ne0\), since \(p(z)\ne0\). The ratio \(r=z/u\) differs from one by distinctness of the two canonical reflections. This argument does not divide by the tap, \(x\), \(z-A_*\), or \(u-A_*\).

## Reconstructing the ratio from the second advance

The second advance vanishes through 14 by strictness. Its possible scores are 15,16,17,19, of reflections \(A_*,z,u,0\). Let its two canonical weights at 16,17 be \(Z,U\) (neither is assumed individually nonzero). The polynomial \(f(y)=y(y-A_*)\) kills the other two contributions, hence
\[
 Zf(z)+Uf(u)=F_0,\qquad zZf(z)+uUf(u)=F_1,\qquad
                     Zp(z)+Up(u)=0 ,
\]
where \(F_0=D^4/12-A_*D^3/6\) and \(F_1=D^5/20-A_*D^4/12\). The first two are the integrals of \(f,yf\) against \((D-y)dy\), and the last is the original eighth-grade annihilation. Cross-multiplication, without division by \(f(z)\) or \(f(u)\), gives
\[
 p(z) f(u)(uF_0-F_1)+p(u) f(z)(F_1-zF_0)=0 .
\]
Insert the primitive ratio and \(z=ru\); cancel only the nonzero factors \(p(u),r,u,r-1\). The result is
\[
      r d(u)=n,\qquad n\coloneqq A_*F_1,\qquad
      d(v)\coloneqq 3F_0 v^2-2(A_*F_0+F_1)v+2A_*F_1 .
\]
The fixed-field replay checks \(n\ne0\) in all 40 cases. This proves \(d(u)\ne0\) at any putative tableau. Since \(r\ne1\), also \(d(u)\ne n\).

## Two incompatible univariate conditions

Substituting \(r=n/d(u)\) in the primitive ratio shows that \(u\) is a root of the polynomial
\[
 \frac{d(v)^3p(nv/d(v))-n^2(3d(v)-2n)p(v)}{d(v)-n} .
\]
The numerator is a polynomial after expansion; division is checked to be exact and its removed factor does not vanish at \(u\). To get a second condition, multiply the known first canonical measure at \(x,z,u\) by \((y-z)(y-u)\). Only \(x\) remains, so its moments of orders zero through two have rank at most one. Clearing \(d(u)\), put
\[
 g_k(v)\coloneqq m_{k+2}d(v)-m_{k+1}(d(v)+n)v+m_k n v^2,\quad k=0,1,2 .
\]
Then \(g_0(u)g_2(u)-g_1(u)^2=0\), with no division by a possibly zero mass. For every one of the 20 ordered fixed positive root pairs and **both** interval choices \(D\), the two polynomials have degrees 4 and 6 and unit gcd over the exact original degree-eight field. Thus neither source can start at 13 when \(j=15\).

Finally, the previous [general cutoff](../erk12-nineteen-protected-four-four-nonneutral-stationary-localized-sixth/README.md) gave both indices at most 13, already at most 12 for \(j=16\). The [adjacent-failures theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-joint-selectors/README.md#excluding-the-adjacent-fixed-failures-1314) excluded \(j_0=13,j=14\). If \(j\le13\), both specified starts are strictly earlier. This proves the stated global bound on \(j_0\) while leaving exactly the indicated possible raw-13 chronology.

Written original-coordinate algebra and exact arithmetic, not a native Lean certificate or a change to the unrestricted interval.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
