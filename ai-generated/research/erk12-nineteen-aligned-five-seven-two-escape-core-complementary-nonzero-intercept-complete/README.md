# The complementary ordinary-silent nonzero-intercept core is impossible

**Theorem.** In the real nineteen-stage aligned full-spread two-escape multiclock cubic core, the original chart \(Bv=\lambda=0,\ \mu\ne0,\ N_1(0)\ne0\) is impossible. This proof covers **both** statuses of the ninth stage in one argument. It uses the original six living anchors, the ratio of the original two quiet driver reads, and one necessary primitive at the first living stage outside those early anchors. It needs neither the prior clean-nine exclusions nor the raw-nine prefix projection. The zero-intercept case \(N_1(0)=0\), the case \(\lambda\ne0\), and other width-nineteen charts are not covered. Unrestricted real ERK12 remains **19–20**. Exact written proof and good-place replay, not native Lean.

## 1. Recover six living anchors; do not classify stage nine

Use the [complementary ordinary-silent census](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-ordinary-zero-marker-exit/README.md) and the [original literal two-pair chronology](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-marker-two-pairs/README.md). Literal2 has \(d=d_2e_2\) and zero weight, there are eight distinct raw nonzero-\(v\) labels with \(v^2=vR_3(c)\), and the other ten sites are living. The eight nonendpoint living sites are individually at distinct labels and each has nonzero \(Bw\). Literal origin is the only numerical origin and \(R_3(0)=0\). By the [uniform-origin echo](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-uniform-origin-echo/README.md), in units \(t=c_3\ne0,\ X=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\), physical5 and 7 are living at normalized labels \(2,S\), with
\[
 \mathcal R(X)=\frac{X[(S-4)X^2+6X-2S]}{2-S},\qquad
 W_5=-4/3,\qquad W_7=-S^3(3S^2-15S+20)/12 .
\]
Here \(S\notin\{0,1,2,4\}\), and the two additional roots of \(\mathcal R\), times \(t\), are the forward coordinates of the actual living active stages 18 and 17.

In reflected units let \(\tau,u\) be the clocks of literal18,17 and let \(p,a\) be the clocks of the original pairs 16/15 and 14/13, respectively. The true matched equations are
\[
 3p^2-4(\tau+u)p+6\tau u=0,\qquad
 a=-\frac{p\tau u}{p(\tau+u)-2\tau u-p^2}.
\]
The denominator is the actual nonzero affine-primitive coefficient. Its reduction using the first equation is \(-p(\tau+u)/3\), so \(\tau+u\ne0\) and \(a=3\tau u/(\tau+u)\). Write
\[
 d_0=S-4,\qquad s_0=2d_0+6t,\qquad v_0=d_0+6t-2St^2 .
\]
The original forward roots give \(s_0=d_0(\tau+u)\) and \(v_0=d_0\tau u\), so \(s_0v_0\ne0\). The genuine \(p\) thus satisfies \(Q=3d_0p^2-4s_0p+6v_0=0\), and \(a=3v_0/s_0\). The roots 18/17 need not be ordered. In physical clock units \(x\) the six known living anchors 5,7,18,17,13,15 have the scaled hull
\[
 G(x)=(x-2t)(x-St)(d_0x^2+6tx-2St^2)\,[s_0(x-1)+3v_0]\,(x+p-1).
\]
Its leading factor \(d_0s_0\) is nonzero. Their two other nonendpoint living labels both lie strictly between 7 and 13 because all literal13–19 statuses are fixed by the two pairs, terminal and two living actives. They are the roots of the actual monic quadratic \(K_2\) completing the living hull. In particular, for their first physical occurrence, every predecessor is either literal1, literal2, an early living anchor 5 or 7, or one of the genuine nonzero-\(v\) raw sites.

## 2. Two original equations for the same reverse clock

For \(j=1,2,3\) let \(\ell_j(f)=42\int_0^1 x^j f(x)\,dx-f(1)\). Then \(\ell_j(GK_2)=0\): the degree is at most eleven, so the original ordinary moment equals the integral. Literal1 is killed by \(x^j\), the eight nonendpoint living terms by the hull, and \(c_{19}=1,\ b_{19}=1/42\). This works also when a nonterminal living label is the numerical unit, because it is included in the hull. Thus the determinant \(E\) of the matrix
\[
 M_{jk}=\ell_j(x^kG)\qquad(1\le j\le3,\ 0\le k\le2)
\]
vanishes on the actual \(S,t,p\); the coefficient vector of \(K_2\) is a nonzero kernel vector.

The [quiet-pair driver identity](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-living-hull-recovery/README.md#2-match-the-six-original-living-anchors) is
\[
             p^5W_{13}=a^3(6a^2-15pa+10p^2)W_{15}.
\]
Let \(T=3S^2-15S+20>0\), \(F(x)=xD_5(x)\), and \(n(x)=t^2v_3N_1(x)\), so that \(F(c_i)=W_in(c_i)\) at each nonterminal living site. Define
\[
 \mathcal N(x)=S^2T(St-x)D_5(2t)+8(x-2t)D_5(St).
\]
Interpolating the true affine \(n\) at living 5 and 7 gives \(n=-3\mathcal N/[2(S-2)S^2T]\). No value of \(n\) itself is divided by. Multiply the quiet-pair driver identity by the two marker values to get the necessary polynomial equation obtained from
\[
 p^5 F(1-a)\mathcal N(1-p)
 -a^3(6a^2-15pa+10p^2)F(1-p)\mathcal N(1-a)=0.
\]
This implication remains valid if either site is a shared fixed root. With \(\alpha=s_0-3v_0\), substitute \(1-a=\alpha/s_0\) and multiply by \(s_0^6\); call the resulting polynomial \(U\). The replay constructs \(U\) by homogeneous evaluation of \(D_5\) and \(\mathcal N\), without dividing by a residue value.

Let \(E_1,U_1\) be the pseudo-remainders in \(p\) modulo \(Q\). Both are necessary on the **same physical** \(p\). The raw norms \(\operatorname{Res}_p(E_1,Q),\operatorname{Res}_p(U_1,Q)\) divide exactly, respectively, by
\[
 d_0^2,\qquad d_0^7(S-2)^2v_0^5\,\Delta,\qquad
 \Delta=(16s_0^2-72d_0v_0)/8 .
\]
Every divisor is nonzero on the actual chart: if \(\Delta=0\), the actual double root is \(p=2s_0/(3d_0)\) and \(v_0=2s_0^2/(9d_0)\), giving \(a=p\), contrary to distinct living labels. Let \(E_*,U_*\) be the quotients. Their bidegrees in \(S,t\) are \((21,42),(21,33)\); both vanish at the actual \(S,t\). No inverse is used to reduce by \(Q\).

## 3. An actual grade-six primitive at the first additional living site

This gate uses only the early raw/living inventory, not the unknown raw eighth or ninth clock. Extend the scalar polynomial \(\mathcal R\) to an actual numerical column \(\mathcal R(X)\) and compensate literal2:
\[
 {\bf f}\coloneqq (2-S)
 \left(\mathcal R(X)-V-\mathcal R(X_2)d/d_2\right)(X-2)(X-S),
\]
with coordinatewise polynomial multiplication. It is genuinely of grade five. It vanishes on literal1 (since \(\mathcal R(0)=0\)), literal2 by the compensation, every nonzero-\(v\) raw row by the uniform fit, and living5 and7 by the factors. Therefore \(A{\bf f}/t\) is exactly zero at living5, living7 and the first additional living site \(c_i=t z\), by strict lower triangularity and the physical predecessor count of §1.

The scalar part of \(A{\bf f}/t\) in normalized units is
\[
 J(z)=\int_0^z X[(S-4)X^2+6X-2S](X-2)(X-S)\,dX.
\]
On any living site its genuine grade-six pure part reduces to \(W\) times an affine function, since \(d=V=0\) there. This function is fixed by the two actual zero reads at 5,7. Clearing the affine interpolation denominator, its numerator is
\[
 L(z)=3S^3T(S-z)J(2)+48(z-2)J(S)
\]
over \(4(S-2)S^3T\). At the first extra living site, multiply the zero read by \(n(tz)\), use \(W_in(tz)=F(tz)\), and clear the already nonzero constants, including \(t\). The necessary equation is
\[
 zD_5(tz)L(z)
 -6S J(z)[S^2T(S-z)D_5(2t)+8(z-2)D_5(St)]=0 .
\]
Its numerator has the exact factors \(z(z-2)(z-S)\) in the polynomial ring, checked independently by replay; none can vanish at that actual living site. The remaining polynomial \(H\) has degree at most four in \(z\), and \(H(z)=K_2(tz)=0\). This also holds at a shared marker root: the implication was multiplication, not division by the marker.

## 4. Fully guarded good-place exclusion

The following exact polynomial facts are checked by the replay; the very large integer resultant need not be materialized. Formally put \(J_0(S)=\operatorname{Res}_t(E_*,U_*)\). Its \(75\)-by-\(75\) Sylvester matrix yields a characteristic-zero degree cap **1563** and the following exact divisibility:
\[
                 S^{294}(S-4)^{195}(2S^2-8S+9)^{36}\mid J_0 .
\]
For clarity, for each matrix coefficient the program calculates its degree in \(S\), or the negative of its exact factor valuation. For every bound it supplies row and column weights whose sum bounds the weight of each entry, checking each individual inequality. Summing along any determinant term yields the asserted total cap or lower valuation, even if cancellation occurs. For the quadratic valuation, first make the rational affine substitution \(t=(z-S+4)/3\); this changes the resultant only by a nonzero rational constant (a 1697-unit), and permits the valuation-36 certificate. The quadratic has negative discriminant, and the other two factors have forbidden real roots. The deflated \(J_*\) is therefore zero at the actual \(S\).

All rational coefficients used in the norm inputs and subsequent exact residual polynomials have denominators prime to **1697**, checked by modular conversion. The 1697 reduction of the formal resultant has full degree 1563. The divisors just given have 1697-unit leaders, so the characteristic-zero quotient has 1697-integral coefficients by exact polynomial division; its reduction has full degree **1002**. This proves that \(J_*\ne0\) and its leading coefficient is a unit. Consequently actual \(S\) is algebraic and integral at a place over 1697. Its residue lies in one of the 16 squarefree factor fields; calculations for one generator cover every Frobenius conjugate. The reduction avoids \(0,1,2,4\) and both roots of the stripped quadratic.

For each residue \(S\) at least one of the genuine norm polynomials has a surviving unit leading coefficient in \(t\), so actual \(t\) is algebraic and integral at an extension of the place. Their residue gcd is linear, determines \(t\), and gives \(t\ne0\) in the residue. The actual \(p\) is integral at a further common extension from the unit leader \(3(S-4)\) in \(Q\). Taking the gcd of \(Q,E_1,U_1\) in the very same residue field rules out **510** scale residues outright. At every other one, this gcd is linear and recovers the only \(p\) residue. For each of these **492** residues the replay finds a pair of rows of \(M\) whose cross product has nonzero last component. This is a unit leading coefficient in characteristic zero, so the actual monic \(K_2\) is obtained by normalizing that cross product; the roots of \(K_2(tz)\) are integral at a further common extension because \(t\) is a unit. Its residue gcd with the actual deflated primitive \(H\) is constant in every case. This contradicts the physical living root from §3, even in the algebraic closure of the residue field. No possible residue collision is promoted to a characteristic-zero equality, and no originally arbitrary tableau tap is reduced.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -

The replay uses python-flint. The standalone cold run took approximately 1.3 seconds.
