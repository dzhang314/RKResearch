# Zero-pool active pair: the eighth proper pole is analytically impossible

**Exact scope.** In the real DIRK14 width-twenty rank tuple \((12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), take the hidden cubic, zero-\(\xi\)-pool active double, two ordinary weighted exterior cleans, and literal exterior unweighted first row of the [strict-prefix straddle theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-strict-prefix-cap/README.md). In its principal scalar/head array, the first physical pole is no later than the seventh proper retained debut. This excludes the eighth only. Fifth, sixth, seventh and the other exterior allocations remain outside this conclusion. The local arithmetic below concerns only the four fixed complementary Gauss roots, not the actual predecessor clocks or tableau coefficients.

## 1. Two genuine supported prefixes

The straddle theorem puts the first physical pole before both exterior clean rows. Its scalar model is the monic \(P_4=L_7/(3432(x-\rho)(x-a)(x-b))\), where \(\rho,a,b\) are the distinct nominal Gauss pole and exterior clean clocks. We use the actual \(v=(C-\rho I)w\), with \(v|_R=P_4(c)\) off the pole, and true \(F_6=K_0+w\mathcal P_3,\ F_7=K_0+w\mathcal P_4\); the monic rescaling just scales \(v,w\) consistently. At an eighth proper debut there are seven distinct proper \(R\) predecessors. The literal exterior first row is not among them. An extra retained origin would give an eighth distinct off-pole \(R\) predecessor clock, already forbidden by the strict-prefix degree-seven cap; in particular we do not assume any zero of that degree-seven polynomial at the literal exterior ghost.

Use the two **actual** inputs
\[
         C(P_4(c)-v),\qquad C^2(P_4(c)-v)
\]
and clear their \(K_0\) coordinate with the real pure axis. They have grades five and six and are zero through every strict pre-pole raw: their off-pole \(R\) trace is zero, the literal exterior zero is killed by the power of \(C\), \(K_0\) was cleared, and both exterior cleans are later. Applying \(A\) gives exact pure errors of grades six and seven. Consequently, with \(Jq(x)=\int_0^xq\), there are actual polynomials \(R_3\in\mathcal P_3,\ R_4\in\mathcal P_4\) such that the same seven distinct proper predecessor labels are roots of
\[
 \Psi=(x-\rho)J[xP_4]+P_4 R_3,\qquad
 \Phi=(x-\rho)J[x^2P_4]+P_4 R_4.
\]
This uses multiplication by \(c-\rho\) of the real prefix equations, not division by a possibly dead head. The first polynomial has degree at most seven and is nonzero by the strict-prefix argument. The second has degree at most eight. Thus \(\Psi\) has exact degree seven, is proportional to the seven predecessor roots' hull, and divides \(\Phi\), including the case \(\Phi=0\). Write \(\Phi=(A+Bx)\Psi\). Evaluating at each of the four complementary Gauss roots, none equal to \(\rho\), shows the divisibility
\[
                    P_4\mid J[x^2P_4]-(A+Bx)J[xP_4] .
\tag{1}
\]
No primitive value at any of those roots is being divided by.

Write \(P_4(x)=\sum_{j=0}^4 p_j x^j=x^4-\sigma_1x^3+\sigma_2x^2-\sigma_3x+\sigma_4\), with positive elementary symmetric coefficients \(\sigma_i\) of four proper Gauss roots. The numerator of (1) is divisible by \(x^2\), which is coprime to \(P_4\). It therefore equals \(x^2P_4(\eta+\gamma x)\) by its degree bound. Comparing the constant and top coefficient after removing \(x^2\) gives \(\eta=-A/2\), \(\gamma=1/7-B/6\). The coefficients of \(x^j\) for \(1\le j\le4\) give
\[
 p_{j-1}\!\left(\frac17-\frac{(j+2)B}{6(j+1)}\right)
       +p_j A \frac{j}{2(5-j)}=0 .
\]
Here \(A\ne0\), since setting it zero at two indices would require distinct values of \(B\). All \(p_j\ne0\). Thus \(T_j=-p_jj/[p_{j-1}(5-j)]\) is affine as a function of \(1/(j+1)\). In particular \(3T_2-8T_3+5T_4=0\). In elementary symmetric coefficients this requires
\[
                  G=\sigma_1\sigma_2^2-6\sigma_1^2\sigma_3
                                                 +10\sigma_2\sigma_3=0 .
\tag{2}
\]

## 2. The Gauss quartet never obeys (2)

Use shifted coordinates \(y=2x-1\). By the exact shifted identity in the [fourth-complete proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-fourth-complete/README.md#1-no-origin-fourth-another-place-above-the-same-prime), the seven \(y\) labels are zero and the six roots of
\[
                   429 y^6-693 y^4+315y^2-35=0 .
\]
In the splitting field complete at any place over seven, these six nonzero roots all have \(7\)-adic order \(1/6\): the leader is a unit, the other displayed coefficients have order one, and the only possible tie for the lowest order in the equation is \(6v_7(y)=1\). Explicitly the normalized monic equation gives integrality, reduction gives positive order, and a value smaller or larger than \(1/6\) gives a unique lowest-order term.

Choose one of the six roots as a common element \(\pi\); normalize the valuation by \(v(\pi)=1,\ v(7)=6\). For each other nonzero root \(y=\pi u\), subtract the equation for \(\pi\) and divide by \(429\pi^6\). The resulting equation is
\[
 u^6-1-\frac{693}{429\pi^2}(u^4-1)
                          +\frac{315}{429\pi^4}(u^2-1)=0 .
\]
The last two coefficients have orders four and two. The polynomial is monic with simple split reduction \(u^6-1\) at seven. As the six integral unit ratios factor it completely, their reductions give the six distinct nonzero elements of \(\mathbb F_7\). By Hensel applied to \(X^6-1\) in \(\mathbb Q_7\), each residue has its sixth-root lift \(\zeta\) in \(\mathbb Z_7\). Moreover \(v(u^6-1)\ge2\), and \((u^6-1)/(u-\zeta)\) as a polynomial divided difference reduces to \(6\bar\zeta^5\ne0\). Hence \(v(u-\zeta)\ge2\). Simultaneously for all seven labels,
\[
                   y_i=\pi\zeta_i+O_v(3),
\]
where \(O_v(k)\) means valuation at least \(k\), and the central label uses \(\zeta=0\) exactly. Thus all seven residues run over \(\mathbb F_7\); the normalized leading parts belong to the **ground** \(7\)-adic ring, not just the splitting extension.

For a complementary quartet scale its actual roots by two, so the roots become \(1+y_i\). This scales the weighted-homogeneous expression \(G\) by \(2^5\). Let \(a,b,c\) denote the elementary sums of degrees one, two, three of the four corresponding \(\zeta_i\). For deviations \(y_i\), the elementary sums of the scaled roots are \(4+A,\ 6+3A+B,\ 4+3A+2B+C\), where \(A,B,C\) are the corresponding deviation sums. Expanding (2), the terms of weights two and three are \(-6A^2+16B\) and \(-9A^3+30AB-36C\); the weight-zero and weight-one terms vanish. It follows that
\[
 2^5 G
     =\pi^2(-6a^2+16b)+\pi^3(-9a^3+30ab-36c)+O_v(4).
\tag{3}
\]
In particular the leading coefficients in (3) are integral in \(\mathbb Q_7\). If a coefficient's residue vanishes, its order is at least **six** in this normalization, not an uncontrolled fractional order.

For a four-element residue subset \(Q\subset\mathbb F_7\), consider its complement, the three omitted residues. The quadratic coefficient is \(2(a^2-4\sum_{z\in Q}z^2)\) modulo seven, invariant under translations and scaled by the square of a nonzero dilation. The whole field has zero sum and zero sum of squares, so for omitted triple sum \(s\) and square sum \(q\) its zero condition is \(s^2+4q=0\). Normalize two distinct omitted residues to zero and one; the third is \(z\notin\{0,1\}\). The condition is \(5+2z+5z^2=0\) in \(\mathbb F_7\), with roots exactly \(3,5\). Those two triples are affinely equivalent by multiplication by five. This proves the small classification without numerical role scanning.

On that zero set \(b=3a^2\) modulo seven, and the cubic coefficient is \(4a^3-c\). It is translation-invariant there: on translating by \(\delta\), \(a\) becomes \(a+4\delta\) and \(c\) becomes \(c+2b\delta+3a\delta^2+4\delta^3\); the resulting difference has coefficients \(48a^2-2b,189a,252\), all zero in the field. It scales cubically under dilation. For the representative complementary quartet \(\{2,4,5,6\}\) (omitted \(\{0,1,3\}\)), \(a=3,\ c=2\), so \(4a^3-c=1\ne0\). Thus either the quadratic term in (3) has order two, or it has order at least eight and the cubic term has exact order three. In either case \(G\ne0\).

This contradicts (2), ruling out the eighth. The written argument adds no numerical selector or stage-bound claim beyond the named zero-pool two-clean/ghost chart.
