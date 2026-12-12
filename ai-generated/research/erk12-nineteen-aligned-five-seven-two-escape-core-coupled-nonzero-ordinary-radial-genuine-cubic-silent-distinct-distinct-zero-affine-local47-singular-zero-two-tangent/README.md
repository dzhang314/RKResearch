# Necessary physical slopes in the singular affine \((0,2)\) disc

**Proposition.** In the [paid real regular nineteen-stage zero-affine \(F\) chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md), with the genuine whole-middle identity and original guards, suppose \(t,r\) are integral with \((\bar t,\bar r)=(0,2)\) at a place over 47. Then the true scale ratio \(z=t/(r-2)\) is a unit and its residue lies in the degree-nine polynomial below. In particular the true \(\kappa\) has no pole at this place. This is a necessary reduction, not an exclusion of the singular disc or any other chart. The unrestricted real ERK12 interval is still **19–20**. Written exact proof with arithmetic replay, not native Lean.

Use the primitive \(F\) and common primitive integral matrix \(M\) from the [finite-jet construction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-order-four-origin-disc/README.md). Their true exact conditions \(F=0,\ \operatorname{rank}M=2\) are inherited under the original guards; the common polynomial factor removed there is genuinely nonzero. Let \(s=r-2\), so \(t,s\ne0\) by the actual chart, and both have positive valuation.

## 1. The first Newton edge fixes the valuation ratio

Translate \(r=2+s\) over the integers. The lowest exact total degree of \(F(t,2+s)\) is thirteen, and the coefficients of \(s^{13}\) and \(t^{13}\) are units at 47. Hence if \(v(s)<v(t)\) the term \(s^{13}\) is the unique term of least valuation; if \(v(t)<v(s)\) it is \(t^{13}\). Neither can happen in a true zero. Thus \(v(t)=v(s)\), so \(z=t/s\) is a unit in the actual valued coefficient field. Every entry of the translated \(M\) has lowest exact total degree twelve. This permits the exact integral polynomials
\begin{equation}
   F^\natural(s,z)\coloneqq s^{-13}F(sz,2+s),\qquad
   M^\natural(s,z)\coloneqq s^{-12}M(sz,2+s).
\end{equation}
These divisions do not remove any root under consideration because \(s\ne0\); they are established at the level of the exact coefficient supports. At \(s=0\) in residue the leading degree-thirteen polynomial and all four leading maximal minors must vanish at \(\bar z\).

The modular gcd of those five polynomials is
\[
                   (z+24)^2(z+10)^3(z+26)(z+23)(z^2+36z+2).
\]
Thus the rational residue alternatives are \(21,23,24,37\). The last factor is irreducible over \(\mathbb F_{47}\) and gives two additional alternatives in a quadratic residue extension. Both \(t,r\) having rational residues does **not** impose a rational residue on their true unit ratio \(z\). The paid hypotheses impose no condition that the coefficient field's residue field be \(\mathbb F_{47}\); the quadratic alternatives remain possible in a residue extension, though they cannot arise when the field containing the true \(t,r\) has exactly \(\mathbb F_{47}\) as its residue field. In particular the distinct irreducible quartic factor of the reduced \(F^\natural(0,z)\) is excluded as a slope, not as a full tableau chart.

## 2. Record the exact tangents without inferring a lift

In characteristic zero \(F^\natural(0,z)\) factors, up to its nonzero constant multiplier, as
\[
       E_2(z)E_3(z)E_5(z)(80z+1)^3 ,
\]
where
\[
\begin{aligned}
 E_2(z)&=1920z^2-296z-3,\\
 E_3(z)&=2880000z^3+140800z^2+14190z-19,\\
 E_5(z)&=14336000000z^5+1963520000z^4+205024000z^3
                        +6043600z^2-126525z-1629 .
\end{aligned}
\]
The exact gcd with the four maximal minors of \(M^\natural(0,z)\) is \(E_2E_3(80z+1)^3\), up to a nonzero constant: its degree is eight, not nine. Reduction of the exact gcd has **one** factor \(z+24\); the modular gcd has two. The extra multiplicity comes from the quintic \(E_5\), whose reduction has a root at \(z=23\) despite the quintic not dividing the exact gcd. Thus the common mod-47 root at 23 does not permit discarding that quintic component in a higher-order argument. The roots at 21 and 24 come from \(E_2\) and are simple in the reduced \(F^\natural(0,z)\). The quadratic extension pair comes from \(E_3\) and also consists of simple reduced roots. The residue 37 belongs to the exact triple factor. The replay checks these factor statements but makes no lift or completeness claim beyond the displayed leading valuation.

## 3. Recover the true old physical guards at these slopes

The exact divided difference \(D_H=(H_0(r)-H_0(2))/(r-2)\) and \(H_0(2)=-80tQ_t\) give the original
\[
                  \kappa=\frac{80 Q_t z-D_H}{3A r^2}.
\]
This is also the formula in the [older necessary guard map](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-evaluated-leader-drop-old-clock-map/README.md). Here \(D_H\) reduces to \(-5\), \(Q_t\) to \(1\), and \(A=D_5(2t)\) to \(-1\). Thus \(\bar\kappa=-(80\bar z+5)/12\). It is nonzero at all the permitted slopes; at the four rational residues in order \(21,23,24,37\) it is \(28,46,8,31\). This excludes the true \(\kappa\)-pole alternative of the older map and pays the harmonic leader in residue.

To check the old ratios write \(k=\bar\kappa\) for this paragraph. Since the harmonic cubic at this level is \((2-X)(1+2X+3kX^2)\) and the old leftover root \(r\) reduces to 2, its normalized harmonic factor is \(\bar Q=X^2+(2X+1)/(3k)\). The residue secants have
\[
  \bar\xi=-2-6k,\qquad
  \bar\zeta=5/2+3/(4k),\qquad
  \overline{\gamma/4-2\zeta}=\frac1{12k},\qquad
  \bar\pi=-\frac1{3(3k+2)},\qquad \bar E=6+\frac2k .
\]
These follow by the original rational formulas: \(a\) reduces to \(12k\), \(D(2)\) to \(5+12k=1-2\bar\xi\), and the pre-division \(D_X/a-\zeta\) to \(-3/2-1/k\). The denominators \(k,\ 5+12k,\ 3k+2\) are units on the entire six-geometric-slope locus, as checked by the replay. So the old product is a unit, not just a choice of a formal finite ratio.

Both old quadratics in residue are squarefree and are disjoint, and they both avoid \(0,2\). The old late quadratic also avoids 1 and its safe \(Z_*\) denominator is a unit at both old roots. These assertions are verified as polynomial gcds with the entire degree-nine necessary slope polynomial, so they include either quadratic extension root. There are exactly two remaining old-label guard issues in this initial table: the harmonic factor has a root reducing to literal \(1\) at \(\bar z=23\) (not an assertion of true equality), and the true \(\ell_+=Q(2)/E\) has a pole at \(\bar z=37\) since its numerator is a unit and its actual guarded denominator reduces to zero. No further stage bound or complete singular-disc exclusion is obtained.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    timeout 145s python -B replay.py | diff -u replay.expected.txt -
