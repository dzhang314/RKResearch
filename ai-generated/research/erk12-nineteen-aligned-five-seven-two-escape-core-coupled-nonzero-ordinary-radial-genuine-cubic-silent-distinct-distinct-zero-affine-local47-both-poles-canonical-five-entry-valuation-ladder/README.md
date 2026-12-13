# Both true double poles give a strict valuation ladder for the five canonical entries

**Proposition.** Work in the shared [paid real nineteen-stage zero-affine \(F\) chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-common-affine-scope-and-quadratic-target/README.md) at a place over \(47\). Suppose both true new reflected doubles are poles. In the **original common** integer polynomial matrix, put \(a=M_{1,1}\) and \(b_j=M_{j,0}\), with the coefficient indices below. Then \(a,b_1,\ldots,b_4\) are all nonzero in characteristic zero. For some \(e>0\),
\[
                   v(b_j)=v(a)+j e\quad(1\le j\le4).
\]
There are also the prescribed unit ratios and genuine third through fifth order conditions below. They hold even when \(\bar M=0\). No \(\bar M\)-based recovery of an unknown common scale, no old-square integrality, no new calculation, no chart exclusion, and no unrestricted stage improvement are asserted.

## 1. Exact pole normalization and forward reciprocals

All statements take place in a common valued extension containing the actual double clocks, with \(v(47)=1\), even when ramified. Here \(O(u^k)\) denotes the ideal \(u^k\mathcal O\) (coefficientwise for polynomials), not a statement about integer digits. Write the two reflected doubles as \(\rho,y\), oriented by the true matched \(\rho\), and put \(u=1/\rho,\ w=1/y\). The [original pole boundary identity](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-zero-and-pole-double-boundaries/README.md) gives \(e=v(u)=v(w)>0\) and
\[
                         w=u/2-u^2/4+O(u^3).
\]
The forward clocks are \(z_\rho=1-\rho,\ z_y=1-y\), and their actual reciprocals are
\[
      x=-u/(1-u)=-u-u^2+O(u^3),\qquad
      x'=-w/(1-w)=-u/2+O(u^3).
\]
Both denominators are units. With \(\sigma=x+x'\) and \(\pi=xx'\), these identities give, including the cubic term of the product,
\[
\begin{split}
 \sigma&=-3u/2-u^2+O(u^3),&
 \pi&=u^2/2+u^3/2+O(u^4),\\
 v(\sigma)&=e,&
 \pi&=(2/9)\sigma^2+(4/81)\sigma^3+O(u^4).
\end{split}
\]
For the last equality subtract \(2\sigma^2/9\); its \(u^3\)-coefficient is \(-1/6\), against \(-27/8\) for \(\sigma^3\).

The true characteristic-zero common kernel is the coefficient line of the genuine cubic divided by its **actual** filled monic factor \(Z-2t\). After changing its scalar choose
\[
                    Q_p=(1-xZ)(1-x'Z)=1-\sigma Z+\pi Z^2.
\]
It has integral coefficients and reduces to 1. This does not recover a scalar from the reduced matrix. The [actual common multiplication/projection identity](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md) and [fixed five-entry reconstruction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-capsule-adjugate-support/README.md) use \(D=D_5/132=Z^5+\sum_{j=0}^4 d_j Z^j\). In the integral algebra \(\mathcal A=\mathcal O[Z]/D\) the matrix \(M\) is multiplication by a single polynomial \(L\), followed by dropping the constant coefficient, on the three inputs \(1,Z,Z^2\). In these bases \(b_j=[Z^j]L\) for \(1\le j\le4\) and \(a=[Z]ZL=[1]L-d_1 b_4\). Thus the exact kernel identity says \(LQ_p=\gamma\) for a scalar \(\gamma\). This scalar is nonzero: \(Q_p\) is invertible in the integral quotient and the true matrix has rank two before reduction. Invertibility follows from reduction, or the unit determinant of the multiplication operator. Therefore \(L=\gamma Q_p^{-1}\). The first common scale lemma may give \(\bar M=0\); its vanishing supplies no value for \(v(\gamma)\). The [filled unit](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-all-place-filled-unit/README.md) is retained as part of the shared place; no independent integral old Cramer coefficients are used.

## 2. First correction from the fixed quotient

Define \(c_0=1,\ c_1=\sigma,\ c_j=\sigma c_{j-1}-\pi c_{j-2}\) for \(2\le j\le5\). Then \(c_j\in u^j\mathcal O\) and the polynomial product with \(C_4=\sum_{j=0}^4 c_j Z^j\) is exactly
\[
                      Q_p C_4=1-c_5 Z^5+\pi c_4 Z^6 .
\]
As \(Q_p^{-1}=1+O(u)\) in \(\mathcal A\), this proves
\[
          Q_p^{-1}=C_4+c_5 Z^5+O(u^6)
                   =\sum_{j=0}^4 (c_j-d_j c_5)Z^j+O(u^6).
\]
Thus the first monic-\(D\) correction to the raw inverse coefficients is at **fifth** order, not fourth. In fact \(\overline{c_5/\sigma^5}=1-4(2/9)+3(2/9)^2=7/27\), a unit, and all five \(d_j\) are units at \(47\). Monic reduction and inversion by the unit \(Q_p\) preserve the displayed ideal bounds.

The amplitude acquires a different normalization first at order four, because it reads \([Z]ZL\), not \([1]L\):
\[
          a/\gamma=1-d_1 c_4+(d_1d_4-d_0)c_5+O(u^6).
\]
In particular \(a\ne0,\ v(a)=v(\gamma)\), with no need for \(a\) itself to be a unit. Put \(\ell_j=b_j/a\) and \(s=\ell_1\). Inverting the unit \(a/\gamma\) through order five gives
\[
\begin{split}
             s&=\sigma+d_1(\sigma c_4-c_5)+O(u^6)
                    =\sigma+d_1\pi c_3+O(u^6),\\
       \ell_j&=c_j-d_j c_5+O(u^6)\qquad (2\le j\le4).
\end{split}
\]
The \(\ell_1\) correction is still of order five (\(\pi c_3\) has order five). Replacing \(\sigma^j\) by \(s^j\) in any relevant \(j\ge2\) costs at least order six, by exact polynomial divided differences.

## 3. Paid leading and next ratios

Use \(c_2=\sigma^2-\pi,\ c_3=\sigma^3-2\sigma\pi,\ c_4=\sigma^4-3\sigma^2\pi+\pi^2\). The displayed identities give the following coefficientwise bounds:
\[
\begin{aligned}
 \ell_2&=(7/9)s^2-(4/81)s^3+O(u^4),\\
 \ell_3&=(5/9)s^3-(8/81)s^4+O(u^5),\\
 \ell_4&=(31/81)s^4+(761/1458)s^5+O(u^6).
\end{aligned}
\]
In the last line the order-five term of \(c_4\) is \(-92/729\) in powers of \(\sigma\). The fixed-quintic correction is \(-d_4(7/27)\) with \(d_4=-5/2\), giving \(-92/729+35/54=761/1458\). In particular it would be incorrect to use the raw power-series coefficient \(-92/729\) for the fifth-order test. The six displayed coefficients are all units at \(47\) (the last reduces to \(9\)), and \(v(s)=e\). Thus the assumed physical two-pole branch forces the three unambiguous leading residues \(ab_2/b_1^2\), \(a^2b_3/b_1^3\), and \(a^3b_4/b_1^4\) to be \(7/9,5/9,31/81\), respectively. In each refined test divide the **actual** difference \(\ell_j-C_js^j\) by \(s^{j+1}\), where \(C_j\) is its displayed leading coefficient; the residues are \(-4/81,-8/81,761/1458\). Their numerators have exact valuation \((j+1)e\) on the normalized scale. For example the first refined ratio in unsubstituted canonical entries is
\[
           \overline{\frac{a^2 b_2-(7/9)a b_1^2}{b_1^3}}
                    =-4/81.
\]
The leading ratio for \(j\) uses expansion through order \(j\) with higher-order remainder; the refined ratio uses order \(j+1\). Hence this is one first-order test, the leading orders \(2,3,4\), and the refined orders \(3,4,5\), respectively. These comparisons use ratios of actual nonzero field elements with already paid valuations, never a residue ratio \(0/0\).

## 4. What a remaining zero-matrix place would need

An additional homogeneous polynomial in the unscaled \(a,b_j\) (even the exact projective reverse norm) reduces to zero throughout \(\bar M=0\). It cannot by itself distinguish the unknown depth of the common scale. The [common leading jet theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-zero-common-leading-jet/README.md) finds the projective residue only after a genuinely attained common scale. To apply this stronger ladder, an exact local test must control the relative valuations through depths \(v(a)+j e\), and through \(v(a)+(j+1)e\) for a chosen refined test, or use a separately recovered physical scalar. It is not enough that the entries vanish to those orders in one reduced formal parameter.

For example, let an exact auxiliary common zero \((t_0,r_0)\) of \(F,a,b_1,\ldots,b_4\) lift the candidate residue, with one of \(F_r,F_t\) a unit. It need not itself be a tableau. In a common valued extension use the other coordinate's actual displacement \(\delta\) as parameter. Finite implicit Taylor remainders transfer to the actual branch by the unit divided difference in the solved coordinate. If the first true nonzero Taylor terms of the five entries have unit coefficients and respective orders \(m_0,m_j\), their valuations are \(m_0v(\delta),m_jv(\delta)\) for every nonzero \(\delta\) in the disk. The equality case \(\delta=0\) is the exact centre and has true rank zero, impossible. Necessarily
\[
                d=m_1-m_0>0,\qquad m_j=m_0+jd;
\]
the ratios of the leading unit coefficients must also match §3. To test a refined order \(k\), the actual finite coefficients through order \(m_0+kd\) suffice if the Taylor remainder is integral and divisible by one further power of \(\delta\): divide the true common factor \(\delta^{m_0}\), solve with its unit coefficient, then divide by the true \(s^k\). This is not a claim that the first Taylor coefficients at all such centres are units. Nonunit coefficients require valuation comparisons including possible ties; nonsmooth residue points require a source-paid local Newton parameterization or another original scalar equation.

The previously paid fixed scale fibres do not supply these remaining geometric centres/jets. On the remaining rank-zero support one still needs either exact implicit centres and the five entries' leading/successor coefficients (or a proved valuation alternative in singular places), or a characteristic-zero saturated local identity with a unit after dividing by the actual nonzero scale. Reduction of a homogeneous identity at the zero matrix is not such a certificate. No new scan or support identity is used here.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
