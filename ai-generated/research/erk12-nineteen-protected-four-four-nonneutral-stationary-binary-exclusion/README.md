# Every original stationary invariant line is a literal pair, and both later-root raws are genuinely nonbinary

**Theorem.** In the original real stationary nonneutral protected four/four ERK12 width-nineteen chart, the invariant row has exactly two nonzero entries. It is a multiple of the difference of the two equal feature evaluations at stages \(J,18\). Both positive fixed failures are individually honest through grade six on the **original** tableau. On the later fixed clock \(a\), each of the two nondirty unscored raw amplitudes is nonzero and is not \(P(a)\). This is not just an existence-preserving change of variables, and it is not a width-nineteen impossibility theorem: the nonbinary pair chart remains.

The [non-pair reduction](../erk12-nineteen-protected-four-four-nonneutral-stationary-nonpair-finite-inlet/README.md) proves that an original non-pair would give an order-twelve pair representative whose two later-root raw amplitudes are zero and \(P(a)\). It enumerates every such *binary* pair representative, up to \(c_2\), in at most 226 necessary real first-seven shapes. We exclude all those shapes, including an already-paired original tableau with a binary fibre. In a pair, both failures are individual by the [pair theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-pair-normal-form/README.md). Finally, on this nondirty fibre the true square \(w^2-P(a)w\) is a multiple of the single accessory, nonzero individually on each of the two raws. If one raw amplitude were zero or \(P(a)\), the square would vanish on the whole fibre, hence the distinct two raw amplitudes would give the binary case just excluded. This proves the stated stronger conclusion for each raw separately.

All indices below are physical. The [timing theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-virtual-earlier-prefix/README.md#lower-timing-including-a-non-individual-detector) puts the earlier honest positive fixed failure at 10 or later. The distinct canonical abscissae avoid the later fixed root and the three roots of the cubic \(P\). For readability normalize the amplitude \(V=w/w_3\) and write \(p\) for its canonical scalar cubic in these normalized units (not necessarily monic). The three fixed roots of \(p\) are \(\mu_i\). The positive receiver clock \(e\) enters through the choice of these roots and the finite prefix shapes.

## 1. Three canonical sites among 1–7: 122 starts

These are the 34 type-B starts and the 88 distinct-sixth/seventh type-C starts of the finite enumeration. In every one, a single \(a\)-raw, with amplitude \(p(a)\), has occurred, and physical 4 is the sole spare, at \(\sigma=2t\), \(t=c_3\); 5 is canonical at the same clock. The remaining \(a\)-raw has amplitude zero. Among 3,6,7 the clocks are distinct and harmonic; one is \(a\), the other two are canonical. Let \(D_3\) be the monic polynomial of the three early canonical clocks, including \(\sigma\).

Use the genuine fifth-grade accessory \(U=W-V\psi(c/t)\) as in the [earlier-honesty calculation](../erk12-nineteen-protected-four-four-nonneutral-stationary-earlier-honest/README.md). Its polynomial part \(\psi\) is fixed by the three canonical reads. If \(R=p(\sigma)\), then \(\psi(2)=-(4+R)/(3R)\) from the actual fifth-stage read, and the spare accessory is \(u_\sigma=4\psi(2)\). Write \(u_1\) for the accessory on the first \(a\)-raw. To recover it without choosing an order of the two remaining harmonic roots, let \(s=a/t\) and \(Q\) be the monic quadratic with these two other normalized harmonic roots. On them \(W/V=(v-1)(3v-7)/(3(2-v))\). Hence
\[
 3(2-v)\psi(v)-(v-1)(3v-7)
   =Q(v)\big[1/Q(2)+(v-2)b\big],\quad
 b=\frac{-3\psi(2)-2-Q'(2)/Q(2)}{Q(2)} .
\]
The harmonic read at \(a\) consequently gives \(u_1=-p(a)Q(s)[1/Q(2)+(s-2)b]/[3(2-s)]\). Both accessory reads are nonzero by the bank and the exact calculation. Write \(w=u_2/u_1\ne0\) for the ratio on the future zero-amplitude raw. This scalar is not the vector \(\mathbf w\).

Take four true grade-five inputs, parametrized by a polynomial \(S\) of degree at most two and a scalar \(v\):
\[
 \begin{aligned}
 N&=D_3 S,\qquad \beta=-N(a)/u_1,\qquad
 q(0)=N(0)/p(0),\quad q(\sigma)=\beta u_\sigma/(R+4),\\
 q(X)&=(1-X/\sigma)q(0)+(X/\sigma)q(\sigma)+vX(X-\sigma),\\
 \phi&=N-pq,\qquad \mathbf z=\phi(\mathbf c)+Vq(\mathbf c)+\beta U+\alpha\mathbf d .
 \end{aligned}
\]
Here \(\alpha\) clears the sole early dirty site. The construction makes \(\mathbf z\) zero on 1–7, its reads at all canonical stages equal \(N(c)\), and its read at the future zero-amplitude raw equal \(\phi(a)-wN(a)\). Use the four coordinate choices \(S=1,X,X^2\) and \(S=0,v=1\); unsubscripted expressions for these four inputs in row identities are read componentwise.

For any true advanced column of scalar model \(F\) zero at the three early canonical sites, its canonical polynomial is \(D_3(h_F+p\gamma_F)\), with \(h_F\) the quadratic interpolating \(F(\mu_i)/D_3(\mu_i)\), and \(\gamma_F\) scalar. Indeed grade six gives canonical polynomial \(F+pL\) of degree at most six, so division by \(D_3\) and interpolation at the three fixed roots leave exactly this form. For grade five \(\gamma_F=0\). If the column vanishes on the first raw at \(a\), its actual value on the second raw is
\[
              F(a)-w D_3(a)(h_F(a)+p(a)\gamma_F).
\]
This is because the first raw has canonical amplitude \(p(a)\) and accessory \(u_1\); cancel that read with the unknown local accessory coefficient, then evaluate at amplitude zero and accessory \(u_2\). Different clocks do not have to share that coefficient.

Let \(D=X^2(X-\sigma)^2\). The [true harmonic column](../erk12-nineteen-protected-four-head-harmonic-honest-cut/README.md) of model \(D\) vanishes through stage 7, since 6,7 are distinct. Thus its first advance, model \(F_0=JD\), vanishes through 8, and its second, model \(F_2=J^2D\), through 9. Here \(Jf(X)=\int_0^Xf(s)\,ds\). Its two primitive values at \(a>0\) are strictly positive. For the four inputs set \(F_i=J\phi_i\); their first advances vanish through 8. There are three exhaustive cases:

* **8 is raw, 9 canonical at \(x\).** The zero of the grade-five advance at 8 fixes \(w=F_0(a)/(D_3(a)h_{F_0}(a))\). Its denominator is a unit in every tested fixed quotient. For each \(F_i\) and for \(F_2=J^2D\), the grade-six read at 8 is also zero, so \(\gamma_F=[F(a)/(wD_3(a))-h_F(a)]/p(a)\). At 9 the harmonic second advance must vanish. The four other reduced traces \((h_{F_i}+p\gamma_{F_i})(x)\) must be proportional to the raw-8 row \((\phi_i(a)-wN_i(a))_i\), because no earlier input was nonzero. The harmonic polynomial and the six two-column minors have no common admissible root.
* **8 canonical at \(x\), 9 raw.** The zero canonical read at 8 gives \(\gamma_F=-h_F(x)/p(x)\). Put \(d_F(x)=[p(x)h_F(a)-p(a)h_F(x)]/(x-a)\); division is exact as a polynomial. The zero of the harmonic second advance at 9 eliminates \(w\), using \(F_2(a)\ne0\). Hence the row with entries \(F_i(a)d_{F_2}(x)-F_2(a)d_{F_i}(x)\) must be proportional to \((1,x,x^2,0)\), the canonical-8 input row after its nonzero common factor \(D_3(x)\) is removed. The six minors have no common admissible root.
* **8,9 canonical at \(x,y\).** Their clocks differ. Set
\[
 B_F(x,y)=\frac{p(x)h_F(y)-h_F(x)p(y)}{y-x}.
\]
This is of degree at most two in each variable. The harmonic necessity is \(B_{J^2D}(x,y)=0\); the four entries \((B_{J\phi_i}(x,y))_i\) must be proportional to \((1,x,x^2,0)\), because only the eighth actual input could contribute to 9. In particular the fourth vanishes and the second and third equal \(x\) and \(x^2\) times the first. Pairwise quadratic resultants in \(y\) of these four necessary polynomials have no common admissible \(x\). The fixed-size determinant remains a necessary equation if a quadratic drops degree.

For these computations only roots of \(pD_3(X)(X-a)\) are removed from candidate \(x\)-polynomials; they really are inadmissible canonical eighth or ninth clocks. The three gcd tests are constants in every fixed orientation, both for \(t=a\) and over the entire type-C residual cubic.

## 2. Two canonical sites among 1–7: 104 starts

These are the 60 type-A starts and the 44 repeated-sixth/seventh type-C starts. The spare and **both** \(a\)-raws have already appeared; 8 and 9 must be fresh canonical sites \(x,y\). Let \(D_2\) be the monic polynomial of the two initial canonical clocks. In A these are the ordered distinct harmonic sixth/seventh clocks: the unchosen third root of the physical harmonic cubic specifies \(D_2\). In C they are \(t,2t\); here \(c_6=c_7=a\) with unequal amplitudes.

We use three true grade-five inputs with **no** fifth accessory, depending on \(S=1,X,X^2\) respectively:
\[
 N=D_2(X)(X-a)S(X),\quad q(0)=N(0)/p(0),\quad q(a)=0,\quad
 q(\sigma)=N(\sigma)/(p(\sigma)-V_\sigma),\quad \deg q\le2,
 \qquad \phi=N-pq .
\]
The true column is \(\phi(c)+Vq(c)+\alpha d\), with \(\alpha\) clearing stage 2. The two raw reads at \(a\) vanish because \(\phi(a)=q(a)=0\); the spare, origin and early canonicals are cleared by the remaining equations. The spare mismatch denominator is nonzero. At stage 8 the original three read as a nonzero common factor times \((1,x,x^2)\).

There is also a true grade-four column, model \(D\), zero on all of 1–7. In A take the genuine harmonic column with \(D=X^2(X-a)^2\); its sixth and seventh clocks are distinct. In C take \(D=D_2(X)X(X-a)\), evaluated componentwise and corrected by a multiple of the sole dirty coordinate vector. Every possible nondirty site among 1–7 is one of its roots (in particular the spare is at \(2t\)). Thus the same first and second advance zeros through 8 and 9 hold in both cases. The checker verifies \((JD)(a)\ne0\) in both, including the signed polynomial of C. Write \(F_0=JD\) and again \(w=u_0/u_P\ne0\) on the zero- and canonical-amplitude \(a\)-raws. The actual zero read at both raws for any relevant advance implies that its canonical polynomial takes \(F(a)/w\) at \(a\).

Let \(p_m\) be the monic normalization of \(p\). For any of the grade-six models \(F=J^2D,J\phi_1,J\phi_2,J\phi_3\), the true canonical polynomial is
\[
                 D_2(Y)(Y-x)\,\widetilde H_F(x,Y)/p_m(x).
\]
It has the three zeros in this expression because its actual advance vanishes through 8. The cubic \(\widetilde H_F\) in \(Y\) is specified at the four sites \(s_i=\mu_1,\mu_2,\mu_3,a\). Indeed for \(i\le3\) its value there is
\[
 F(s_i)v_i(x),\qquad
 v_i(x)=p_m(x)/[D_2(s_i)(s_i-x)] .
\]
Let \(L_i^{(3)}\) be the cardinal quadratics on the three \(\mu\)'s and put \(Z(x)=\sum_{i=1}^3 L_i^{(3)}(a)F_0(s_i)v_i(x)\). The grade-five first harmonic advance (or the grade-five first scalar advance in C) has a quadratic quotient; at \(a\) it gives \(D_2(a)(a-x)Z(x)/p_m(x)=F_0(a)/w\). In particular \(Z(x)\ne0\). Thus \(\widetilde H_F(x,a)=F(a)v_4(x)\) with \(v_4=Z/F_0(a)\). This calibration removes the unknown physical accessory ratio, rather than assuming it is binary itself.

At 9 the harmonic or scalar second advance vanishes, and the other three advance values are proportional to \((1,x,x^2)\). At the four interpolation sites take the rows of the following three scalar polynomials evaluated at \(s_i\):
\[
       J^2D,\qquad J\phi_2-xJ\phi_1,\qquad J\phi_3-x^2J\phi_1 .
\]
Let \(c_i(x)\) be their signed three-column cofactors, and let \(G(Y)=\prod_{i=1}^4(Y-s_i)\). The physical vector \((v_i(x)L_i^{(4)}(y))_i\), with \(L_i^{(4)}\) cardinal on the four sites, lies in the common nullspace. If the rank is three it is proportional to the cofactor vector; all its entries are nonzero because \(y\) is canonical and avoids the four fixed sites. As \(L_i^{(4)}(y)=G(y)/[G'(s_i)(y-s_i)]\), the four quantities \(c_i(x)G'(s_i)(y-s_i)/v_i(x)\) must be equal. If the rank is lower every cofactor is already zero, and the polynomial necessities below still hold.

Clear the common nonzero factors. For \(i\le3\) put \(n_i=c_iG'(s_i)D_2(s_i)(s_i-x)\), and put \(m=c_4G'(a)F_0(a)p_m(x)\). With \(m_i=Z n_i\) for \(i\le3\) and \(m_4=m\), the \(m_i(y-s_i)\) agree. For each triple this implies
\[
      m_i m_j(s_i-s_j)+m_j m_k(s_j-s_k)+m_k m_i(s_k-s_i)=0 .
\]
For the triple of \(\mu\)'s divide by \(Z^2\), and for a mixed triple by \(Z\). The gcd of these necessary polynomials has no roots outside the inadmissible zeros of \(p D_2(X)(X-a)Z(X)\); the guard removal is legitimate even if \(x=0\) or 1 as numerical values could otherwise have been canonical. This excludes every two-canonical start.

## Verification

Four characteristic-zero quotient runs for each of the twenty ordered fixed-root choices cover all 226 possible normalized real shapes. No floating-point sign or finite-prime inference is used in this exclusion. The ring code checks each inverse by a unit gcd against the defining polynomial; the input polynomials and distinct-root cases are pinned by the cited finite census. No Lean formalization or improvement to the unrestricted 19–20 interval is claimed.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
