# The earlier positive fixed failure is individually honest before any change of tableau

**Theorem.** In the original real width-nineteen stationary nonneutral protected four/four ERK12 chart, the earlier positive fixed failure, at clock \(e\), is an individually honest physical stage through grade six. No transformation of the tableau is necessary for this conclusion. Further, in the [pair normal form](../erk12-nineteen-protected-four-four-nonneutral-stationary-pair-normal-form/README.md), the single unscored nondirty site \(k\) away from the later fixed root \(a\) must occur within physical stages **3–7**. If the two \(a\)-raws occupy 4,5, then \(k\in\{3,6,7\}\), so all three nondirty unscored sites have appeared by 7. The remaining pair-normal inlets and the unrestricted ERK12 interval are not settled by this theorem.

## 1. Why the first seven determine four advance polynomials

Use the exact [retained bank](../erk12-nineteen-protected-four-four-nonneutral-stationary-four-raw-bank/README.md): before 18 its only unscored sites are the dirty stage 2, two nondirty raws at \(a\) and the spare \(k\) at \(\sigma\ne0,a\). There are ten distinct canonical abscissae, disjoint from \(a\) and the three roots of the monic cubic \(p\). At canonical rows the invariant core \(U\) vanishes and the genuine normalized amplitude is \(p(c)/p(t)\) when stage 3, at \(t\), is canonical. Individual honest scores at the two positive fixed failures have first physical index at least 10. The [original harmonic inlet](../erk12-nineteen-protected-four-head-harmonic-honest-cut/README.md) makes 4,5 an unequal-amplitude pair at \(2t\). Either this is a canonical and the spare, proving the claim about \(k\), or both are the \(a\)-raws and \(t=a/2\).

In this second case, suppose \(k\) has not appeared by 7. Then 3,6,7 are genuine canonical sites. Their three distinct clocks are the roots of the monic normalization \(D_3\) of
\[
     p_t(X)-(X/t)^2(2-X/t),\qquad p_t(X)=p(X)/p(t).
\]
This follows from the true harmonic reads at the distinct sixth and seventh clocks. Set \(V=\mathbf w/w_3\), and use the genuine fifth-grade accessory
\[
  U_W=W-V\psi(c/t),\qquad W=(A/t)((c/t-1)V).
\]
Here \(\psi\) is quadratic and makes \(U_W\) zero at all canonical sites: the fifth-grade pure space is \(\langle d,u_*\rangle+V\mathcal P_2(c)\), and the three distinct canonical sites 3,6,7 uniquely determine its polynomial part. At 4,5 the actual reads at clock \(a\) satisfy
\[
       (U_W)_i=-4/3-\kappa V_i,\qquad \kappa=1/3+\psi(2).
\]
These are the local [fifth-grade and square calculations](../erk12-nineteen-protected-four-four-nonneutral-stationary-virtual-earlier-prefix/README.md#the-square-fixes-the-fifth-amplitude-not-just-the-first-seven-abscissae); they need only the stated inlet and the three canonical rows, not a nonindividual earlier failure. In particular, writing \(H(v)=p_t(tv)-v^2(2-v)\), one has \(3\psi(2)=-2-H'(2)/H(2)\). The local accessory direction is genuinely present at \(a\), since \(V_4\ne V_5\) and the constant term in the affine expression for \(U_W\) is nonzero. The denominators just used and \(\lambda=4/3+\kappa p_t(a)\) are nonzero in all twenty exact ordered root cases. Write \(\tau=3\lambda/4\).

A genuine grade-six column with scalar model \(F\) has, on 4,5, values \(F(a)+V_i L(a)+\eta (U_W)_i\) for a polynomial \(L\) of degree at most three and an accessory coefficient \(\eta\) on this fibre. This is exactly \(F_6=U+V\mathcal P_3(c)\); no equality of accessory coefficients at unrelated clocks is assumed. If both reads vanish, the two distinct \(V_i\) determine \(\eta=3F(a)/4\) and \(L(a)=3\kappa F(a)/4\). Consequently its scalar-plus-amplitude polynomial takes the **known** value \(\tau F(a)\) at \(a\), even though \(a\) is not a canonical clock.

If this column is also zero at 3,6,7, its trace at every canonical site is therefore
\[
       F(X)+p_t(X)L(X)=D_3(X)H_F(X),\qquad \deg H_F\le3 .
\]
There is no remaining free coefficient: at the three distinct roots \(\mu\) of \(p\) one has \(H_F(\mu)=F(\mu)/D_3(\mu)\), and \(H_F(a)=\tau F(a)/D_3(a)\). These four interpolation sites are distinct and none are roots of \(D_3\).

## 2. Four actual inputs and their ninth stage

Construct four independent parameter choices from a polynomial \(S\) of degree at most two and a scalar \(v\):
\[
 \begin{aligned}
 N(X)&=D_3(X)S(X), &\beta&=N(a)/\lambda,\\
 q(X)&=\frac{N(0)}{p_t(0)}(1-X/a)+\kappa\beta X/a+vX(X-a),&
 \phi(X)&=N(X)-p_t(X)q(X),\\
 \mathbf z&=\phi(\mathbf c)+Vq(\mathbf c)+\beta U_W+\alpha\mathbf d .
 \end{aligned}
\]
The formula represents a genuine grade-five column of scalar model \(\phi\). Its three canonical values vanish by \(N\); its origin value is zero by \(q(0)\). On each of 4,5 its value is \(\phi(a)-4\beta/3+V_i(q(a)-\kappa\beta)=0\) by construction. The free \(\alpha\) clears the dirty stage 2. Hence each \(\mathbf z\) vanishes on every physical row through 7, and \(A\mathbf z\) through 8. The latter's model is \(F=J\phi\), where \(Jf(X)=\int_0^X f(s)\,ds\), so its entire canonical trace is the polynomial already determined above. Use the four coordinate basis inputs, with \(S=1,X,X^2\) and the fourth choice \(S=0,v=1\). Denote their four traces divided by \(D_3\) by the row \(\mathbf H(X)=(H_{J\phi_i}(X))_i\), and their four original canonical reads by \(\mathbf N(X)=(N_i(X))_i\).

The gcd of the four entries of \(\mathbf H(X)\) is one at each fixed orientation. A new canonical site at 8 would be a common root because \(A\mathbf z\) vanishes there and \(D_3\) is nonzero at each fresh canonical. Thus 8 is necessarily the spare, and 9 is a fresh canonical, say of clock \(x\).

Independently, the [actual harmonic column](../erk12-nineteen-protected-four-head-harmonic-honest-cut/README.md) of model \(D(X)=X^2(X-a)^2\) is zero through 7, as the seventh clock is distinct from the sixth. Its second advance is zero through 9 and has model \(J^2D\). Its three canonical zeros and zeros at 4,5 give the same interpolation rule, so \(H_{J^2D}(x)=0\), a nonzero cubic in every fixed case. Furthermore the four inputs have no nonzero value before 8, so
\[
        D_3(x)\mathbf H(x)=A_{98}\,((\mathbf z_i)_8)_i .
\]
The left side is not the zero row by the gcd just checked. Therefore this identity fixes the line of four actual evaluations at the spare, without needing its clock, amplitude, or accessory value.

## 3. No physical tenth stage; transfer to the original tableau

A tenth receiver has only 8 and 9 as possible donors when applied to these four inputs. Their evaluations are proportional to \(\mathbf H(x)\) and equal to \(\mathbf N(x)\), respectively. There are exactly two possible receiver types.

* **Earlier fixed honest stage.** Its advance equals \(((J\phi_i)(e))_i\). Its membership in \(\operatorname{span}\{\mathbf H(x),\mathbf N(x)\}\) requires every three-column minor to vanish. Taking the gcd with \(H_{J^2D}\) gives one.
* **Canonical of clock \(y\).** Its reduced trace \(\mathbf H(y)\) must be in the same span, since \(D_3(y)\ne0\). Compute the four three-column minors as polynomials in \(y\) with coefficients modulo the necessary cubic for \(x\). Each has the tautological factor \(y-x\); remove that factor, legitimately, since all ten canonical sites have distinct abscissae. The remaining four polynomials have degree at most two. Pairwise fixed-size quadratic resultants are necessary even if the degree drops. Their gcd with the cubic for \(x\) is again one.

Each calculation is over the degree-eight Lobatto splitting field in characteristic zero; all twenty root orders give the three unit gcds. Neither kind of row 10 is possible. This proves the pair-normal claim about \(k\).

For the original, ungauged tableau, suppose the earlier fixed failure were not individually honest. The [virtual-prefix theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-virtual-earlier-prefix/README.md) puts the two raws at 4,5 and makes 3,6,7 canonical. Its three-phase invariant support is \(I,J,18\) with \(8\le I<J\). The [pair-normal transformation](../erk12-nineteen-protected-four-four-nonneutral-stationary-pair-normal-form/README.md) changes rows only inside this triple, with both it and its inverse the identity on the first seven coordinates. The original first seven clock, raw, canonical feature and adjusted-score classifications consequently do not change: both original and adjusted weights there are unchanged as well, the latter because the invariant row is supported on the triple. This gives a pair-normal tableau with the excluded inlet. Thus **no** original nonindividual earlier positive fixed failure exists. This corollary does not assert that the original later fixed failure must also be individually honest.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
