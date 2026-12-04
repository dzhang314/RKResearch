# The full original stationary four/four chart has only finitely many abscissae through stage ten

**Theorem.** For real width-nineteen, order-twelve explicit tableaus in the original stationary nonneutral protected four/four chart, the ordered list
\[
                          (c_3,c_4,\ldots,c_{10})
\]
belongs to a fixed finite set of real algebraic lists, over **all** choices of the positive fixed roots. The arbitrary nonzero second abscissa \(c_2\) is deliberately omitted; \(c_1=0\). This is a finite necessary spectrum, not an enumeration of feasible tableaus, not a restriction on other rank charts, and not a new unrestricted stage-count bound.

The [original binary exclusion](../erk12-nineteen-protected-four-four-nonneutral-stationary-binary-exclusion/README.md) makes both positive fixed failures individually honest and both nondirty later-root raw amplitudes different from zero and the canonical amplitude. The [retained bank](../erk12-nineteen-protected-four-four-nonneutral-stationary-four-raw-bank/README.md) and [four-canonical exclusion](../erk12-nineteen-protected-four-four-nonneutral-stationary-four-canonical-prefix-exclusion/README.md) leave exactly two or three canonical sites in physical 1–7; the spare is there by the [earlier-honesty theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-earlier-honest/README.md). The [two-canonical spectrum](../erk12-nineteen-protected-four-four-nonneutral-stationary-two-canonical-finite-nine/README.md) already handles the two-canonical case through nine. We first prove finiteness through nine in the other case, then treat ten in both.

## 1. Three early canonical sites: two algebraic clock curves, four true inputs

Exactly one of the two nondirty raws on the later positive fixed clock \(a\) has occurred by 7. Hence the unequal-amplitude pair at \(\sigma=2t\), \(t=c_3\), comprises the spare and a canonical, not the two \(a\)-raws. Among 3,6,7 one is the first \(a\)-raw and two are canonical. The sixth and seventh cannot repeat: their common clock cannot be \(t\) or \(2t\), two canonical abscissae cannot coincide, and two \(a\)-raws have not occurred. All three therefore have the [harmonic amplitude and genuine fifth-grade reads](../erk12-nineteen-nonneutral-four-three-seventh-row/README.md). Write \(V=w/w_3\), \(h_t(X)=(X/t)^2(2-X/t)\), and let \(p_m\) be the fixed monic cubic whose three distinct roots \(\mu_i\) are positive. On every canonical row \(V=p(c)\), where \(p=p_m/m\) for a nonzero scale \(m\). Let \(D_3\) be monic with the three early canonical roots, \(D_2=D_3/(X-\sigma)\).

* **First raw at 3.** Then \(t=a\), and 6,7 are two distinct roots of \(p_m(X)-m h_t(X)\). If cubic, its unselected third root \(u\), counting multiplicity, gives \(m=p_m(u)/h_t(u)\); its quotient by \(X-u\) determines \(D_2\). The denominators are nonzero since the physical cubic is nonzero at 0 and at the early canonical clock \(2t\). If its degree drops, \(m=-t^3\) is already fixed, making the two remaining clocks finite.
* **First raw at 6 or 7.** Then 3 is canonical, \(m=p_m(t)\), and the other canonical among 6,7 is a root \(z\) of \([p_m(X)t^3-p_m(t)X^2(2t-X)]/(X-t)\), of degree at most two in \(X\). Now \(u=t\) and \(D_2=(X-t)(X-z)\). The quadratic may drop degree at isolated \(t\), but cannot be the zero polynomial at any physical \(t\ne0\) since the undivided polynomial is nonzero at 0. Thus finitely many \(t\)'s always give finitely many such clocks.

In either family let \(v=h_t(a)\) be the first raw amplitude, \(P=p(a)\), \(R=p(\sigma)\), so \(v,P,v-P,R\ne0\). A genuine fifth-grade accessory is \(U=W-V\psi(c/t)\), where \(W=(A/t)((c/t-1)V)\), and the quadratic \(\psi\) is fixed by the three canonical reads. On the pair at \(\sigma\) the true values are \(W=-(4+V)/3\); thus \(\psi(2)=-(4+R)/(3R)\) independently of which of 4,5 is the spare. If \(A_\sigma=-4/3\), the spare accessory there is \(A_\sigma(1-V_\sigma/R)\). On the other two canonical clocks the known harmonic ratio is \((s-1)(3s-7)/(3(2-s))\), \(s=c/t\). These two roots and \(\psi(2)\) determine the accessory value \(u_1=U_{\rm first\ raw}\) at \(a\) as in [the binary interpolation calculation](../erk12-nineteen-protected-four-four-nonneutral-stationary-binary-exclusion/README.md#1-three-canonical-sites-among-17-122-starts), with **actual** amplitude \(v\) instead of \(P\). In particular the calculation does not require the spare's individual amplitude.

Construct four inputs with \((N,\beta)=(D_3,0),(XD_3,0),(X^2D_3,0),(0,1)\), in that order. Set
\[
 q(0)=N(0)/p(0),\qquad q(a)=\frac{N(a)+\beta u_1}{P-v},\qquad
 q(\sigma)=\beta A_\sigma/R,\qquad \deg q\le2,
 \qquad \phi=N-pq .
\]
The genuine grade-five column \(\mathbf z=\phi(c)+Vq(c)+\beta U+\alpha d\) vanishes through 7: on the three canonical sites its value is \(N\); the interpolation clears the origin, first raw and spare, and \(\alpha\) clears dirty stage 2. Its value at **every** canonical site is \(N\). The fourth input, with \(N=0,\beta=1\), is consequently zero on all canonicals, and its scalar model \(\phi_3=-p q\) has \(q\ne0\) because \(q(\sigma)=A_\sigma/R\ne0\).

Let \(F_i=J\phi_i\) for these four inputs indexed \(i=0,1,2,3\), with \(Jf(x)=\int_0^x f(y)\,dy\). The genuine harmonic input of model \(D=X^2(X-\sigma)^2\) vanishes through 7, since 6 and 7 are distinct. Its first advance, model \(T=JD\), vanishes through 8, and its second, model \(B=J^2D\), through 9. Both \(T(a),B(a)\) are positive. For a model \(F\) from a zero-through-seventh advance, let \(h_F\) be the quadratic interpolating \(F(\mu_i)/D_3(\mu_i)\). Its full grade-six canonical trace has form \(D_3(h_F+p\gamma_F)\), by its three early canonical zeros and its prescribed values at the roots of \(p\). The grade-five trace of the first harmonic advance is exactly \(D_3h_T\).

## 2. The model rows of the fourth input and the second harmonic advance are independent over the reals

Suppose \(F_3(\mu_i)=\lambda B(\mu_i)\) at the three fixed roots. Both sides have a double zero at the origin, and degree at most six. Thus
\[
                 F_3(X)-\lambda B(X)=X^2p_m(X)\ell(X),\qquad \deg\ell\le1 .
\]
At each positive \(\mu_i\), the left derivative is \(-\lambda T(\mu_i)\), since \(\phi_3=-p q\). Here \(T(\mu_i)>0\). On the other side the derivative is \(\mu_i^2 p_m'(\mu_i)\ell(\mu_i)\). The signs of \(p_m'\) in increasing root order are \(+,-,+\). An affine function cannot alternate nonzero signs twice; therefore \(\lambda\ne0\) is impossible. If \(\lambda=0\), the same identities force \(\ell\) to vanish at all three points, so \(F_3=0\), contrary to its nonzero derivative polynomial \(-p q\). Also \(B(\mu_i)>0\) at all three roots. Hence these two triples are always linearly independent, including at exceptional algebraic parameters.

## 3. Three disjoint possibilities for 8 and 9

The first positive honest fixed failure is not earlier than 10. Only the second \(a\)-raw remains unaccounted for among the unscored rows.

**Both 8 and 9 canonical**, at distinct \(x,y\). A zero at 8 gives \(\gamma_F=-h_F(x)/p(x)\). The second harmonic advance and the fourth input's first advance also vanish at 9. The latter vanishes because its original value is zero at the canonical eighth stage. Partial fractions of \(h_F/p_m\) show that the vector
\[
 d_i=\frac{1}{p_m'(\mu_i)D_3(\mu_i)(x-\mu_i)(y-\mu_i)}
\]
annihilates the two model rows \((B(\mu_i))_i,(F_3(\mu_i))_i\): take the divided difference at \(x,y\) of the respective quotients. For the other three inputs the first advances at 9 are proportional to \(D_3(x)(1,x,x^2)\), their eighth-stage reads. Their divided differences therefore give \((\sum_i d_i F_j(\mu_i))_{j=0,1,2}\) proportional to \((1,x,x^2)\). These assertions retain the case of a zero tap from 8.

Write \(g_i\) for the three cross-product coordinates of the independent rows just proved. At a physical solution \(d\) is proportional to \(g\), so no \(g_i\) vanishes. Putting \(V_j=\sum_i g_i F_j(\mu_i)\), a necessary scalar equation in the **early parameter alone** is \(V_1^2-V_0V_2=0\). No division by these three numbers is needed. At any fixed physical early parameter the quadratic \((X-x)(X-y)\) is itself determined: its three values at \(\mu_i\) are proportional to \(1/[p_m'(\mu_i)D_3(\mu_i)g_i]\). Interpolate and make monic. Thus only finitely many ordered eighth/ninth clocks can occur there.

**8 is the second raw, 9 canonical** at \(x\). If the two raw amplitudes are \(v,v_2\), the true square gives the ratio \(r=u_2/u_1=v_2(v_2-P)/[v(v-P)]\). At the first raw a vanishing model column with canonical correction \(pL\) satisfies \(F(a)+vL(a)+\eta u_1=0\); its value on the second is \((1-r)F(a)+(v_2-rv)L(a)\). For the first harmonic advance let \(L_T=(D_3(a)h_T(a)-T(a))/P\). The zero at 8 and the distinct amplitudes force
\[
 v_2=\frac{(P-v)T(a)}{T(a)+vL_T},\qquad r=\frac{T(a)+v_2L_T}{T(a)+vL_T}.
\]
The first numerator is nonzero, so no physical case has zero denominator. Every grade-six trace under consideration now vanishes on both raws, so by [the two-raw calibration](../erk12-nineteen-protected-four-four-nonneutral-stationary-two-canonical-finite-nine/README.md#1-transfer-of-the-cofactor-equations-without-a-binary-hypothesis) its value at \(a\) is \(\xi F(a)\), with \(\xi=D_3(a)h_T(a)/T(a)\ne0\). The reduced cubic is
\[
 H_F=h_F+p\,[\xi F(a)/D_3(a)-h_F(a)]/P .
\]
At stage 9, \(H_B(x)=0\), and the row \((H_{F_i}(x))_i\) must be proportional to the fixed actual raw-eighth input row \((N_i(a)+(v_2-P)q_i(a)+r\beta_i u_1)_i\). Its six two-column minors thus vanish. Their linear combination with coefficients \(1,2,4,8,16,32\) and \(H_B\) must have a common root. The resulting fixed-size (3,3) resultant is a necessary early-parameter equation. Even if its degree drops elsewhere, \(H_B\) cannot be identically zero at a physical parameter: its value at \(a\) is \(\xi B(a)/D_3(a)\ne0\). Hence the remaining ninth clock is finite once the early parameter is fixed.

**8 canonical at \(x\), 9 the second raw.** For any model define the quadratic-or-lower polynomial \(d_F(X)=[p(X)h_F(a)-P h_F(X)]/(X-a)\) by exact polynomial division. The zero of the second harmonic advance on raw 9 eliminates the common local term in the other first advances. More explicitly, the same two-raw calculation gives \(v_2-rv=-v_2(v_2-v)/(v-P)\ne0\). Subtract the second harmonic raw equation times \(F_i(a)/B(a)\), and use the canonical zero at 8. Up to the same nonzero factor for all four inputs, the residual row has entries
\[
       C_i(x)=B(a)d_{F_i}(x)-F_i(a)d_B(x).
\]
It must be proportional to \((1,x,x^2,0)\), since only the eighth input value can contribute to 9. Thus \(C_3\) and \((C_1-XC_0)+2(C_2-X^2C_0)\) must have a common root. Their fixed-size (2,4) resultant supplies another early-parameter equation. The first polynomial cannot vanish identically at a physical parameter: that would make \(B(a)h_{F_3}-F_3(a)h_B\) a multiple of the cubic \(p\) although its degree is at most two, forcing it to be zero. Its three fixed values would then contradict the independent real rows in §2. Thus \(c_8\) has at most two possibilities at any fixed early parameter. The second raw amplitude, if needed, is uniquely determined by the zero of the second harmonic advance using the displayed formula with model \(B\) instead of \(T\) and the correction fixed by \(x\).

## 4. Why the clock curves give finite sets, and why stage ten stays finite

The exact replay specializes the free parameter to \(-1\) in each of the two families (the unselected root in the first, \(t\) in the second), for each of the twenty ordered choices of the fixed roots. At each specialization the scalar equation in the two-canonical case is nonzero; the raw-eighth polynomial pair has literal degrees \((3,3)\) and unit gcd; the raw-ninth pair has degrees \((2,4)\) and unit gcd. Thus all three parameter equations are *nonzero* rational functions. In the second family the test is over the full monic quadratic quotient for \(z\), with unit/degree tests on both components, not just one chosen real root. Equivalently, the determinant of multiplication (the field norm in the irreducible case) of each equation in that quadratic algebra is nonzero at the specialization, and so is a nonzero rational function of \(t\). A physical solution must be among the finitely many roots of its numerator or the finite exceptional parameter values of denominators or quadratic leading coefficients. The same argument applies to any inverted guard since it is a unit at the specialization. Fixed-size resultants remain necessary at a physical common root even if the leading degree drops. The degree-drop case of the first family and the at-most-quadratic fibres in the second were treated in §1. These are nonidentity certificates in characteristic zero, not an assumption that \(-1\) itself can be a physical clock. Together with the separate real vertical arguments in §§2–3 this proves finiteness through nine.

For stage 10 a fixed failure or an unscored second raw already has clock \(e\) or \(a\); only a fresh canonical requires work.

* With three canonical sites by 7 and **both** 8,9 canonical, the fourth original input vanishes through 9. Its first advance therefore vanishes at a canonical 10. Its reduced polynomial \(h_{F_3}-ph_{F_3}(x)/p(x)\) is known from the eighth clock and is not zero: otherwise \(h_{F_3}=0\) by degree, contrary to §2. It has at most three roots.
* With three canonical sites by 7 and the second raw at 8 or 9, all four reduced cubic traces are fixed by the finite data (both raws have fixed values, or use the zero at the canonical eighth). Among the four inputs, at least a two-dimensional space vanishes on **both** 8 and 9. Its first advances must vanish at 10. The linear map from the four input parameters to the scalar model \(\phi\) is injective: if \(N=p q\) then the three initial canonical zeros of \(N\), all off the roots of \(p\), force the quadratic \(q=0\); its value at \(\sigma\) then gives \(\beta=0\). For every source in this two-dimensional space the first advance vanishes on **both** raws, even when the second raw is physical 9 (the possible eighth input is zero). If its reduced advance trace is identically zero, \(J\phi\) vanishes at all three \(\mu_i\) and at \(a\) (by \(\xi\ne0\)), and has a double zero at the origin. These degree-at-most-six polynomials span a space of dimension at most one. Thus at least one of the two-dimensional source space supplies a **nonzero** reduced cubic vanishing at the tenth clock.
* With only two canonical sites by 7, let \(x,y\) be the already finite canonical eighth and ninth clocks. In the preceding [two-canonical proof](../erk12-nineteen-protected-four-four-nonneutral-stationary-two-canonical-finite-nine/README.md), use the clean source with \(N=D_2(X)(X-a)(X-x)(X-y)\), a linear combination of its three accessory-free inputs. It is zero through 9, and its first advance trace is already fixed by those data. If the trace were identically zero, its model \(J\phi\) would vanish at the three \(\mu_i\), at \(a\) and at the origin. At both \(a\) and 0 also \(\phi=0\) by construction. These seven zeros counting multiplicity would force \(J\phi=0\), while \(\phi=N-pq\) is not identically zero: none of the three \(\mu_i\) is a root of \(N\). The nonzero reduced cubic must vanish at a new canonical 10.

This argument is about abscissae, not all individual tableau entries. In particular it does not silently fix the unscored spare's amplitude if it follows a canonical site at the same clock. The unrestricted real 19–20 interval is unchanged; no Lean theorem is claimed.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
