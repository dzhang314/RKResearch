# An opposite-weight terminal repeat cannot return before the fourth proper event

**Scope.** In the actual real ordinary width-20 order-14 lower-triangular ranks \((e_6,e_7,e_{11})=(13,14,20)\) non-\(C(2)\) cleared three-mask \(f_4=4\) cell, assume nonzero moving ordinary coupling, invariant adjoint rank two, and repeated exterior terminal with ordinary pool \(B_t=0\). Then its other terminal row \(p\) must occur **after the fourth distinct weighted proper reflected clock**, with no restriction on earlier head splits, pole placements, ordinary signs, or zero diagonal entries. The earlier fifth-clock restriction under \((N\beta)_p=0\) still applies if that premise is earned. No other repeated-terminal case or overall width claim is made.

## 1. Actual paid scalar reads and the refunded fourth diagonal

Use the [exact repeated-terminal projection and anchored tests](../dirk14-width-twenty-unmarked-three-masks-repeated-terminal-third-cut/README.md), where \(N\) is the reflected transpose, \(Y=I-C\), \(\alpha=bw,\ \beta=Y\alpha\), \(v=\pi b,\ h=\pi\alpha\), \(X\) is the retained clock, and \(B=\pi NE\). Suppose \(p\) is before the original fourth weighted proper event. If \((N\beta)_p=0\) the prior full anchored tests already give a contradiction. We handle \((N\beta)_p\ne0\) without assuming a marked quintic primitive.

The literal terminal pair has \(D_2=D_3=D_4=D_5=0\) on each row, as proved in the pinned packet. There are at most three earlier weighted proper labels at \(p\), so all original weighted primitive taps there at those labels vanish by Vandermonde. Consequently every anchored scalar \(P(0)=0\), \(\deg P\le m\) for \(m=3,4,5\), has its projected primitive residual in \(h\mathcal P_{m-3}(X)\). Marked \(m=4\) inputs have that same required error space. The scalar commutator for anchored \(\deg P\le3\) is in \(h\mathcal P_1\). These conclusions do not require \((N\beta)_p=0\). The anchored scalar degree-four commutator projects into
\[
                         h\mathcal P_2(X)+\mathbb R\,\pi\zeta
\]
by the pinned formula and \(M_6=U_r+\zeta\mathcal P_3(Y)\), with \(\alpha\equiv tY\zeta\pmod{U_r}\) and \(t\ne0\). The terminal projected coordinate is the literal retained \(p\); \(v_p=h_p=0\) and \((\pi\zeta)_p\ne0\).

Let \(z_1,\ldots,z_4\) be the first four distinct nonzero scalar-live projected witnesses, and \(V_t(X)=\prod_{j\le t}(X-z_j)\). They exist by the exact scalar moments. The first three head amplitudes are nonzero and the third diagonal is zero by the anchored degree-three logic in the pinned packet. At the genuine projected fourth witness, use the scalar commutator on \(v X V_3\). That input is zero at every prior row in the entire projected prefix. In particular its commutator is zero at the retained terminal row \(p\), since the projected fourth distinct weighted proper event cannot be earlier than the original fourth; the projection only moves a weighted contribution to a later same-clock coordinate. This literal zero at \(p\), where \(h_p=0\) and \((\pi\zeta)_p\ne0\), forces the extra constant coefficient of \(\pi\zeta\) to disappear for this specific probe. The remaining quadratic multiplier is zero at the first three nonzero heads, so its pivot read forces the fourth diagonal to be zero.

## 2. The actual split supplies the missing scalar condition

Since \((N\beta)_p\ne0\) while all proper scalar taps at \(p\) vanish separately, a preceding proper numerical label has weighted inputs from at least two distinct heads. This gives an actual visible split before the projected fourth witness: all such head classes are singleton except possibly the leading pair. If that leading pair's retained mate were still after \(p\) in reflected order, the true \((\eta_u A)_p=0\) and triangularity would force the removed first row's tap there to vanish, and by the zero scalar pool so would the alternate tap at that label. Thus whenever the leading split supplies the nonzero head-weighted tap, the mate is already before \(p\). Its pair pool and the alternate singleton weight are nonzero by the regular-pole guard; hence both different head ratios really are visible in the causal projection. The split label \(r\) is nonzero and among \(z_1,z_2,z_3\).

The scalar probes \(P_4=XV_3\) and \(P_5=X^2V_3\) have zero numerical operator image through the explicit fourth pivot, and both have precisely their paid scalar anchored error bands. At the split \(r\) the two distinct normalized head values \(h_i/v_i\) therefore force
\[
                                J P_4(r)=J P_5(r)=0 .
\]
If \(a,b\) denote the other two roots of \(V_3\), the exact primitive evaluations are
\[
 J P_4(r)=-r^3\bigl(3r^2-5(a+b)r+10ab\bigr)/60,\qquad
 J P_5(r)=-r^4\bigl(2r^2-3(a+b)r+5ab\bigr)/60.
\]
Consequently \(a+b=r,\ ab=r^2/5\). Upon scaling \(r=1\), the exact polynomial is \(V_3=(X-1)(X^2-X+1/5)\).

The \(t=3\) anchored prefix kernel, which uses only the paid \(m=4\) constant mark, gives normalized head amplitudes at the first two witnesses proportional to \(z_i^2 V_3'(z_i)\), with nonzero common factor. The scalar probe \(P_3=X V_2\) at the explicit third pivot has a constant error multiplier, so \(F(X)=J P_3(X)/X^2\) has \(F(z_i)/V_3'(z_i)\) equal at the first two witnesses. If the split label \(1\) were among the first two, write \(s\) for the other root in those two, satisfying \(s^2-s+1/5=0\). Then \(V_2=(X-1)(X-s)\), and
\[
                      F(1)V_3'(s)-F(s)V_3'(1)=-1/50
\]
after the exact quadratic reduction. Contradiction. Hence \(r\) is the third witness, and \(F=V_3'/12\) gives the same normalized amplitude rule at \(z_3\).

Now apply the already paid scalar fourth-pivot probes \(P_4,P_5\) again. The first three head amplitudes identify the full affine and quadratic scalar multipliers, yielding the final [anchored determinant](../dirk14-width-twenty-unmarked-three-masks-repeated-terminal-third-cut/README.md) \((z_4-1)^3(5z_4^2-5z_4+1)/300\). Its nonzero value at the fourth distinct clock contradicts exactness. This closes the \((N\beta)_p\ne0\) case before fourth without making any use of the unearned marked \(m=5\) input.

## Replay

Both exact modes check the two scalar split integrals, the nonzero residue at a putative first-two split, and the final anchored determinant. The actual adjoint and projected scalar read premises are pinned, and no physical stage deletion or Lean build is used.
