# The mixed rank-seventeen origin requires a nonzero proper-root cubic

**Scope.** Work in the exact actual real ordinary width-20 order-14 repeated-exterior-terminal, cleared non-\(C(2)\), \(f_4=4\), nonzero-moving cell with invariant rank three, no irregular poles and \((e_6,e_7,e_8,e_9,e_{11})=(13,14,15,17,20)\). Let \(z_1,\ldots,z_5\) be the first projected proper witnesses of the full causal class projection. Assume the actual weighted origin lies strictly between \(z_4,z_5\), and the literal \(Q_2(xV_3)=0\), for instance when both \(K=M_4\cap U\) lines are proper. Then the strict-fifth amplitude cannot be the common barycentric head \(w_i\propto z_iV_4'(z_i)\). More precisely the normalized scalar read requires a genuinely nonzero cubic and the finite nonvanishing relations below. This does not exclude the full mixed window or a later origin.

## 1. Literal fourth and fifth primitive comparisons

Use the projected \(B,X,v,h\) and actual coefficient \(Q_2\) of the [fifth-kernel packet](../dirk14-width-twenty-unmarked-three-masks-rank-seventeen-fifth-kernel/README.md). Its hypotheses give both explicit fourth and fifth diagonals. Write \(u=z_4,\ r=z_5\),
\[
 U_3=V_3,\quad V=V_4=(x-u)U_3,\quad H=x-r,\quad
 \ell(x)=a+b x,\quad w_i=\frac{z_iV'(z_i)H(z_i)}{\ell(z_i)}\quad(1\le i\le4).
\]
Here \(w_i=h_i/v_i\) are the raw physical projected amplitudes and \(\ell(z_i)\ne0\). Write \(L_a x^j=x^j/(j+a)\) only for the following scalar algebra.

At the fourth, \(vXU_3(X)\) is zero on the strict prefix, and its true output is zero at the explicit pivot. The actual degree-four projected primitive error is affine times \(h\), because the quadratic tap \(Q_2(xV_3)\) vanishes. The weighted origin has not appeared, so there is no factor-of-\(x\) refund here. The scalar primitive is \(x^2 L_2 U_3\). At the fifth, \(v XV(X)\) and \(v X^2V(X)\) are zero throughout the real prefix, including the now appeared weighted origin, and the fifth is explicit. Their true errors in \(h\mathcal P_2\) and \(h\mathcal P_3\) each have a real polynomial factor \(x\), because \(JP(0)=0\) and \(h\ne0\) at that actual origin. Thus their multipliers have degrees one and two on the **effective head \(Xh\)**. These are the only degree-five and degree-six reads used.

With \(W=L_2 V,\ P=xL_2 U_3,\ Z=xL_3 V\), the three exact polynomial representations are consequently
\[
 \ell W=H A V'+E V,\qquad
 \ell P=H C V'+G V,\qquad
 \ell Z=H B_0 V'+F V ,
 \tag{1}
\]
where \(A,C,E,G\) are affine, \(B_0,F\) have degree at most two. These follow by comparison on the four distinct roots of \(V\) and division by that monic quartic. The fifth-pivot equalities are
\[
                      r W(r)=w_r A(r),\qquad r Z(r)=w_r B_0(r),
 \tag{2}
\]
with \(w_r\ne0\) the actual fifth exterior amplitude. Signs of the primitive error multiplier are absorbed into the representing polynomials consistently with (2). The leading comparisons in the first two equations of (1) give
\[
 E'=b/6-4A',\qquad G'=b/5-4C'.
\]
They are ordinary polynomial slopes.

## 2. The genuinely nonzero mixed cubic

Use \(D_a=x\partial+a\). Then \(D_2 W=V,\ D_1 P=xU_3\). At each of the four actual proper roots of \(V\), multiply derivatives of (1) with \(A,C\) and eliminate \(V''\), keeping the contribution from the different \(D_2,D_1\). The resulting polynomial
\[
 T=x\bigl(H(AC'-CA')+AG-CE\bigr)-HAC
\]
satisfies
\[
 T(z_i)V'(z_i)=A(z_i)\ell(z_i)z_i U_3(z_i).
\]
In this elimination \(H(z_i),\ell(z_i)\) are nonzero by the fifth-kernel premises; no division by \(A\) or \(C\) is needed. Thus \(T\) vanishes at the three roots of \(U_3\); its degree is at most three. Write \(T=\kappa U_3\); comparison of leading terms gives
\[
                        \kappa=b(A'/5-C'/6)-A'C'.
 \tag{3}
\]
We now show \(\kappa\ne0\).

Neither \(A\) nor \(C\) is identically zero: \(A=0\) would force the quartic \(L_2V\) proportional to \(V\), impossible because its nonzero constant and leading coefficients have different eigenvalues; \(C=0\) would give five distinct roots of the nonzero degree-four \(xL_2U_3\), including zero. If \(\kappa=0\), evaluation at \(u\) gives \(A(u)=0\), since \(u,\ell(u),U_3(u)\) are nonzero. Evaluation at zero then gives \(C(0)=0\). Write \(A=s(x-u), C=t x\) with \(s,t\ne0\). The vanishing identity becomes
\[
                         s(x-u)G=t x(E+sH).
\]
It follows \(G=(t e/s)x\), \(E=e(x-u)-sH\) for a constant \(e\). Substituting into the first two equations of (1) gives the exact divisibility
\[
             \ell\left(W-\frac{s}{t}(x-u)L_2U_3\right)=-s HV .
\]
If \(\ell\) is constant, (3) gives \(\kappa=-s t\ne0\), a contradiction. Otherwise \(\ell\) must divide \(H\), since it divides \(H V\) and is nonzero at every root of \(V\). Conversely if \(\ell\) is proportional to \(H\), the first and second identities in (1) give \(E(r)=G(r)=0\) using \(V(r)\ne0\), hence \(H\mid T\). The identity \(T=\kappa U_3\) with \(U_3(r)\ne0\) forces \(\kappa=0\). Thus the zero-cubic case is precisely the proportional case before further scalar comparison.

In that proportional case normalize \(\ell=H\) by one common head scaling. Now \(E(r)=0\) and \(E=e(x-u)-sH\) force \(e=0\) since \(r\ne u\). Dividing the first identity in (1) gives
\[
                      L_2 V=\frac{x-u}{18} V'-\frac1{18} V ,
\]
where \(s=1/18\) follows from the leading coefficient \(1/6=3s\). At this point the exact anchored fifth comparison of the [equal-exponent proof](../dirk14-width-twenty-unmarked-three-masks-rank-sixteen-origin-uniform-cut/README.md#3-the-equal-exponent-proper-root-comparison) uses only this identity and the two actual anchored fifth probes already earned in §1. With the same head scaling it supplies the nonzero residual \((x-1)^2/252\) after normalizing \(u=1\); it cannot vanish at \(r\ne u\). Thus this entire proportional case is impossible. We conclude \(\kappa\ne0,\ \ell(r)\ne0\).

In particular
\[
                r A(0)C(0)=\kappa U_3(0),\qquad
                u A(u)\ell(u)=\kappa U_3(u).
 \tag{4}
\]
Every right side is nonzero. At \(r\) the cubic value is \(r(A(r)G(r)-C(r)E(r))\ne0\). If \(A(r)=0\), (2) and then (1) would give \(W(r)=E(r)=0\), a contradiction. Therefore the **literal** fifth weight-normalized head is
\[
                         w_r=\frac{r V(r)E(r)}{\ell(r) A(r)}\ne0 .
\]
This is an original projected scalar amplitude, not a new freely assignable value.

## 3. Why one tempting fifth determinant is not independent

The second fifth comparison does give a real limitation in the special proportional case, but its formally eliminated determinant is not generally an extra independent equation in the generic pencil. In fact \(D_2 Z=xV\) and \(D_2 W=V\) together with the first and third identities in (1) similarly yield
\[
                  A F-B_0 E=-H(A B_0'-B_0 A') .
 \tag{5}
\]
The difference is a degree-at-most-three polynomial vanishing at the four distinct proper roots. At \(r\) it yields \(A(r)F(r)=B_0(r)E(r)\). This is exactly (2)'s scalar compatibility when \(\ell(r)\ne0\), and is automatic from the already paid first-four equations; the independent restrictions are in the three polynomial representations and the substantive mixed cubic, not in treating the last determinant twice.

## Replay

Both exact modes check the differentiated elimination, separate leading-degree/case identities, and the fifth guard under the literal nonzero clock factors. The degree-four quadratic-tap hypotheses, fifth-kernel head ratio and fixed paired-root determinant are pinned mathematical inputs. The generic nonzero-cubic pencil and origin after fifth remain open.
