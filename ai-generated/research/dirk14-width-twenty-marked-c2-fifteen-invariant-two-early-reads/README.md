# The marked fifteen-row equality has a four-tap clean clock and exact first-two invariant-core reads

**Necessary conditions.** In the actual marked real ordinary width-twenty order-14 rank \((e_6,e_7,e_{11})=(12,14,20)\), assume exactly fifteen physical live rows for \(M_7^0\). The weighted proper clean row \(a\) needs at least four different earlier live clocks with nonzero aggregate actual tap. At least three of its earlier live clock coefficients are positive after multiplication by \(x(a-x)\). If the actual \(F_4\) equals the two-axis invariant core \(U\), there is no exterior origin before the second distinct exterior proper clock, the early repeats of the first proper exterior clock have the same head, and the first two nonzero-head values satisfy the exact two-read relations below. Given their actual calibration, the third distinct exterior proper clock is a root of a nonzero polynomial of degree at most five, and the fourth is either the weighted clean a or a root of a nonzero polynomial of degree at most four. These are scoped finite nodes, not a full width-twenty exclusion.

## 1. Four nonzero live tap pools into the weighted clean proper row

Use the [cardinal head and clean lifts](../dirk14-width-twenty-marked-c2-fifteen-clean-cardinal-rigidity/README.md) and the [actual clock window](../dirk14-width-twenty-marked-c2-fifteen-clean-physical-chronology/README.md). The genuine proper clean lift \(v_a=\mathbf e_a+\gamma_a\mathbf e_s\in E_6\) has scalar cardinal \(H_a\). As \(A\mathbf e_s=0\), on the live rows \(R\) we have
\[
                   A_{i,a}=JH_a(c_i)+w_iQ(c_i)
\]
for some \(Q\in\mathcal P_3\). At earlier live rows this is zero. Any such row with \(w_i=0\) would have \(P(c_i)=0\) by the affine-denominator identity, but \(JH_a(c_i)\ne0\) at these five other fixed Lobatto roots, contradiction. Moreover every earlier live clock has one common nonzero head value: this follows from the rational identity off its possible pole, and at the pole from the displayed zero equation and \(JH_a(\rho)\ne0\), which forces \(Q(\rho)\ne0\). No condition on how many rows repeat that value is needed.

For every earlier live clock \(\xi\), write \(t_\xi\) for the sum of actual taps \(A_{a,i}\) to the earlier live rows at that clock. At the physical row \(a\) all \(A(w\mathcal P_2(c))\) are zero since they are genuinely in \(F_7\). The unweighted clean axes, initial origin, and the physical row \(a\) have zero \(w\), while the terminal is later. Thus
\[
                           \sum_\xi t_\xi w_\xi \xi^j=0,\qquad j=0,1,2.
\]
If at most three \(t_\xi\) were nonzero, Vandermonde and \(w_\xi\ne0\) would force all to vanish. But the exact scalar primitive of \(x(a-x)\) is positive at \(a\): the other contributors, the initial origin and the diagonal at \(a\), have zero input, and the actual pure unweighted columns have zero tap at \(a\). Contradiction. If precisely four tap pools are nonzero, then \(t_\xi w_\xi\) is a common nonzero scalar times the barycentric vector at those four clocks.

More generally, the true scalar equations at row \(a\) through degree six give
\[
          \int_0^a x(a-x)q(x)^2\,dx
                     =\sum_\xi t_\xi \xi(a-\xi)q(\xi)^2,
                               \qquad \deg q\le2.
\]
If fewer than three different coefficients \(t_\xi \xi(a-\xi)\) were positive, a nonzero quadratic of degree at most two could vanish at those positive sites. This would contradict strict positivity of the integral. This does not presuppose positivity of any individual stage weight or tap.

## 2. Invariant \(F_4=U\): actual grade-five moving directions

Now require the genuine invariant equality \(F_4=U\). From the earlier physical chronology the two unweighted clean axes are rows 2 and 3 at distinct nonzero clocks \(u,v\); physical row 4 is the first proper exterior row, at clock \(z\). The original cubic defect \(h\) is nonzero and supported on these axes. Since \(Ah\in U\), on every exterior row the two actual axis taps lie on one line \(\lambda_i\ell\), for a fixed nonzero two-component row \(\ell\) with \(\ell h=0\). Put \(m_j=\ell\cdot(u^j,v^j)\), and write
\[
                         \rho_4=A c^{\odot4}-c^{\odot5}/5 .
\]
On the exterior the two functions \(\lambda,\rho_4\) span the exact two-dimensional moving trace \(w\mathcal P_1(c)\) of \(F_5\). To see that these are all generators, extend grade-four scalar profiles and the genuine pure \(U\): these give \(\rho_4\) and the exterior columns of \(AU\), which are multiples of \(\lambda\). Every grade-five rooted sum of two positive grades splits as \(1+4\) or \(2+3\), up to order. The grade-one and grade-two pure spaces vanish by original \(C(2)\), and multiplying a pure member of \(U\) by a scalar clock power remains in \(U\). Thus rooted sums add no exterior moving vector. Outgoing Hermite from invariant \(U=F_4\) and the already paid grade-five cap give \(F_5=U+w\mathcal P_1(c)\), so the two indicated affine multipliers are independent.

At the first proper exterior row \(z\), the actual exact \(x,x^2,x^3\) primitives (because \(F_4=U\)) give
\[
  \lambda_z(m_2-zm_1)=-z^3/6,\qquad
  2m_3-3z m_2+z^2m_1=0 .
\]
Thus both \(\lambda_z\) and \(w_z\) are nonzero. Any subsequent exterior row at the same clock before the second distinct proper clock satisfies the identical first relation: the other possible proper taps all have clock \(z\) and cancel on \(x^2-zx\). Therefore \(\lambda\) and \(w\) are unchanged on all such early repeated rows.

Suppose there were a live origin before the second distinct proper exterior clock. The three exact reads \(x,x^2,x^3\) at zero force zero aggregate taps at every earlier nonzero clock, since only \(u,v,z\) are possible. Hence \(\rho_4=0\) there. Also \(\lambda=0\): otherwise the axis-tap line \(\ell\) would have support only at an axis whose clock equals \(z\), since each lone axis clock would have nonzero uncancelled total. But then at the first proper exterior row the only possible contributing nonzero clock would be \(z\) itself, making the first two exact moments impossible. At a live origin \(w(0)\ne0\) by \(P(0)\ne0\). The independent affine multipliers of \(\lambda,\rho_4\) cannot both vanish at 0. This contradiction excludes the exterior origin.

## 3. The second proper exterior row calibrates the two affine factors

Let \(y\ne z\) be the second distinct proper exterior clock. It is live: the clean proper row \(a\) needs four earlier live tap pools, and the terminal cannot be this early because the weighted clean proper row physically precedes it. The degree-three input \(x(x-z)(x-y)\) vanishes at all prior exterior clocks and the pivot. Its exact integral at \(y\) gives
\[
 \lambda_y \bigl[m_3-(z+y)m_2+zy m_1\bigr]
                                =y^3(2z-y)/12 .
\]
The bracket equals \((z/2-y)(m_2-zm_1)\) by the first-row identity, hence \(y\ne z/2\) and
\[
       \lambda_y/\lambda_z=\frac{y^3(2z-y)}{z^3(2y-z)}.
\]
If \(\lambda_y=0\), then \(y=2z\). The original exact degree-four-refund expression on \(x^2(x-z)(x-y)\), whose lower degrees have no exterior defects, gives \(\rho_4(y)=4z^5/15\ne0\) in that case. Thus \(w_y\ne0\) in either case. More explicitly the two actual quartic defects are
\[
\begin{aligned}
 \rho_4(z)&=\lambda_z(m_4-zm_3)+z^5/20,\\
 \rho_4(y)&=\lambda_y[m_4-(z+y)m_3+zy m_2]+y^4(3y-5z)/60 .
\end{aligned}
\]
The actual nonzero heads at \(z,y\) now fix both affine multipliers uniquely; no polar chart at \(y=z/2\) is left out.

## 4. At most five third and four live fourth numerical clocks after calibration

The third distinct exterior proper clock is live and strictly precedes the weighted clean proper row \(a\). Indeed before it there are at most three distinct live clocks, even allowing one additional live origin after the second proper clock, whereas the row \(a\) needs four. The terminal is after \(a\). Let \(r\) be this third proper exterior clock. The actual heads at the first three distinct proper clocks \(z,y,r\) are all nonzero because each is earlier than \(a\) (§1).

Write \(\lambda=wM(c)\), \(\rho_4=wN(c)\) on the live rows for the two calibrated affine factors. Let \(S\) denote the quadratic multiplier of the original fifth primitive discrepancy \(\rho_5=A c^{\odot5}-c^{\odot6}/6\), which is genuinely in \(F_6\). The actual values \(\rho_5/w\) at \(z,y,r\) calibrate \(S\) uniquely by the three nonzero heads.

For a prospective \(t\)-th proper exterior clock \(q\), \(t=3,4\), let \(z_1,\ldots,z_{t-1}\) be the earlier distinct proper exterior clocks, and put
\[
             B_t(X,q)=X(X-q)\prod_{j=1}^{t-1}(X-z_j),\qquad
             J_t(q)=\int_0^q B_t(X,q)\,dX .
\]
All earlier exterior rows and the pivot have zero input, leaving only the literal two-axis tap \(\lambda\ell(B_t)\), where \(\ell(B_t)\) denotes the fixed linear combination of its values at \(u,v\). The original scalar primitive equation therefore gives, for a genuine live pivot, the necessary equation
\[
        L(q)J_t(q)+P(q)D_t(q)=0,\qquad
        D_t=M\ell(B_t)-
          \begin{cases}
             N,&t=3,\\
             S-(q+\sum_{j<t}z_j)N,&t=4 .
          \end{cases}
\]
In the second case the affine coefficient of \(N\) is the actual coefficient of \(X^4\) in the monic degree-five input. All lower primitive defects vanish outside \(U\). This is a cleared necessary equation, so preserves a possible true live pole without making any sufficiency claim there.

The raw degree is at most seven in both cases: \(\ell(B_t)\) is affine, \(D_t\) is at most quadratic, \(P\) has degree five, and \(J_t\) has degree \(t+2\). All the already used \(t-1\) clocks are roots, by applying the very same scalar input at their earlier physical rows. Each such read is legal because the prefix there uses an even smaller set of exterior clocks. The raw polynomial is not identically zero. Otherwise every root of \(P\) that is not a root of \(L\) is a root of \(J_t\). There are at least four such nonzero distinct roots. But for \(\prod_{j<t}(X-z_j)=\sum_\nu V_\nu X^\nu\) the exact expression
\[
                      J_t(q)=-\sum_{\nu=0}^{t-1}
                            \frac{V_\nu q^{\nu+3}}{(\nu+2)(\nu+3)}
\]
is \(q^3\) times a nonzero polynomial of degree \(t-1\le3\). Contradiction. After dividing by the already used proper factors, the degrees are at most five and four, respectively.

The fourth proper exterior clock can come from the weighted clean row \(a\), which is not subject to the live rational-head substitution, and is therefore kept separately. It cannot come from the terminal: before a hypothetical fourth proper terminal clock, the weighted proper row \(a\) would have to reuse one of the three existing proper exterior clocks, whereas it requires at least three earlier distinct proper live clocks other than its own. These finite alternatives are conditional on genuine earlier calibration; no finite count of full tableaux is asserted.

## Replay

Both exact paths check the two normalized primitive formulas, the cancellation of the preceding axis moments and the resulting second-row denominator, as well as the tap-rank budgets and the finite-clock polynomial degree counts. The actual support, chronology and independence arguments are given above. No whole-width or Lean-native claim is made.
