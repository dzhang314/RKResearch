# Three quadratic-seed clocks force two affine adjoint identities on the original tableau

Let a real strictly explicit 25-stage tableau have ordinary rooted order sixteen. Suppose \(f_8=9\), the first reverse seed is zero, \(\dim L_6=7\), and exactly three distinct labels occur on the support of the quadratic seed. Set
\[
  \mathbf y\coloneqq\mathbf1-A\mathbf1,\quad Y\coloneqq\operatorname{diag}(\mathbf y),
  \quad N\coloneqq A^{\mathsf T},\quad
  \mathbf d\coloneqq2N Y\mathbf b-Y^2\mathbf b,\quad
  \mathbf e\coloneqq3N Y^2\mathbf b-Y^3\mathbf b .                              \tag{1}
\]
Order the three labels by their last physical indices \(j_1<j_2<j_3\), and write \(a\coloneqq y_{j_3}\), \(z\coloneqq y_{j_2}\). This is not an order on numerical clocks.

**Theorem.** The original \(L_2\) is exactly \(\operatorname{span}\{\mathbf d,Y\mathbf d\}\). The last quadratic-seed label \(a\) is nonzero. Some \(\rho\in\mathbb R\) satisfies the full stagewise identities
\[
 \begin{split}
   N\mathbf d&=\rho(Y-aI)\mathbf d,\\
   \mathbf e&=a\mathbf d+\bigl(1-3\rho+2\rho z/a\bigr)(Y-aI)\mathbf d .
 \end{split}                                                                     \tag{2}
\]
If \(z=0\), then \(\rho=1/2\). If \(\rho\in\{0,1/2\}\), then zero must be one of the three seed labels; at \(\rho=0\) it must be \(y_{j_1}\). In particular, when none of the three labels is zero the latest seed fibre has an actual direct matrix entry from stage \(j_2\): for some \(i>j_2\) with \(y_i=a,\ d_i\ne0\), \(A_{i,j_2}\ne0\). Every one of its signed transpose reads after \(j_2\) vanishes individually by column, as detailed below. These are restrictions on the three-label case, not its exclusion.

**Why the second flag is exactly the two clock powers.** By the [low-label cyclic theorem](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md), the three-label case automatically has maximal invariant subspace \(U=\operatorname{span}\{\mathbf d,Y\mathbf d,Y^2\mathbf d\}\) of rank three in \(L_4\). Moreover \(L_4=U+\operatorname{span}\{\mathbf h,Y\mathbf h\}\), where the class of \(\mathbf h\) modulo \(U\) has at least seven distinct nonzero clock components. If \(\mathbf u\in L_2\), all of \(\mathbf u,Y\mathbf u,Y^2\mathbf u\) lie in \(L_4\). In the quotient by \(U\), their three polynomial representatives have degree at most one. Evaluating on those seven numerical components shows that an affine polynomial and both its successive clock multiples cannot all be affine unless it is zero. Hence \(L_2\subseteq U\). If \(L_2=U\), the paid outgoing Hermite inequality of the same source implies \(\dim L_3\ge3+\lfloor(2+2)/2\rfloor=5\), above the [original cap](../erk16-width25-eighth-nine-backward-census/README.md) of four. Thus \(\dim L_2=2\); \(\mathbf d,Y\mathbf d\) are independent there, as their support has three labels. In particular \(N\mathbf d\) and the [genuine scalar primitive residual](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean) \(\mathbf e\) are each affine multiples of \(\mathbf d\).

**Determine their coefficients at the last two physical finishes.** Strict backward induction on \(i>j_3\) using \(d_i=0\) proves \((Y\mathbf b)_i=0\) there. At \(j_3\), therefore, \(d_{j_3}=-a^2 b_{j_3}\ne0\) and \(e_{j_3}=a d_{j_3}\). Also \((N\mathbf d)_{j_3}=0\). These evaluations determine (2) up to the slopes \(\rho\) and \(\eta\) of the two affine multiples.

The identity for \(N\mathbf d\) rewrites the original quadratic primitive as
\[
 2N\big(Y\mathbf b+\mathbf d/a\big)-Y\big(Y\mathbf b+\mathbf d/a\big)
                   =[(2\rho-1)/a](Y-aI)\mathbf d .                            \tag{3}
\]
At every \(i>j_2\) the right side is zero. If \(y_i=0\) in that suffix then \(d_i=0\), since its only possible seed label is \(a\ne0\). Hence strict backward induction in (3) gives \(Y\mathbf b=-\mathbf d/a\) on that whole suffix. There \(Y^2\mathbf b=-\mathbf d\) also. At \(j_2\) this implies
\[
 \frac{2(NY\mathbf b)_{j_2}}{d_{j_2}}=-2\rho(z-a)/a,\qquad
 \frac{3(NY^2\mathbf b)_{j_2}}{d_{j_2}}=-3\rho(z-a).                          \tag{4}
\]
Substitution of the first into (1) gives \(z^2b_{j_2}/d_{j_2}=-1-2\rho(z-a)/a\); substitution in the second primitive gives \(e_{j_2}/d_{j_2}=a+(z-a)(1-3\rho+2\rho z/a)\). Since \(z\ne a\), this gives (2), including when \(z=0\). At \(z=0\) the first equality for \(z^2b_{j_2}/d_{j_2}\) separately forces \(\rho=1/2\).

For a physical description of the transpose, let \(\mathbf d_a\) be the restriction of \(\mathbf d\) to label \(a\), extended by zero elsewhere. At or after \(j_2\) only this fibre can contribute to \(N\mathbf d\) by strictness. Equation (2) gives \((N\mathbf d_a)_i=0\) for every \(i>j_2\) and \((N\mathbf d_a)_{j_2}=\rho(z-a)d_{j_2}\). Thus when \(\rho\ne0\) at least one actual coefficient \(A_{i,j_2}\) with \(d_{a,i}\ne0,\ i>j_2\) is nonzero; the individual \(A_{ki}\) in a *vanishing* signed sum are not asserted zero.

**Exclude two degenerate slopes without a zero seed clock.** Assume no nonzero entry of \(\mathbf d\) has label zero. For any \(\mathbf w\) with \(mN\mathbf w=Y\mathbf w\) which vanishes at every zero clock, strict backward induction gives \(\mathbf w=0\). If \(\rho=1/2\), apply this to (3) with \(m=2\). It gives \(Y\mathbf b=-\mathbf d/a\). If \(\rho=0\), (2) gives \(N\mathbf d=0,\ \mathbf e=Y\mathbf d\); hence
\[
                       3N(Y^2\mathbf b+\mathbf d)=Y(Y^2\mathbf b+\mathbf d).
\]
Apply the same induction with \(m=3\) to get \(Y^2\mathbf b=-\mathbf d\). In either case every nonzero original output weight has a reflected clock in the set consisting of zero and the three seed labels. The square of the monic polynomial vanishing on these at-most-four values has degree at most eight and positive integral on \([0,1]\), whereas its weighted sum on the tableau is zero. This contradicts scalar order sixteen without assuming positive individual weights. The conclusions about the locations of a necessary zero clock now follow from \(a\ne0\) and the already established \(z=0\Rightarrow\rho=1/2\).

These are written mathematical consequences of the original flag and primitive theorems, not an end-to-end Lean theorem. The standard-library replay checks the polynomial elimination in (2)–(4) exactly.
