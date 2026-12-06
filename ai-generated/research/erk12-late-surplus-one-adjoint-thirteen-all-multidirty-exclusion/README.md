# The whole thirteen-abscissa multidirty chart is impossible

**Theorem.** In the real neutral aligned, full-spread late-surplus nineteen-stage order-twelve chart with one adjoint escape of length one and a single-clock second adjoint, if there are thirteen distinct numerical abscissae then the quadratic stage defect is confined to **one** abscissa. No minimal-donor assumption is needed. This also proves a degree-six commutator identity on the original tableau throughout the multidirty branch, regardless of the number of abscissae. Fourteen-abscissa multidirty and all fifteen-abscissa cases were excluded previously; no unrestricted stage bound changes. Real ERK12 remains 19–20.

## An input on which the degree-six commutator vanishes identically

Use the normalization and [two-clean-amplitude theorem](../erk12-late-surplus-one-adjoint-two-clean-tall-amplitudes/README.md). The first four distinct dirty abscissae are \(x,y,1,t\); the first two distinct nonzero clean abscissae are \(1,t\), both already clean before the fifth distinct dirty abscissa \(v\). Here \(x,y,1,t,v\) are pairwise distinct, \(x,t\ne0\), and \(d_i=\lambda P(c_i)\) on every dirty stage, with
\[
 P(X)\coloneqq1-3X/t+(4/t-2)X^2.
\]
At thirteen abscissae prior work gives five or six dirty labels if there is more than one, exactly two mixed fibres (at \(1,t\)), both nonfixed, and **every sixth-grade feature is constant at each fixed (abscissa,status) pair**. All seven fixed Lobatto abscissae are individually truthful through grade six. This also rules out \(y=0\) at thirteen abscissae: the origin's clean stage and a dirty zero would be a third mixed fibre. The commutator itself does not need this last exclusion, the status constancy, or thirteen abscissae.

Put \(k(X)\coloneqq X(X-1)(X-1/2)\). The [cubic-model inlet](../erk12-late-surplus-one-adjoint-fourth-dirty-clock/README.md#a-true-input-whose-primitive-has-only-two-zeros), divided by its nonzero leading constant \(\kappa\), is an actual vector \(\mathbf s\) whose model is \(k\). On dirty stages its value is \((X-x)(X-y)(X-1)/\kappa\); on clean stages it is \(k(X)\). Define
\[
     \mathbf S\coloneqq(C-tI)\mathbf s,\qquad
     H(X)\coloneqq\int_0^X(u-t)k(u)\,du,\qquad
     \mathbf r\coloneqq(CA-AC-A^2)\mathbf S .                        \tag{1}
\]
The actual \(\mathbf S\) is zero on all seven initial statuses: clean \(0,1,t\) and dirty \(x,y,1,t\). Its value on dirty \(v\) is nonzero. It has grade at most four and nominal polynomial \(H'\). Integration by parts, \(XH(X)=\int_0^X uH'(u)\,du+\int_0^XH(u)\,du\), puts \(\mathbf r\) in \(F_6\). Every representative of the first seven statuses, up to and including the first dirty \(v\), has only those seven statuses as predecessors (a missing status is harmless). Thus \(\mathbf S,C\mathbf S,A\mathbf S\) all vanish on the predecessors and \(A\mathbf S\) vanishes on the target itself. In particular \(\mathbf r\) vanishes at the first representatives of **five** distinct dirty labels and **two** distinct nonzero clean labels.

The projection of \(F_6\) onto those seven coordinates is injective. Its five dirty polynomial columns \(\mathbf d\mathcal P_4(C)\) are invertible on the five dirty labels by Vandermonde, and its remaining two columns \(\mathbf h,C\mathbf h\) have a nonsingular minor on the two clean rows by the preceding amplitude theorem. Hence we have the genuine all-stage identity
\[
                            (CA-AC-A^2)\mathbf S=0.                   \tag{2}
\]

## The next new status must be a sixth dirty label

Return now to thirteen abscissae. On each of the eight statuses seen through the first dirty \(v\), the vector \(A\mathbf S\) is zero. This was shown at their first occurrences; it extends to every repeat by the local status constancy, since \(A\mathbf S\) has grade at most five. Take the first subsequent new status. It exists, since there are other positive fixed abscissae. Among its predecessors \(\mathbf S\) is nonzero only at dirty \(v\); in particular \(AC\mathbf S=vA\mathbf S\) at the target and \(A^2\mathbf S=0\) there. By (2),
\[
                      (c_i-v)(A\mathbf S)_i=0 .
\]
A clean \(v\) would be a third mixed fibre, and a dirty \(v\) is not new. Therefore \(c_i\ne v\), so the pooled transfer on dirty \(v\) is zero, because its \(\mathbf S\)-value is constant and nonzero.

The [degree-six square primitive](../erk12-late-surplus-one-adjoint-two-clean-tall-amplitudes/README.md#an-input-with-a-sixth-degree-nonnegative-primitive) is the primitive of a true input zero on all seven original statuses, with exact value \(J(c_i)=c_i^2(c_i-1)^2(c_i-t)^2\) at a clean target after extension. At the present target its only possibly nonzero predecessor contribution would be from dirty \(v\), whose pooled transfer is zero. No new clean target is possible because \(J\) is nonzero off \(0,1,t\). Thus the new status is a sixth dirty abscissa \(u\ne v\), and \((A\mathbf S)_i=0\) at its first occurrence too. This excludes the five-dirty case and puts **all six exterior numerical abscissae, and all their eight statuses**, before any positive fixed stage. Six is the maximum: all dirty labels are nonfixed, and there are exactly six nonfixed labels. In particular \(A\mathbf S=0\) on all exterior stages by status constancy.

For completeness, the incoming square identity also fixes the relation between \(u\) and \(v\); it is not needed for the remaining contradiction. The polynomial \(J-PQ_4\), with \(Q_4\) the cubic-or-quartic fit (degree at most four) from the \(F_6\) square identity, vanishes at all six dirty labels; on the first five its input extension is zero by chronology, and at \(u\) the preceding zero transfer gives the same. The double factors at 1 and \(t\) give \(Q_4=(X-1)(X-t)L_2\) for a quadratic-or-lower \(L_2\). Let \(L_1\) be the previous affine fit with \(X^2(X-1)-P L_1=g(X-x)(X-y)(X-t)\), \(g\ne0\). Then \(L_2-(X-t)L_1\) vanishes at \(x,y\). Its value determined at \(v\) gives \((u-t)^2/P(u)=(v-t)^2/P(v)\), including all admitted real roots.

## Two fixed-stage integrals cannot agree on the actual Lobatto abscissae

At any fixed stage \(A\mathbf S=H(c_i)\) by truth through grade five, while at every exterior stage \(A\mathbf S=0\). There is a second actual grade-five input sharing this support property:
\[
 \mathbf w\coloneqq C(C-I)(C-tI)\big(P(\mathbf c)-\mathbf d/\lambda\big),
 \qquad W(X)\coloneqq X(X-1)(X-t)P(X).
\]
It vanishes on dirty stages, on the only two nonfixed clean abscissae \(1,t\), and at the origin. All fixed stages are clean, so its fixed values are exactly \(W(c_i)\). Define \(I(X)\coloneqq\int_0^XH(z)\,dz,\ J_W(X)\coloneqq\int_0^XW(z)\,dz\). On any fixed row their true extensions are \(I(c_i),J_W(c_i)\) by grade-six truth. At the first distinct positive fixed label \(Y\) in forward physical order, the only possible preceding fixed label is zero (the word positive refers here to the original unscaled Lobatto abscissa). At the next distinct positive fixed label \(Z\), the only nonzero contribution can be from \(Y\), with the same pooled coefficient in both equations. Both functions vanish at the origin. It follows that
\[
  I(Y)=J_W(Y)=0,\qquad I(Z)W(Y)-J_W(Z)H(Y)=0.                       \tag{3}
\]
This is necessary even if one of the weighted contributions vanishes, and no individual RK coefficient is assumed positive. Here \(Y,Z\) are in units of the original first nonzero clean abscissa.

The first equation determines
\[
       t=\frac{Y(4Y^2-9Y+5)}{6Y^2-15Y+10}.
\]
Its denominator is strictly positive on the reals. Removing \(Y=0\) and the strictly positive factor \(2Y^2-6Y+5\) from the exact resultant for the first two equations of (3) leaves
\[
                 48Y^5-324Y^4+890Y^3-1245Y^2+880Y-250=0.             \tag{4}
\]
It has one real root, in \((1.95,1.96)\); the exclusion below actually tests every root algebraically. Substitute the rational value of \(t\) and \(Z=rY\) into the cross-product in (3). Its denominator is coprime to (4), as are the scale and \(t=0,1\) boundary factors. The resultant of its numerator and (4) is a nonzero constant times \(r^{10}(r-1)^{10}\) times a polynomial of degree ten.

But \(r=Z/Y\) is the ratio of two *different* positive unscaled Lobatto nodes. Compute all such ratios algebraically using \(\operatorname{Res}_X[D(X),D(rX)]\), with \(D(X)=(X-1)(132X^5-330X^4+300X^3-120X^2+20X-1)\). Its squarefree part with \(r-1\) removed has degree thirty. Its gcd with the entire preceding resultant is **one** over the rationals. Thus no two fixed labels satisfy (3). The proof is a characteristic-zero argument and an exact symbolic replay, not a numerical search or a Lean certificate.

This completes the thirteen-abscissa multidirty exclusion, including configurations with more than four recipients at every donor. It leaves the solitary quadratic-defect case at thirteen or fourteen abscissae and the smaller-clock charts open; the unrestricted real ERK12 interval remains 19–20.
