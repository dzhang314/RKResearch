# At high quadratic label count, an offseed extra still permits at most eighteen seed sites

Consider an original real strictly explicit 26-stage order-sixteen Runge–Kutta tableau with \(f_8=10\), zero first reverse seed and original monomial reverse rank \(\dim L_6=6\). Write \(F_j,E_j\) for the actual pure and full spaces in rooted grade size minus one. Let \(n,m\) count the numerical labels and physical coordinates of the original nonzero quadratic seed \(\mathbf d\). If \(n\ge15\) and \(P=E_8^\perp\) has an offseed component, then \(m\le18\). No hypothesis on the literal terminal axis or on separate signed quadratic pools is used.

The [rank-six calculation](../erk16-width26-f8-ten-zero-first-rank-six-clean/README.md) earns a live literal terminal at \(c_t=1,d_t=0\), with \(\mathbf e_t\notin E_7\) by the paid endpoint theorem, and \(P=D_6+\mathbb R\mathbf h\). Here \(D_j=\mathbf d\mathbb R[X]_{\le j-1}(\mathbf c)\), \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\); choose an actual \(\mathbf h\) with nonzero offseed restriction. The signed \(\mathbf d\)-moments through degree thirteen hold, and every \(\mathbf h\) scalar moment through degree eight vanishes, by the actual order budgets. These do not assert separate zero pools at high label count. Set \(k=26-m=z+h\), with \(z,h\) the individually silent and living offseed physical counts.

## 1. Actual fits and three types of offseed coefficient

Each \(\mathbf d\odot F_5\) row belongs to \(P\) and is entirely seed-supported, hence lies in \(D_6\). Thus \(F_5\) has a uniform polynomial seed trace of degree at most five; let \(\mathcal Q\) be its actual trace space and \(q=\dim\mathcal Q\). The ordinary weighted row of any \(F_7\) vector lies in \(P\). Hence on its actual seed trace, writing that fit gives
\[
                    b_i v_i=d_i P_v(c_i)+\alpha_v h_i,
                             \qquad \deg P_v\le5 .
\]
The full row equality also controls the offseed values at individually live sites.

If \(\alpha\) is zero on all \(F_6\), call this the invisible case and set \(\lambda=0\). On a uniform \(F_5\) trace \(Q\), the ordinary seed fit is \(b_i Q(c_i)=d_i P_Q(c_i)\) with degree at most four for \(P_Q\): both \(Q\) and its true one-clock-mark into \(F_6\) have ordinary fits in \(D_6\), and comparison on the actual \(n\ge15\) labels gives the improved degree cap. Any \(F_6\) vector with zero seed trace has support only on silent offseed axes.

Otherwise the [actual offseed localization](../erk16-width26-f8-ten-zero-first-rank-six-offseed-census/README.md#1-visible-ordinary-fits-localize-the-offseed-row-at-a-true-clock) has a part that does not use zero numerical pools: comparing \(b\)-weighted fits on one visible \(F_6\) vector and its true \(C\)-mark into \(F_7\) makes all offseed \(\mathbf h\) entries lie on a single actual clock \(\xi\), at individually live sites, and gives
\[
                           (C-\xi I)\mathbf h
                                      =\mathbf d B(\mathbf c),
                                      \qquad \deg B\le6 .
\]
Moreover the actual ordinary extra coefficient under such a \(C\)-mark is multiplied by \(\xi\), by comparison on the nonzero offseed profile.

* If \(\mathbf h\) restricted to seed is in the restricted \(D_6\) trace, subtract its matching actual \(D_6\) row. This leaves a nonzero purely offseed \(\mathbf h\) on the single clock \(\xi\), with total sum zero. Put \(\lambda=1\). There are at least two individually living offseed sites at \(\xi\). On the seed, the ordinary \(F_5\) fit \(b_i Q(c_i)=d_i P_Q(c_i)\) again has \(\deg P_Q\le4\), by comparison after one actual clock mark, since the new extra row is zero on seed. On the kernel of seed restriction in \(F_6\), the only possible non-silent offseed trace is the one profile \(\alpha h_i/b_i\) at \(\xi\), of zero ordinary block mass.
* Otherwise put \(\lambda=0\). The extra coefficient of an ordinary \(P\)-fit is uniquely determined by its actual seed trace. In particular any seed-zero \(F_6\) vector has zero extra coefficient and vanishes on individually living offseed sites. In this case put \(H_{\rm off}=\sum_{i\ {\rm offseed}}h_i\), supported at \(\xi\). Its sign and vanishing are not assumed.

In all cases the kernel of seed restriction in \(F_6\) (and in \(F_5\)) has rank at most \(z+\lambda\). For \(\lambda=1\) it is carried by silent axes and the one actual live \(\xi\)-contrast; for \(\lambda=0\) only silent axes are needed.

## 2. Two Gram bounds at the actual physical width

Let \(\mathcal U=\mathcal Q+X\mathcal Q+X^2\mathcal Q\). Its elements have degree at most seven and are seed traces of actual grade-at-most-seven columns, by taking the two true marks of original \(F_5\) columns. In the invisible case and the purely offseed extra case, every \(U\in\mathcal U\) has on seed a fit \(b_iU(c_i)=d_iP_U(c_i)\) of degree at most six, by marking the degree-four seed fit. Thus true scalar quadrature gives the positive Gram identity
\[
                   \int_0^1 U(X)^2\,dX
                         =\sum_{i\ {\rm offseed}} b_i U(c_i)^2 .
\]
The omitted \(\mathbf d\)-term has degree at most thirteen. Evaluation on the positive *pooled offseed clocks* is injective. There are at most \(h-\lambda\) such clocks, since with \(\lambda=1\) there are two live offseed sites at the same \(\xi\).

In the visible, seed-independent case, use an actual realizing \(F_7\) vector for \(U\). Its degree-five fit and the actual \(\mathbf h\) moments give instead
\[
                   \int_0^1 U^2
                         =\sum_{i\ {\rm offseed}}b_i U(c_i)^2
                             -\alpha_U H_{\rm off} U(\xi) .       \tag{1}
\]
In fact the omitted signed \(\mathbf d\)-term has degree at most twelve, and \(\sum_{\rm seed}h_iU(c_i)=-H_{\rm off}U(\xi)\) by the true full \(\mathbf h\) moment. On the kernel of evaluation at \(\xi\), (1) proves injectivity at the positive pooled offseed clocks other than \(\xi\), of which there are at most \(h-1\). Allowing the one evaluation gives \(\dim\mathcal U\le h\) in this case as well. Thus always \(\dim\mathcal U\le h-\lambda\). If the visible seed-independent case has \(H_{\rm off}=0\), the stronger \(\dim\mathcal U\le h-1\) holds, because at least two individually live offseed sites are then required at the same \(\xi\), and (1) is the uncorrected Gram identity.

For the second bound, restrict the terminal-zero part of \(E_7^\perp\) to seed and divide there by \(d_i\). Its dimension is at most \(17-f_7\), by the paid endpoint debit, and it contains the seven-dimensional uniform degree-six trace from \(D_7\). It contains the actual \(F_6\) seed trace by \(3+6+7=16\) and its terminal zero (since \(d_t=0\)). On the intersection of that actual trace with the uniform degree-six space, test with the positive integral of \(((1-X)Q(X))^2\). For any actual such \(Q\), the omitted \(\mathbf d\)-term \(P_Q Q(1-X)^2\) in its degree-five ordinary fit has degree at most thirteen, and the possible \(\mathbf h\)-term gives the correction \(-\alpha_Q H_{\rm off}(1-\xi)^2Q(\xi)\) by its full degree-eight moments, just as in (1). In the invisible and purely offseed cases there is no correction on the seed.

This Gram test bounds the compatible uniform subspace by \(h-1-\lambda\). Indeed the actual live terminal at \(1\) is absent from the evaluation test. In the purely offseed extra case there is also a duplicate live offseed clock, so at most \(h-2\) distinct positive offseed clocks other than \(1\), even if the duplicate itself is at \(1\). In the seed-independent visible case with \(\xi\ne1\), restrict additionally to \(Q(\xi)=0\) to remove the correction, losing at most one input dimension but excluding also one more distinct live clock; when \(\xi=1\) the correction already vanishes. Therefore the seed trace of \(F_6\) has rank at most \(10-f_7+(h-1-\lambda)\), by quotienting its containing row space by the seven uniform degree-six directions. Adding its offseed kernel of rank at most \(z+\lambda\) gives the exact bound
\[
                                  f_6+f_7\le k+9 .                \tag{2}
\]

## 3. Seven or fewer offseed sites are impossible

Assume \(k\le7\). If \(q=0\), \(F_5\) is carried by the actual invariant space \(G_0\) consisting of silent offseed axes other than the origin and, when \(\lambda=1\), the single zero-ordinary-mass live contrast at \(\xi\). Its rank is at most \(z+\lambda\le k-1\le6\): the terminal is a live offseed site, and in the \(\lambda=1\) case there are at least two live offseed sites. Every \(G_0\) vector kills ordinary weight separately on each clock block. This guarantees the failed nonzero blocks for the genuine forward gains because ordinary scalar quadrature has at least eight distinct nonzero weight pools, at least seven at nonzero clocks.

If \(F_5\) is invariant, the paid outgoing gain three into \(F_6\) forces \(f_6\ge8,f_7\ge9\), contradicting (2). Otherwise \(f_5=5\) and its first actual clock mark fills \(G_0\) of rank six inside \(F_6\). Its invariant gain into \(F_7\) gives \(f_7\ge9\), so \(f_6\le7\) by (2). But the actual target \(G_0+AG_0+\delta_{\le5}\) has rank at most \(f_6+1\le8\) since \(AF_5\) and the true degree-five discrepancies are in \(F_6\). The gain three requires nine. This excludes \(q=0\).

For \(q>0\) multiplication by \(X\) strictly increases a nonzero finite-dimensional polynomial space (look at maximum degree), so \(\dim\mathcal U\ge q+2\). The two constraints on trace rank and kernel give
\[
                5\le f_5\le z+\lambda+q
                           \le z+\lambda+h-\lambda-2=k-2\le5.
\]
Thus equality holds, \(k=7,f_5=5\), the seed kernel is the full \(z+\lambda\) offseed carrier, and \(\dim\mathcal U=q+2=h-\lambda\). In particular the visible seed-independent case with \(H_{\rm off}=0\) is impossible already, by its stronger Gram bound.

Both successive dimension increases of \(\mathcal Q\) are exactly one. A nonzero polynomial space with one-dimensional increase is of the form
\[
                 \mathcal Q=J\mathbb R[X]_{\le q-1},
                      \qquad \mathcal U=J\mathbb R[X]_{\le q+1}
\]
for one monic \(J\) of degree at most \(6-q\). For completeness, if \(q>1\) the subspace of \(Q\in\mathcal Q\) with \(XQ\in\mathcal Q\) has dimension \(q-1\), and its sum with its first mark must equal \(\mathcal Q\) by maximum-degree growth. Induction gives the asserted form.

In the invisible or purely offseed extra case, equality in the uncorrected Gram bound forces exactly \(h-\lambda=q+2\) numerical offseed live clocks, all with positive ordinary pooled mass; for \(\lambda=1\) the one required duplication already accounts for the single physical debit. Thus the literal terminal clock is among the surviving positive nodes.

In the other remaining case, the seed-independent visible fit has \(H_{\rm off}\ne0\). Equality in the rank bound for (1) forces evaluation at \(\xi\) nonzero on \(\mathcal U\) and exactly \(h-1\) distinct positive offseed clocks outside \(\xi\). There is just one individually live offseed site at \(\xi\). In particular \(J(\xi)\ne0\). For actual realizing \(F_5\) traces \(JX^j\), \(0\le j\le q-1\), uniqueness of the extra coefficient from the seed and the original clock mark show that their coefficients are \(\alpha_0\xi^j\), where \(\alpha_0\) is that of \(J\). Choose the last two realizing traces \(JX^q,JX^{q+1}\) as actual one- and two-clock marks of a realization of \(JX^{q-1}\), still in \(F_7\). Their coefficients are also \(\alpha_0\xi^j\). Hence for all \(U\in\mathcal U\), \(\alpha_U=\alpha_0U(\xi)/J(\xi)\). The correction in (1) replaces just the offseed weight at \(\xi\) by the effective weight \(b_\xi-\alpha_0H_{\rm off}/J(\xi)\). The evaluation map from \(\mathcal U\) to the \(h=q+2\) distinct offseed clocks is injective by (1), therefore onto. Testing in (1) a vector whose evaluation is supported only at \(\xi\) proves its effective weight positive. Again all actual living offseed clocks occur in this grid, including the literal terminal at \(1\).

In all cases let \(H\) be the monic hull of these \(q+2\) distinct offseed clocks. Polarization of the exact Gram identity on \(\mathcal U=J\mathbb R[X]_{\le q+1}\) yields exact quadrature for the weight \(J^2\) through degree \(2q+2\), with positive ordinary or effective masses as just described. This is a right Radau grid: \(H/(X-1)\) is orthogonal to all degree-at-most-\(q\) polynomials for the weight \((1-X)J^2\), by the quadrature identity for products with \(H\). Its \(q+1\) roots are all strictly internal to \((0,1)\). Otherwise its true internal sign-changing root product of lower degree gives a nonzero integral of constant sign, contradicting orthogonality. Thus the literal origin cannot be live offseed; it cannot be silent offseed either, since the full kernel of rank \(z+\lambda\) uses every silent offseed axis. It is onseed and, by the actual anchor on the pure \(F_5\) trace \(J\), we have \(J(0)=0\).

Set \(S=JH/[X(X-1)]\), a nonzero polynomial of degree at most six. The integral of \(J H S=X(X-1)S^2\) is strictly negative. We show its actual quadrature is zero.

In the invisible and purely offseed corrections case, the seed fits for \(JX^j\), \(0\le j\le q-1\), satisfy \(P_j=X^jP_0\) by equality at all seed labels. These degree-at-most-four fits thus give \(\deg P_0\le5-q\). On seed the contribution to the scalar quadrature of \(J H S\) is the \(\mathbf d\)-moment of \(P_0 H S\), of degree at most \(5-q+(q+2)+6=13\), hence zero. All offseed contributions vanish by \(H\).

In the remaining visible seed-independent case, write \(P_j\) for the true degree-at-most-five fit of the same actual marks \(JX^j\) through \(j=q+1\) justified above. Put
\[
                                 R(X)=(X-\xi)P_0(X)+\alpha_0B(X).
\]
Multiplying the actual seed fits by \(X-\xi\), using \((C-\xi I)\mathbf h=\mathbf d B(\mathbf c)\), gives the exact polynomial identity
\[
                         X^jR(X)=(X-\xi)P_j(X)+\alpha_0\xi^j B(X).
\]
Both sides agree at all actual seed clocks; their comparison degrees are at most thirteen and \(n\ge15\). At \(j=q+1\) the right side has degree at most six, so \(\deg R\le5-q\). Since \(\xi\) is an actual offseed node, factor \(H=(X-\xi)H_*\). The seed contribution to the scalar quadrature of \(J H S\) is now the \(\mathbf d\)-moment of \(R H_* S\), of degree at most \(5-q+(q+1)+6=12\). It is zero, as are all offseed terms. The ordinary order budget for \(J H S\) is paid in both cases (degree at most fourteen). Both contradict its strict negative integral.

Thus every offseed-extra high-label case has \(k\ge8\), or \(m\le18\). This does not cover a seed-supported annihilator at high label count, nor reverse rank seven, nor any new unconditional stage bound.
