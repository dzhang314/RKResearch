# The moving zero ordinary-fit remainder has an early silent prefix and a first-receiver cubic gate

Work in the real [mixed fifteen-seed zero ordinary-fit remainder](../erk16-real-rank-seven-fifteen-mixed-zero-ordinary-fit-conic/README.md) with four living offseed sites, literal outside silent origin, and genuinely moving clock hull. We retain all original width-26, order-16 and actual pure/reverse flag hypotheses of that result. Write \(\xi=c_p\) for the common support clock of the two silent sites \(t_1<t\), the living offseed site \(p\), and the one seeded support. In particular \(t<p\). Write \(a,b\) for the **forward clocks** of the first and second proper living offseed sites \(i_a,i_b\); these clocks are distinct from each other and from \(\xi,0,1\). The original zero-fit theorem earns \(t<i_a<i_b<p\), at least six seed sites after \(i_b\), and exactly five ordinary-active original seeds, all later than \(i_b\): three before \(p\), two after it. Their five distinct clocks are precisely the roots of the genuine monic quintic fifth seed-trace generator \(J\).

We prove:

* All seven silent offseed sites occur before \(i_a\). The four nonorigin outside silent sites and \(t_1\) all occur before the third original seed.
* At least three original seeds precede \(i_a\), at least four precede \(i_b\). Thus, in original one-based physical numbering, \(11\le i_a\le17\), \(13\le i_b\le18\).
* If exactly three original seeds precede \(i_a\), their three numerical clocks are the roots of a single explicitly specified normalized monic cubic for each moving hull and proper-root orientation. At least one new original seed must intervene between \(i_a\) and \(i_b\). No assertion is made that this cubic's clocks are real or that any resulting tableau exists.

These are original physical constraints, not an exclusion of the remaining mixed moving chart or an improved unrestricted lower bound.

## 1. A genuine pure-axis pruning rule

Use the [actual early pure flag](../erk16-real-rank-seven-high-offseed-fifteen-four-live-silent-origin-seven-late-excluded/README.md#1-the-actual-early-pure-flag-and-the-first-supported-silent-site). On the four-live literal outside-silent branch, the fifth seed-zero kernel \(K_5\) is precisely the span of the four nonorigin outside silent axes. The actual \(K_6=K_7\) consists of those four axes and one direction \(\mathbf g\) supported on \(t_1,t\), with both its entries nonzero. The trace of the actual \(F_6\) on all fifteen original distinct seeds is \(J\mathbb R[X]_{\le1}\). All original living offseed values of \(F_j\), \(j\le7\), vanish. Also the actual seed trace of \(A\mathbf g\) is \(J\) times a genuine quadratic, and before \(t_1\) there can be at most two original nonroot seed clocks.

Suppose some outside nonorigin silent axis \(\mathbf e_j\in K_5\) is physically later than \(t_1\) and also later than at least two original nonroot seed sites. Here nonroot means \(J(c_i)\ne0\), whether or not a numerical clock is shared with a nonseed site. Its actual \(A\)-image belongs to \(F_6\), and so its trace on the original seeds has the form \(J(X)L(X)\), \(\deg L\le1\). At the two earlier distinct nonroot seeds, strictness gives zero in the original \(A\)-column. Hence \(L=0\). Therefore \(A\mathbf e_j\) belongs to the literal seed-zero kernel \(K_6\). Its actual entry at \(t_1\) is zero, and the unique extra direction \(\mathbf g\) has nonzero entry there, while all four axes have zero entry there. Consequently \(A\mathbf e_j\) is supported only on the four outside silent axes.

Every physically later outside silent axis also satisfies the same threshold (the two nonroot predecessors and \(t_1\) remain earlier). Deleting simultaneously the whole set of these axes changes no entry of \(A\) from a deleted column into a retained row, by the just-proved support and strictness. The ordinary weights of the deleted sites are zero. As in the [literal tail deletion](../erk16-real-rank-seven-fifteen-mixed-literal-tail-and-corrected-reverse-band/README.md#1-literal-deletion-of-later-silent-offseed-rows), restriction therefore intertwines \(A\) and all pointwise products on the retained stages. Induction on rooted trees proves that every original rooted order condition is preserved. A nonempty deletion contradicts the [real stage floor of 26](../erk16-real-stage-floor26/README.md). Thus every outside nonorigin silent site is earlier than \(t_1\) or earlier than the second nonroot seed. In particular no such stage can follow the third nonroot seed: \(A\mathbf g\) has nonzero quadratic trace relative to \(J\), so by strictness at most two nonroot seeds can precede \(t_1\).

This pruning rule uses the actual \(K_5,K_6\) axes and genuine trace; it is not a dimension-only deletion and does not require the ordinary fit \(P_0\) to vanish. The following applications do require the moving zero-fit branch.

## 2. The first living row requires at least three seed predecessors

The original first proper living stage \(i_a\) is also the first physical nonzero ordinary weight by the zero-fit theorem. Before it the only possible input clocks are those of the original silent offseed sites and the earlier seeds. The actual fourth/fifth pure flag shows that \(A\mathbf e_j\in F_6\) vanishes at \(i_a\) for each of the four outside nonorigin silent axes. Therefore those axes have individually zero taps into this original row. Every supported silent donor has the same numerical clock \(\xi\), and the literal origin has clock zero.

The true \(F_7\) is quiet at \(i_a\). In particular its rooted scalar primitive discrepancies give
\[
              \sum_{j<i_a}a_{i_a,j}c_j^m=\frac{a^{m+1}}{m+1}
                              \qquad (0\le m\le6).
\]
These are the original row equations, not a new quadrature assumption on a shortened tableau. Dividing the weights by \(a\ne0\) and the clocks by \(a\), they are an exact quadrature through degree six on \([0,1]\). Its possible numerical input locations lie in zero, \(\theta=\xi/a\ne0\), and the normalized clocks of the \(k\) preceding original seeds; allowing a zero-weight location only makes the following mask arguments weaker.

If there are at most three distinct possible numerical locations, their hull squared has degree at most six. It has zero quadrature and strictly positive integral, impossible. In particular \(k\ge2\).

If there are exactly four distinct possible locations, including zero and \(\theta\), let \(R_3\) be the monic cubic whose zeros are the three nonzero locations. The true degree-six quadrature implies
\[
                      \int_0^1 X R_3(X)Q(X)\,dX=0
                               \qquad (\deg Q\le2).
\]
Positive definiteness for the weight \(X\) gives a unique such monic polynomial, and the exact rational integration in the replay verifies
\[
              R_3(X)=(35X^3-60X^2+30X-4)/35 .
\]
Consequently every such four-location case forces
\[
                     35\xi^3-60\xi^2a+30\xi a^2-4a^3=0. \tag{1}
\]
The attached exact computation excludes (1) in all 50 possible first-proper root selections in the modular conic fields, with the characteristic-zero transfer detailed in Section 4. Thus at least five distinct possible input locations are required, in particular \(k\ge3\).

By the zero ordinary-fit theorem every root of \(J\) is realized at one of the five later ordinary-active original seed sites. The original fifteen seed clocks are all distinct. Hence the first three actual seed rows, which precede \(i_a\), are nonroots. By Section 1, all four outside nonorigin silent sites occur before the third seed, and so does \(t_1\). The other supported silent site \(t\) precedes \(i_a\) by the zero-fit chronology. With the literal first site, this accounts for all seven original silent offseed coordinates.

## 3. The exact cubic at three earlier seeds, and the second living row

Assume \(k=3\) at \(i_a\). All five possible nominal locations \(0,\theta,r_1/a,r_2/a,r_3/a\) must be distinct by Section 2, where \(r_j\) are the three original earlier seed clocks. Put
\[
 R(X)=\prod_{j=1}^3(X-r_j/a),\qquad J_a(X)=a^{-5}J(aX),\qquad
 L_j=\int_0^1 (X-\theta)X^j\,dX .
\]
In particular \(R(0)\ne0\), \(\theta\ne0\), and \(J_a(0)\ne0\) by the genuinely moving hull.

The first two necessary linear equations on the monic cubic \(R\) are
\[
 \int_0^1 X(X-\theta)R(X)\,dX=0,\qquad
 \int_0^1 X^2(X-\theta)R(X)\,dX=0. \tag{2}
\]
They are the original degree-five and degree-six quadrature of the actual full nominal hull.

Choose an actual fifth pure lift \(\mathbf w\in F_5\) of the seed trace \(J\). By \(A\mathbf w\in F_6\) and \(AC\mathbf w\in F_7\), the original \(A(C-\xi I)\mathbf w\) entry at \(i_a\) is zero. The supported silent inputs are all masked by \(C-\xi I\). The four other nonorigin silent sites have zero taps at this row, the original pure value at the literal origin is zero, and all earlier seed values of \(\mathbf w\) are \(J(c_i)\). No earlier living site is present. Thus
\[
                     \sum_{j=1}^3 a_{i_a,i_j}(r_j-\xi)J(r_j)=0.
\]
Compare this with the original scalar quadrature of \((X-\xi)J(X)\) of degree six. All terms except the actual tap at the literal origin cancel, giving
\[
                           -\xi J(0)a_{i_a,1}
                                     =\int_0^a (X-\xi)J(X)\,dX .
\]
The same origin weight of the normalized five-location row quadrature can be computed by the degree-four cardinal polynomial \((X-\theta)R(X)/(-\theta R(0))\). Equating the two exact expressions for \(a_{i_a,1}/a\) gives the third linear equation on \(R\):
\[
 J_a(0)\int_0^1 (X-\theta)R(X)\,dX
       =R(0)\int_0^1 (X-\theta)J_a(X)\,dX . \tag{3}
\]
This denominator clearing uses the distinct actual nominal locations already earned. It is valid also if the origin weight itself vanishes.

Explicitly writing \(R=X^3+\sum_{j=0}^2 R_jX^j\), let \(I_J=\int_0^1 (X-\theta)J_a\). Equations (2) and (3) are
\[
 \begin{pmatrix}
  L_1&L_2&L_3\\
  L_2&L_3&L_4\\
  J_a(0)L_0-I_J&J_a(0)L_1&J_a(0)L_2
 \end{pmatrix}
 \begin{pmatrix}R_0\\R_1\\R_2\end{pmatrix}
 =\begin{pmatrix}-L_4\\-L_5\\-J_a(0)L_3\end{pmatrix}. \tag{4}
\]
All 200 possible oriented pairs of proper clocks in the exact conic fields have a nonzero determinant. Therefore any original characteristic-zero solution has a uniquely determined cubic at fixed hull and proper-root orientation.

If no additional original seed intervenes before the second living stage \(i_b\), all its possible numerical donors, divided by \(a\), lie in \(0,\theta,1\) and the three roots of \(R\). This is because its original taps into the four outside nonorigin silent axes vanish for the same genuine \(F_6\) reason; the supported silent pair has clock \(\theta\), the first living stage has normalized clock one, and its seed predecessors are the same three original sites. The second actual row is also quiet in \(F_7\). Its true degree-six scalar rule, rescaled by the nonzero \(a\), requires
\[
                         \int_0^{b/a} X(X-\theta)(X-1)R(X)\,dX=0. \tag{5}
\]
The displayed polynomial vanishes at all possible original donor locations, including if the first live clock shares a numerical seed label. No distinction of those two physical donors is needed in this mask. The 200 exact second-row masks in the replay are all nonzero. Hence (5) is impossible: when \(k=3\), at least one additional original seed precedes \(i_b\).

In particular if \(\ell\) original seeds precede \(i_b\), then \(\ell\ge4\) (also immediate if \(k\ge4\)). The earlier zero-fit right stop gives \(\ell\le9\) because six of the fifteen original seeds are later. Since all seven silent offseed stages are before \(i_a\), and \(i_a,i_b\) precede any active seed, the original indices are \(i_a=8+k,\ i_b=9+\ell\). This yields the asserted numerical ranges. The [literal final-five theorem](../erk16-real-rank-seven-fifteen-mixed-literal-tail-and-corrected-reverse-band/README.md) has already pinned \(p=22\) and the indices after it. We make no claim to exclude any of the remaining \(k,\ell\) cases with \(3\le k\le\ell\le9\) and \(\ell\ge4\).

## 4. Exact residue coverage and denominator guards

The original moving zero-fit theorem supplies the symmetric conic norm of degree at most 84 for the monic proper-root pencil \(G_\eta=K_8+\eta K_7\), where the \(K_j\) are the \(1-X\)-weighted monic polynomials on \([0,1]\). Its leading coefficient reduces to 3335 modulo 4001, as reverified by 85 distinct squarefree specializations in the attached script. The degree cap is the original complex growth bound (seven bounded roots, one growing linearly); therefore the reduction has full characteristic-zero degree. Its coefficient denominators are units at 4001. Every original conic parameter is integral over this localized ring because the leading coefficient is a unit, and every proper root is integral because \(G_\eta\) is monic.

In each of the ten irreducible parameter residue fields of degrees \(1,1,2,4,4,5,5,6,27,29\), the replay constructs a complete finite splitting extension, verifies simple proper roots away from zero and one, and recovers the unique conic triple of reflected roots \((u,x,z)\) with \(x,z\) unordered. Here \(u=1-\xi\) and \(x,z\) are the last two active original seed reflected clocks. These identifications are forced by the original conic proof; no choice of orientation is suppressed. The five other proper roots are the possibilities for the first proper outside clock \(1-a\) and second proper outside clock \(1-b\). There are five choices of the first and four choices of the second, after which \(J\) consists of the other three proper roots together with the two conic partners, all reflected back to forward clocks. Every characteristic-zero possibility reduces to one such assignment. Frobenius conjugacy covers all roots of each irreducible residue parameter, so checking one representative splitting field per factor exhausts them.

All 50 values of (1) are nonzero, all 200 determinants in (4) are nonzero, and all 200 values in (5), computed using the unique modular solution of (4), are nonzero. The rational monic scaled \(J_a\), coefficients \(\theta\), and \(b/a\) are integral at the selected primes: \(a\) is nonzero in every tested residue, and the original moving hull is nonzero at zero and one in every residue field. All fixed integral denominators in (2)--(5) are units at 4001. The determinant check makes the original Cramer's-rule coefficients of the necessarily unique \(R\) integral at that prime, with reduction exactly the computed cubic. This holds even if the three original seed clocks were not initially known to be algebraic: equality with the unique Cramer's-rule polynomial forces its coefficients to lie in the field generated by the algebraic hull. Thus no violation of any of the stated exclusions could disappear on reduction. The replay also verifies that each computed cubic is squarefree and coprime to \(X(X-\theta)J_a\); these are additional exact arithmetic guards, not assertions of real feasibility.

This is a written proof with independently replayable exact arithmetic, not a standalone Lean theorem.
