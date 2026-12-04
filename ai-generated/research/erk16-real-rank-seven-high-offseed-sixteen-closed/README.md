# No high offseed extra survives at sixteen original seeds

Over the reals, take an original strictly explicit width-26 order-16 tableau with \(f_8=10\), zero first reflected seed, and actual \(\dim L_6=7\). Suppose its original quadratic reverse seed has sixteen physical sites on at least fifteen numerical labels. Then \(P=E_8^\perp=L_6\) cannot have an offseed part. Together with the [high seed-supported exclusion](../erk16-real-rank-seven-high-seed-supported-closed/README.md), this closes the sixteen-site high-label portion of the original rank-seven zero-first chart. Fifteen seed sites, low labels, other ranks, and the unrestricted real stage minimum are not settled here.

## 1. Scope of the last remaining support

The [saturated support count](../erk16-real-rank-seven-high-offseed-saturated-support-excluded/README.md) bounds the allowed living supports. The all-silent [divided](../erk16-real-rank-seven-high-offseed-divided-all-silent-excluded/README.md) and [localized](../erk16-real-rank-seven-high-offseed-localized-all-silent-excluded/README.md) cases, the [two-live chart](../erk16-real-rank-seven-high-offseed-sixteen-two-live-excluded/README.md), the [purely offseed localized chart](../erk16-real-rank-seven-high-offseed-sixteen-pure-silent-origin-excluded/README.md), and the [single live with no supported silence](../erk16-real-rank-seven-high-offseed-sixteen-one-live-no-silent-excluded/README.md) are already excluded. Hence only a mixed localized or divided extra with exactly one original living offseed support \(p\) and some original silent support remains.

The [one-live rank-one and septic reduction](../erk16-real-rank-seven-high-offseed-sixteen-one-live-silent-septic-residue/README.md) applies here. All original \(F_7\) fits are invisible among the living offseed sites. The sixteen original seed clocks are distinct and their quadratic signed moments vanish through degree fourteen. There are \(h=4\) or \(5\) originally living offseed sites, and the actual common fifth/sixth/seventh seed-zero kernel \(K\) has rank four. The genuine fifth seed trace is the line spanned by a monic quintic \(J\). The [original dormant-clock test](../erk16-real-rank-seven-high-offseed-sixteen-one-live-silent-septic-chronology/README.md#1-the-raw-scalar-rule-and-the-dormant-case) gives \(J(\xi)\ne0\), where \(\xi\) is the numerical forward clock of the extra's offseed support.

The \(\mathbf h\) in this argument is the **original corrected extra at its first reverse surplus**, not a projected row from any later correction. In both mixed localization and division it belongs to \(L_\tau\) with \(2\le\tau\le4\), by the [original early reverse classification](../erk16-real-rank-seven-four-to-fourteen-labels-excluded/README.md#1-the-early-surplus-gives-one-of-three-exact-bands). Thus
\[
                         \mathbf h\in L_\tau\subset E_{14-\tau}^\perp
                                                \subset E_{10}^\perp .
\]
The fifth-rank and sixth square/septic ingress use this same original \(\mathbf h\) and do not replace it. We pair products only of actual **fifth-grade** vectors, even though we used the sixth and seventh ranks to isolate the chart. The true vector products and scalar polynomials used below all have grade at most ten.

## 2. Two nonisotropic orthogonal vectors leave too little room

Let \(T\) be the set of original supported silent sites and \(\ell=\#T\ge1\). Write \(H_{\rm off}=h_p+\sum_{i\in T}h_i\) for the signed offseed total. It is nonzero in both cases.

* In mixed localization there is exactly one original seeded support site at \(\xi\), since the sixteen original seed clocks are distinct. Its coefficient is nonzero, and \(\sum_i h_i=0\), so \(H_{\rm off}\) is minus that coefficient.
* In the divided case choose the normalization \(\mathbf d=(C-\xi I)\mathbf h\). If the original reverse classification is written with \(Y-\xi_{\mathrm{rev}}I\), then \(\xi=1-\xi_{\mathrm{rev}}\) and the corrected divided row is multiplied by \(-1\) to obtain this forward normalization. It is still in the same \(L_\tau\). Let \(D_{\rm seed}(X)=\prod_{\rm original\ seed\ i}(X-c_i)\). The original degree-fourteen moment condition and distinctness give \(d_i=\kappa/D_{\rm seed}'(c_i)\) on the seeds with \(\kappa\ne0\). Since \(\xi\) is outside the seed clocks, the normalized seed contribution is
\[
          \sum_{\rm seed\ i} h_i
             =\kappa\sum_i\frac{1}{(c_i-\xi)D_{\rm seed}'(c_i)}
             =-\frac{\kappa}{D_{\rm seed}(\xi)} .
\]
The sign follows by evaluating the Lagrange identity for the constant \(1\) at \(\xi\) and dividing by \(D_{\rm seed}(\xi)\). Thus \(H_{\rm off}=\kappa/D_{\rm seed}(\xi)\ne0\) with this orientation. Any other nonzero overall orientation leaves nonvanishing intact.

On \(\mathbb R^T\) consider the nondegenerate real symmetric bilinear form
\[
                              B(x,y)=\sum_{i\in T}h_i x_i y_i .
\]
Take a genuine \(F_5\) lift \(\mathbf w\) of \(J\) and put \(x=\mathbf w|_T/J(\xi)\). Let \(\mathbf 1_T\) be the all-ones vector on this coordinate set and \(U\) the projection of the original \(K\) onto \(T\). The original living value \(w_p\) is zero by fifth invisibility. The seeded parts of \(\mathbf h^{\mathsf T}\mathbf w\) and \(\mathbf h^{\mathsf T}\mathbf w^{\odot2}\) are respectively \(-H_{\rm off}J(\xi)\) and \(-H_{\rm off}J(\xi)^2\): \(J(\mathbf c)\) and \(J(\mathbf c)^{\odot2}\) are genuine scalar polynomials of grades at most five and ten, and the entire offseed support has one clock. Thus those actual fifth and tenth grade pairings give
\[
                       B(x,\mathbf 1_T)=B(x,x)=H_{\rm off}.
\]
For \(\mathbf v,\mathbf v'\in K\subset F_5\), each is seed-zero and all their living offseed values vanish. The genuine \(\mathbf h\) pairings with \(\mathbf v,\ \mathbf w\odot\mathbf v,\ \mathbf v\odot\mathbf v'\) give \(U\perp\mathbf 1_T,\ U\perp x\), and \(B|_{U\times U}=0\). All these products are in the original \(E_{10}\), with no sixth-by-fifth or septic square used.

Now \(x\) and \(x-\mathbf 1_T\) are orthogonal and have nonzero squared norms \(H_{\rm off}\) and \(-h_p\), respectively. Hence they span a nondegenerate plane and \(\ell\ge2\). The form is nondegenerate on their orthogonal complement of dimension \(\ell-2\). Since \(U\) is totally isotropic inside that complement, \(U\subseteq U^\perp\) there and
\[
                              \dim U\le\left\lfloor\frac{\ell-2}{2}\right\rfloor .
\]
On the other hand \(\dim K=4\) and its projection kernel sits in the \(10-h-\ell\) unsupported silent axes. Thus \(\dim U\ge \ell-1\) when \(h=5\), a contradiction, and \(\dim U\ge\ell-2\) when \(h=4\). In the latter case the two inequalities force \(\ell=2\) and \(U=0\). Since there are six original silent sites, \(K\) is precisely the span of the other four, unsupported silent axes.

## 3. The two remaining literal silent modes have the same clock

Only \(h=4\) with the two supported silent sites remains. The original silent quotient \(S/K\) is exactly their two coordinates and its entire clock action is multiplication by \(\xi\). Thus in the [original four-live chronology argument](../erk16-real-rank-seven-high-offseed-sixteen-one-live-silent-septic-chronology/README.md#3-four-living-sites-and-two-silent-modes), the two actual modes coalesce. At a literal seeded or living origin the distinct scalar hull is fixed simple Lobatto: zero is a root of \(J\) or of the four-site living hull, respectively, and the original literal terminal supplies one. Each original living recipient has just one actual silent moment contribution \(\eta_i\xi^j\) after \(K\) is removed, since its \(A\)-read annihilates \(K\). All living donor terms stay strictly causal. For a literal seeded origin, the unmarked and first-marked primitive errors are originally \(F_6,F_7\) and hence quiet; the twice-marked error is \(F_8\) and the three actual \(E_7\) scalar discrepancy probes apply. For a literal living origin the first-marked error is originally quiet, and the twice- and thrice-marked errors are \(F_8,F_9\). The corresponding three actual \(E_7\) and two actual \(E_6\) probes pair on the original four living sites, with the original literal origin error zero. These are exactly the equal-mode fixed tests already proved in that argument. No timing between the living support and either supported silent site is needed: the two modes coincide, not merely their pooled weights.

If the literal origin is silent, its coordinate cannot be one of the four unsupported axes in \(K\), by the pure anchor. It is one of the two supported silent sites, so \(\xi=0\). The original living support \(p\) supplies zero in the numerical living hull, and the retained literal unit terminal supplies one; the saturated scalar hull is therefore fixed Lobatto. At the first physically nonzero original living offseed receiver \(a\), the actual \(XJ\) input has degree six and genuine \(F_6\) lift (one actual clock mark of the fifth lift). For that input the seed-zero discrepancy is \(C(J(\mathbf c)-\mathbf w)\). Its two supported silent coordinates are killed by \(X\), its other silent restriction is in \(K\) and has quiet \(AK\subset F_6\), and by the first-recipient choice all earlier living clocks are zero and therefore masked. Its original \(A\)-read at \(a\) is zero. The genuine primitive discrepancy of degree-six input and the \(A\)-advance of the actual \(F_6\) lift both lie in originally quiet \(F_7\); hence \(\int_0^a XJ=0\). This is the [impossible first fixed port](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-ranks/README.md); \(a\) is a proper node, since the distinct original live hull contains the unit at the physical terminal. Thus the literal silent-origin case is also excluded.

The only exact scalar arithmetic imported here is the already checked fixed-grid obstructions. This proof does not need a chronological cutoff on later seed rows, so the later-seed packet is not a dependency.
