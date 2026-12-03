# The simultaneous first-seed crop has a blind third grade and a thin fourth fit

Use the original paid-field hypotheses of the
[simultaneous strict reconstruction](../erk16-width25-eighth-nine-two-first-seed-double-crop/README.md):
ordinary order sixteen, width 25, eighth pure rank nine,
and exactly four physical first-seed sites on exactly two
numerical labels. Let \(\Pi,R,B=\Pi AR,\beta=R^{\mathsf T}b\)
be its width-23 crop and \(h\) the same retained cyclic row.
Write \(o\) for the true original origin, which is retained.
In this note \(F_j,E_j\) denote the retained pure and full
spaces through size \(j+1\); in the grades used below these
are the actual crop spaces, and the restrictions of the
original ones. Put
\[
 I\coloneqq\{i:h_i\ne0\},\qquad
 H\coloneqq\operatorname{span}\{e_i:i\ne o,\ h_i=\beta_i=0\}.
\]
Here \(H\) is a literal coordinate space, not a space obtained
by merging numerical-clock labels or compensating a weight.

Then \(E_8^\perp=hK[Y]_{\le4}(y)\), \(H\subset F_8\),
\(F_3\subset H\), and \(\dim H\ge3\). The true fourth fit is
\[
                 hw=h Q_w(y),\qquad
                 \beta w=h P_w(y),\qquad
                 \deg(Q_w,P_w)\le(4,1)\qquad(w\in F_4).
                                                               \tag{1}
\]
Its rank is at most one, and its exact kernel is \(F_4\cap H\).
No original terminal guard or sign of a signed pool is
assumed. The crop is not assumed to have ordinary order sixteen.

## 1. Transfer the exact low spaces and weight tests

Use the exact identity \(AR=RB+\ell h^{\mathsf T}\) of the
double crop. Reconstruction maps each retained rooted
profile through size fourteen back to its original one.
It is a pointwise-product map and preserves the clocks.
It follows that the original \(F_j,E_j\) have the same
ranks as their crop versions for \(j\le13\); separated
polynomial models through degree eight, genuine pure
products, unary advances in the ranges used here, and
the forward primitive law all transfer. The original
true three blocks distinguish the grades: tree identities
through size fourteen transfer directly, while weighted
root-product tests through order sixteen are used below
only on their actual original lifts.

In particular the original \(E_8^\perp=Ks_a+Ks_z+hK[Y]_{\le4}(y)\)
projects under \(R^{\mathsf T}\) to \(hK[Y]_{\le4}(y)\);
every crop annihilator lifts as a row with zeros in both
deleted positions, so this projection is the full crop
annihilator. The support \(I\) has at least six numerical
labels, because the original class of \(h\) modulo the
two pair rows has at least six numerical components and
no original \(h\)-site was deleted.

For \(0\le j\le5\), the original \(bY^k w\) for \(0\le k\le7-j\)
annihilates original \(E_8\): the
[actual pure product](../../lean/RKCert/ReviewedNative/GradedProducts.lean)
pays rooted size \(j+k+8+1\le16\). Its projection is the
true row \(\beta Y^k w\) on the crop, since the lift is uniform
on each of the two original pairs. Fit these rows as
\(h P_k(y)\) of degree at most four. Comparing consecutive
fits on at least six actual \(h\)-labels gives \(P_{k+1}=Y P_k\)
as polynomials (degree at most five in the comparison).
Thus \(\beta w=hP_0(y)\) with \(\deg P_0\le j-3\).
A negative bound means zero.

For \(j=3,4\), the original \(hw\) annihilates original
\(E_{12-j}\) by the genuine product and \(h\in E_{12}^\perp\).
It belongs to \(L_{j+2}\), so its projection has the stated
form \(hQ_w(y)\) with \(\deg Q_w\le j\). In particular the
third fit has partner constant, while the fourth has
partner affine. All fits are unique by the actual six labels.

At a basis site of \(H\), the axis is in \(E_8\) by the exact
annihilator. Its scalar model vanishes at the true origin
\(c_o=0\), since the axis and every pure column do.
Testing that scalar model against \(\beta c^k\) for
\(0\le k\le7\) gives zero: the axis has literal weight zero
and each pure test costs rooted size at most \(8+7+1=16\)
on the original lift. The scalar moments of \(\beta\) are
unchanged from the original quadrature through degree
fifteen because clock labels are preserved in each pair.
The resulting anchored Cauchy matrix is a paid unit, so
the model vanishes and the axis is in \(F_8\). Thus \(H\subset F_8\).

## 2. Genuine reverse ports on the lower-order crop

Use \(N_*=B^{\mathsf T}\) and the formal primitive
\(Jp(r)=\int_0^r p(X)\,dX\). For every \(\deg p\le6\),
the actual discrepancy \(N_*(\beta p(y))-\beta(Jp)(y)\)
is supported on \(I\). Indeed its original counterpart
belongs to the
[paid original monomial flag](../erk-native-paid-primitive-and-physical-reverse-port/README.md).
The transpose of the crop identity gives its projection
plus a multiple of \(h\); every projected flag through
six is supported on \(I\). Also \(N_*(h M(y))\) is supported
on \(I\) when \(\deg M\le3\): the original input is in
\(L_{\deg M+2}\), the true transpose in \(L_{\deg M+3}\),
and the transpose correction vanishes because the original
\(h\) has no deleted coordinate.

For any scalar pair with \(\beta Q(y)=hP(y)\) on \(I\), set
\(V_0=\beta Q(y)-hP(y)\). On \(I\) it is zero.
At an actual off-\(I\) site \(i\),
\[
 N_*(R_0(y)V_0)_i=\beta_i J(R_0Q)(y_i)
       \quad\text{if }\deg(R_0Q)\le6,\quad \deg(R_0P)\le3 .
                                                               \tag{2}
\]
The true original scalar budgets also give
\[
 \sum_i R_0(y_i)(V_0)_i=\int_0^1 R_0(X)Q(X)\,dX
       \quad\text{if }\deg(R_0Q)\le15,\quad \deg(R_0P)\le12 .
                                                               \tag{3}
\]
Here \(h\) kills scalar powers through degree twelve.
The two budgets for the \(h\)-partner are different;
in particular (2) is not asserted for degree four in that
partner. Neither (2) nor (3) uses missing order conditions
on the crop.

## 3. The cubic gate and fourth-fit rank

There is no such pointwise pair with \(Q\ne0,\deg Q\le3\)
and \(P\) constant. First, \(V_0\) has at least two distinct
nonzero numerical support labels. Otherwise its full
numerical support, counting the possible label zero, has
a monic hull \(Z\) of degree at most two. Taking
\(R_0=Z X^k\) in (3) through \(k=\deg(ZQ)\le5\) puts the
nonzero polynomial \(ZQ\) in a paid unweighted Cauchy
kernel. Indeed the highest degrees on the two sides of
the budget are at most ten and seven, respectively.

Choose the physically latest \(V_0\)-site with nonzero
label \(a\), and the latest with a different nonzero label
\(z\). At the first use \(R_0=X,X^2,X^3\), which suppress
the possible zero label. At the second use
\(R_0=X(X-a),X^2(X-a)\), which also suppress all later
copies at label \(a\). These are exactly the three first
and two second actual stopped primitive tests of the
[all-paid cubic gate](../erk16-paid-physical-weak-ingress/README.md#4-the-cubic-gate-and-the-remaining-forward-replacements).
The chosen two weights \(\beta_i\) are nonzero by the
definition of \(V_0\) off \(I\). The two budgets in (2)
are satisfied: \(3+3\le6\) and \(3+0\le3\).
The gate gives the contradiction.

Thus \(F_3\subset H\): if its \(Q_w=0\), its \(P_w=0\)
by the equality on the actual \(h\)-sites, and the literal
vanishing plus the ordinary origin anchor gives \(w\in H\).
The same reasoning gives the stated kernel on \(F_4\).
The fourth-fit cross product \(Q_1P_2-Q_2P_1\) vanishes
on all actual \(h\)-labels by (1) and has degree at most
five, so it is identically zero. If all partners vanish,
two independent pairs would give a nonzero \(Q\) of
degree at most three by killing its leading coefficient.
If some partner does not vanish, projection to the partner
is injective by the cross identity. Rank two would give
two pairs with partners a nonzero constant and a genuinely
affine polynomial; the identity would make the constant
partner's \(Q\) have degree at most three. Both cases
contradict the cubic gate, so the fit has rank at most one.
This argument does not apply the cubic gate with an
unpaid affine partner.

Finally \(f_3\ge2\) by the ordinary paid pure rank growth.
If \(\dim H=2\), then \(F_3=H\) is invariant under the
clock. The [paid outgoing Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
into \(F_4\) gives \(f_4\ge4\), whereas the fit
and \(\dim H=2\) give \(f_4\le3\). All required low
separation and true primitive data were inherited in
Section 1. Thus \(\dim H\ge3\).
