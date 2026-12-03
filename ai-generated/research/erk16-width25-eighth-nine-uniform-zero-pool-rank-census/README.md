# The uniform two-seed zero-pool branch forces nine numerical labels and a zero fourth fit

Let an original real, explicit 25-stage tableau have ordinary order sixteen and \(f_8=9\), where \(f_j=\dim F_j\) uses rooted grade (size minus one). Assume that its nonzero first reverse seed has two distinct numerical labels, original \(E_7\) is uniform on both full physical first-seed fibres, and every numerical pool of the cyclic row \(\mathbf h\) on the [two-finisher reconstruction](../erk16-width25-eighth-nine-literal-two-first-seed-labels-complete/README.md#2-the-actual-strict-deletion-and-the-rooted-product-budget) vanishes. We study the no-late branch (no live retained \(\beta\)-weight strictly after the last \(h\)-site). Its 23-stage strict crop has the preserved spaces \(F_j,E_j\) in the grades used here. The conclusions are necessary:
\[
 (f_4,f_5,f_6,f_7,f_8)=(3,5,7,8,9),\qquad
 \text{the fourth fit is zero}. \tag{1}
\]
There are nine distinct \(h\)-labels. If \(m\) counts nonzero physical \(h\)-sites and \(d\) counts nonorigin sites with \(h_i=\beta_i=0\), their only possible pairs are
\[
                    (m,d)\in\{(18,4),(18,5),(19,4)\}. \tag{2}
\]
Thus there is at most one physical position outside these two sets. This is not an unrestricted width-25 exclusion. The physical and numerical restrictions below give more data for constructing or ruling out this surviving chart.

## 1. A signed sum on each numerical fibre

Let \(I\) be the support of the retained \(\mathbf h\), \(H\) the coordinate space spanned by the \(d\) blind axes above, and \(u_1,\ldots,u_n\) the distinct reflected clocks \(y_i=1-c_i\) on \(I\). Define
\[
 (D\mathbf v)_a\coloneqq\sum_{\{i\in I:y_i=u_a\}} h_i v_i,
 \qquad K_j\coloneqq F_j\cap\ker D . \tag{3}
\]
This map is onto \(\mathbb R^n\) on all 23 coordinates: choose a single nonzero \(h_i\) on each fibre. It intertwines the retained clock mark \(Y\) with multiplication by the label \(u_a\). The zero-pool hypothesis makes \(D\) vanish on all scalar clock polynomials.

The transferred low-grade facts are \(n\ge6,\ d\ge3,\ H\subset F_8\), the exact cover \(E_8^\perp=\mathbf h\odot\mathbb R[Y]_{\le4}(\mathbf y)\), and \(\mathbf h\perp E_{12}\). They follow from the [low-fit proof](../erk16-width25-eighth-nine-two-first-seed-double-crop-low-fits/README.md) and the [full-fibre weighted-product audit](../erk16-width25-eighth-nine-literal-two-first-seed-labels-complete/README.md#3-transfer-the-low-weighted-tests-and-the-original-terminal-debit). In particular
\[
 \begin{split}
 D(F_8)=D(E_8)
   &=\{\mathbf z:\ \sum_a u_a^k z_a=0,\ 0\le k\le4\},\\
 D(F_j)&\subseteq\{\mathbf z:\ \sum_a u_a^k z_a=0,\ 0\le k\le12-j\}
                     \qquad(4\le j\le7). \tag{4}
 \end{split}
\]
For the equality, the exact cover identifies \(E_8\) as the full inverse image of the displayed five-row kernel. For the inclusion, \(Y^kF_j\subset E_{12}\) in the stated range. Hence \(\dim D(F_8)=n-5\), \(\dim K_8=14-n\). At every lower grade the stated number of independent rows is the smaller of \(n\) and \(13-j\) by Vandermonde.

We use the [paid Hermite dimension inequalities](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean): a clock-invariant subspace of \(F_j\) of dimension \(k\) gives \(f_{j+1}\ge k+\lfloor(j+1)/2\rfloor\); if \(F_j\) itself is invariant, \(f_j\ge f_{j-1}+\lfloor j/2\rfloor\) as well. Both use the separated true forward spaces, already preserved. The same inequalities and strict growth give the familiar floors \(f_3\ge2,\ f_4\ge3,\ f_5\ge5,\ f_6\ge6,\ f_7\ge7\); see, for example, the [grade-eight forward proof](../erk16-literal-terminal-jump-forward-payment/README.md#2-exact-marker-and-every-remaining-forward-input) for the use of the fifth floor. Since \(f_8=9\), only \(f_7=7,8\) occur.

## 2. Rule out the entire flat-rank case

If \(f_7=7\), strict growth and the fifth floor force \(f_5=5,\ f_6=6\). The [flat-rank comparison](../erk16-width25-eighth-nine-two-first-seed-double-crop-repeat-exit/README.md) gives a nonzero fourth fit and \(m-n\le6\). The full-fibre audit pays its inputs, including the true primitive and precise annihilator used there, without assuming that a fibre contains only a pair. Zero numerical \(h\)-pools give \(m\ge2n\), so \(n=6,m=12\). The nonzero-partner [large](../erk16-width25-eighth-nine-two-first-seed-zero-pools-affine-gauss-exit/README.md) and [small](../erk16-width25-eighth-nine-two-first-seed-zero-pools-affine-small/README.md) results rule out a nonzero partner. It remains to rule out the genuine quartic with zero partner.

With \(n=6\), (4) gives \(D(F_7)=0,\ \dim K_8=8\). Also \(F_7\) cannot be invariant: Hermite would give \(f_8\ge7+4\). Hence \(F_7+CF_7\), contained in \(K_8\) by (3), has dimension at least eight. It equals \(K_8\). Every \(F_7\) column vanishes at any live exterior coordinate \(i\notin I\): its product with an \(E_8\)-column is a true fibre-uniform-factor pure test at order at most sixteen, so its \(\boldsymbol\beta\)-weighted row is in \(E_8^\perp\). Consequently \(K_8=F_7+CF_7\) vanishes at **every** live exterior coordinate.

Now an exterior axis \(\mathbf e_i\) is both in \(E_8\) and in \(\ker D\). In its decomposition \(\mathbf e_i=p_i(\mathbf c)+\mathbf w_i\), the pure part belongs to \(K_8\), not merely \(F_8\), because \(D\) kills scalar polynomials. Thus \(p_i(c_j)=\delta_{ij}\) at every live exterior \(j\). This is exactly the interpolation property needed in the [zero-partner Lobatto proof](../erk16-width25-eighth-nine-uniform-zero-partner-lobatto/README.md). To be precise about its transfer:

* Its Section 1 produces an exterior unit contrast by the true reverse-port identities and the ordered two-Legendre determinant, without using \(f_7=8\).
* The only use of the rank hypothesis in its Section 2 was to prove the just-established exterior-axis interpolation property. The unit axis then has scalar polynomial \(X L_8'(X)/72\) by the same anchored original moments.
* There are still at most eight exterior contrasts; the two-missing and one-missing grid-node arguments use only the exterior grid and original moments. If only one is missing, \(m=12,d=3\), and the same true three-axis forward comparison applies. The 840, 210, and seven fixed-grid determinants have already been exactly verified.

This excludes the flat case. It does not require all of \(F_8\) to vanish at exterior live sites.

## 3. The remaining rank increase forces nine labels

Now \(f_7=8\). From \(n\ge6\) and (4), \(\dim K_7\ge8-(n-6)=14-n=\dim K_8\). Thus \(K_7=K_8\), and this common space is clock-invariant: (3) takes its mark into \(K_8\). Hermite at grade seven gives \(9=f_8\ge14-n+4\), so \(n\ge9\).

A nonzero fourth fit is already impossible by simple counting, for **either** partner: its true weighted contrast has at least five distinct labels by the [terminal-independent reverse and scalar tests](../erk16-width25-eighth-nine-literal-two-first-seed-pairs-complete/README.md#2-five-actual-contrast-sites-are-forced). Those sites are disjoint from \(I,H\). Since \(m\ge2n\ge18\) and \(d\ge3\), they would require at least 26 positions in the 23-stage crop. Only the five-contrast conclusion of that earlier proof is needed, not its literal-terminal hypothesis.

Zero fit means \(F_4\subset H\). If \(d=3\), then \(F_4=H\) has dimension three and is clock-invariant. The incoming Hermite inequality would give \(f_4\ge f_3+2\ge4\), impossible. Thus \(d\ge4\). Now \(2n+d\le m+d\le23\) forces \(n=9\) and exactly the alternatives (2). There are at least eight nonzero numerical ordinary output pools by the scalar moments through exponent fifteen (square the monic hull if it has degree at most seven). At least seven such pools therefore come wholly from the actual \(h\)-sites: at most one remaining physical position could contribute elsewhere.

## 4. The intermediate pure ranks

For \(n=9\) the common \(K_7=K_8\) has dimension five. If \(f_5=6\), (4) gives \(\dim D(F_5)\le1\), hence \(K_5=K_7\) is an invariant five-dimensional subspace of \(F_5\). The outgoing Hermite inequality gives \(f_6\ge8\), contrary to \(f_7=8\) and strict growth. Hence \(f_5=5\). If \(D(F_5)=0\), once again \(F_5=K_7\), with the same contradiction. Therefore \(\dim D(F_5)=1\) and \(\dim K_5=4\).

The nonzero fifth image is the entire one-dimensional eight-row Vandermonde kernel. A generating vector is nonzero at every one of the nine labels; a nonzero vector supported at eight or fewer labels cannot kill all eight tests. Together with its clock mark it gives two independent vectors in \(D(F_6)\), which has rank at most two by (4). Thus if \(f_6=6\) we would have \(K_6=K_5\), making their four-dimensional space invariant already at grade five, and giving \(f_6\ge4+3=7\). This proves \(f_6=7\), with \(K_6=K_7=K_8\).

As \(F_4\subset H\subset\ker D\), if \(f_4=4\), then \(F_4=K_5\), so \(CF_4\subset K_5=F_4\). Hermite would give \(f_5\ge4+2\). Hence \(f_4=3\), completing (1). In particular \(F_4\) cannot be invariant by the incoming inequality, and \(F_4+CF_4=K_5\) has dimension four.

## 5. A scalar restriction on every physical live weight

Let \(U=K_6=K_7=K_8\). The full quadratic/cubic partner computation gives \(\boldsymbol\beta\odot\mathbf w=\mathbf h\odot P(\mathbf y)\) with \(\deg P\le3\) for \(\mathbf w\in U\subset F_6\). Indeed both this row and its first clock mark lie in \(E_8^\perp\) by the original uniform product of \(F_6,YF_6\) against \(E_8\), of grade sum at most fifteen. Comparing the two degree-four representations on nine labels gives \(\deg P\le3\).

At most one \(h\)-fibre is not an ordinary pair: \(m=18\) means nine pairs; \(m=19\) means eight pairs and one triple. On every pair \(D\mathbf w=0\) means its two values agree because the two nonzero signed \(h\)-entries are opposite. At least six **pair** labels have a nonzero ordinary pool wholly from that pair by Section 3. Summing the preceding partner identity at one such pair gives zero on the right and the common value times a nonzero ordinary pool on the left. The common value is zero; then \(P\) vanishes at that label. Six roots force \(P=0\), so **\(U\) vanishes at every actual live \(\beta\)-coordinate**, including any triple or exterior position.

Moreover
\[
                \ker D=\mathbb R[X]_{\le8}(\mathbf c)\oplus U. \tag{5}
\]
Indeed the full ambient kernel has dimension \(23-9=14\); the scalar room and \(U\) are separated, inside that kernel, and have dimensions nine and five. Both \(\ker D\) and \(U\) are clock-invariant. Multiplication by \(C\) on their quotient is cyclic, with basis the classes of \(1,X,\ldots,X^8\), and is annihilated by the product of the distinct physical clock factors, because \(C\) is diagonal. Thus its monic minimal polynomial \(G\) has degree nine and nine simple real roots from actual physical labels. We have \(G(\mathbf c)\in U\), and \(G(0)=0\) by purity at the origin. Every physical live clock is a root. Therefore there are eight or nine nonzero ordinary numerical pools. If eight, their monic hull is degree-eight shifted Legendre by the eight orthogonality moments; then \(G\) is \(X\) times that monic hull. If nine, the origin is one nonzero pool and \(G/X\) is monic of degree eight and orthogonal under the weight \(X\) to degrees through six. These are exact restrictions on the roots; nine pools do not force a fixed Radau grid.

Finally \(H\subset U\), since the axes lie in \(F_8\cap\ker D\). The quotient \(U/H\) has dimension zero or one, with \(H\) a coordinate space preserved by \(C\). In the one-dimensional case, any class is an eigenvector, so its coordinates outside \(H\) vanish away from the single eigenvalue. Applied to \(G(\mathbf c)\), this shows that at least eight of the nine numerical \(h\)-labels (in forward coordinates) belong to the nine roots of \(G\); all nine do when \(d=5\). This need not make all nine \(h\)-labels live.
