# Two uniform first-seed fibres cannot have all cyclic pools zero

Let an original real strictly explicit 25-stage Runge–Kutta tableau have rooted order sixteen. Grade is rooted size minus one; \(F_j,E_j\) are the pure and full weight-vector spaces through grade \(j\), and \(f_j=\dim F_j\). Assume \(f_8=9\), that the nonzero first reverse seed has precisely two numerical labels, and that the original \(E_7\)-trace is uniform on both full physical first-seed fibres. Delete their two physical finishers by the [true simultaneous strict reconstruction](../erk16-width25-eighth-nine-literal-two-first-seed-labels-complete/README.md#2-the-actual-strict-deletion-and-the-rooted-product-budget), writing \(B,\boldsymbol\beta,\mathbf h\) for the retained matrix, output weights, and cyclic reverse column. Then **the signed sum of \(\mathbf h\) cannot vanish on every numerical clock fibre**.

It suffices to prove the case in which no nonzero retained output weight follows the last \(\mathbf h\)-site. The complementary case was [already ruled out](../erk16-width25-eighth-nine-two-first-seed-uniform-late-complete/README.md). The present proof does not use the numerical nine-clock chronology or any algebraic quadrature grid. It does not exclude a nonzero cyclic pool or a nonuniform original \(E_7\)-trace, and does not by itself improve the real order-sixteen lower bound.

## 1. At least one weight outside the cyclic support is necessary

Assume all signed numerical \(\mathbf h\)-pools vanish, with no retained nonzero weight after the last \(\mathbf h\)-site. The [rank census](../erk16-width25-eighth-nine-uniform-zero-pool-rank-census/README.md) gives
\[
 (f_4,f_5,f_6,f_7,f_8)=(3,5,7,8,9),\qquad
 (m,d)\in\{(18,4),(18,5),(19,4)\}.                         \tag{1}
\]
Here \(m=|\operatorname{supp}\mathbf h|\); \(d\) counts the nonorigin coordinates with both \(h_i=0\) and \(\beta_i=0\). There are nine distinct \(\mathbf h\)-labels; in particular the \(m=18\) cases have two physical sites at each such label. The two finisher deletions preserve the full and pure spaces at the grades used below. We use \(\mathbf c=B\mathbf1\), the retained forward clocks.

In (1) the only double increase above \(F_5\) is into \(F_6\), so the [physical first-seed census](../erk16-width25-eighth-nine-two-first-seed-labels-physical-census/README.md) gives exactly four original first-seed sites, two at each label. Thus we may use the [two-pair repair](../erk16-width25-eighth-nine-two-first-seed-double-crop/README.md) with its constants \(\delta,\eta\), not both zero. The latter also follows directly here: the original last stage has nonzero \(b\)-weight by the existing 25-stage floor. If it were retained, it would be off the physical first-seed support, retain that nonzero weight, and follow the last \(\mathbf h\)-site. Therefore it is the later deleted finisher. Its ratio of \(b\)-weight to first-seed entry is nonzero; since the two first-seed labels are distinct, the two repair reads cannot both vanish.

For every scalar polynomial \(q\) of degree at most two, the **actual** retained transpose satisfies
\[
 B^{\mathsf T}\bigl(\boldsymbol\beta\odot q(\mathbf c)\bigr)
 -\boldsymbol\beta\odot
    \left(\int_{c_i}^{1}q(X)\,dX\right)_{i=1}^{23}
 \ \in\mathbb R\mathbf h .                               \tag{2}
\]
Indeed the [paid reverse primitive](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean) places the original discrepancy in \(L_2\), using the reflected polynomial \(q(1-Y)\). Here \(L_2\) is the span of the two original first-seed fibre rows and the original \(\mathbf h\)-row. The transpose of the actual reconstruction identity \(AR=RB+\boldsymbol\ell\mathbf h^{\mathsf T}\) sends its first two generators to zero and can change the discrepancy only by a multiple of \(\mathbf h\). It also transports the scalar-weighted columns exactly by same-clock reconstruction. This proves (2) without assuming rooted order sixteen on \(B,\boldsymbol\beta\).

Let \(t\) be the last physical \(\mathbf h\)-site, and put
\[
                    a\coloneqq c_t,\qquad
                    \rho\coloneqq\beta_t/h_t .            \tag{3}
\]
No nonzero \(\beta_i\) follows \(t\). Strictness therefore determines the scalar in (2) by evaluating at \(t\):
\[
 \bigl[B^{\mathsf T}(\boldsymbol\beta\odot q(\mathbf c))\bigr]_i
   =\beta_i\int_{c_i}^{1}q(X)\,dX
       -\rho h_i\int_a^{1}q(X)\,dX .                       \tag{4}
\]
Taking \(q=1\) and \(q=1-X\) in (4) and comparing the actual first and quadratic repair discrepancies gives
\(\delta=\rho(1-a)\) and \(\eta=\rho(1-a)^2/2\). Thus \(\rho\ne0\) and \(a\ne1\).

Suppose every nonzero weight strictly after a site \(i\) is at clock \(a\). Both \(q=X-a\) and \(q=(X-a)(3X-a-2)\) make the left side of (4) zero at \(i\). Their integral values are
\[
 \begin{aligned}
 \int_u^1 (X-a)\,dX &=\tfrac12\bigl((1-a)^2-(u-a)^2\bigr),\\
 \int_u^1 (X-a)(3X-a-2)\,dX &=(u-a)^2(1-u).
 \end{aligned}                                             \tag{5}
\]
The second gives \(\beta_i(c_i-a)^2(1-c_i)=0\), since its integral from \(a\) is zero. If \(h_i\ne0\) and \(c_i\ne a\), then either \(\beta_i=0\) or \(c_i=1\). In either case the first \(\beta_i\)-term of (4) with \(q=X-a\) vanishes, while the \(\mathbf h\)-term is nonzero. Hence such an \(i\) with \(h_i\ne0\) must have \(c_i=a\). On the other hand if \(h_i=0\) and \(\beta_i\ne0\), then the second integral forces \(c_i=a\) or \(1\), and the first excludes \(a\). Such an \(i\) has \(c_i=1\).

Now take the **last physical** \(\mathbf h\)-site \(i\) with \(c_i\ne a\). It exists since there are nine labels. If every nonzero output weight were on \(\operatorname{supp}\mathbf h\), then every later nonzero weight would have clock \(a\), contradicting the preceding paragraph. Thus the cases \((18,5)\) and \((19,4)\) are impossible because they have no coordinate outside the \(\mathbf h\)-sites and the blind axes. In \((18,4)\), the sole remaining coordinate \(j\) must have nonzero \(\beta_j\), and must follow \(i\); it also precedes \(t\) by no-late and \(h_j=0\). Every \(\mathbf h\)-site after \(j\) has clock \(a\). The second conclusion from (5) shows \(c_j=1\).

## 2. The exterior unit can be moved to the final stage

The only possible remaining case has \(m=18\); the fibre at \(a\) consists of exactly two physical \(\mathbf h\)-sites. We prove that the restrictions of \(\boldsymbol\beta,\mathbf h\) to this pair are independent. Choose \(\mathbf w\in F_5\) with \(D\mathbf w\ne0\) in the [rank census](../erk16-width25-eighth-nine-uniform-zero-pool-rank-census/README.md#4-the-intermediate-pure-ranks), where \(D\mathbf w\) is the vector of signed \(\mathbf h\)-sums of \(\mathbf w\) over its nine fibres. That signed image is nonzero at every label, since it annihilates the first eight scalar powers and the labels are distinct. On a two-site fibre its nonzero value says that the two \(\mathbf w\)-values differ, because the two \(\mathbf h\)-entries are opposite. Also
\(\boldsymbol\beta\odot\mathbf w=\mathbf h\odot P(\mathbf c)\) with \(\deg P\le2\) by the [genuine grade-five weighted fit](../erk16-width25-eighth-nine-two-first-seed-double-crop-low-fits/README.md#1-transfer-the-exact-low-spaces-and-weight-tests). If \(\boldsymbol\beta\) and \(\mathbf h\) were proportional on the pair at \(a\), the ratio would be the nonzero \(\rho\). The weighted fit would then give the same value \(P(a)/\rho\) of \(\mathbf w\) at both sites. This proves the desired independence.

Let \(H^+\) be the coordinate space spanned by all blind axes strictly after \(j\) (possibly zero). We show that both \(B H^+\subseteq H^+\) and \(B\mathbf e_j\in H^+\), where \(\mathbf e_g\) denotes the literal coordinate axis at \(g\). Take \(g=j\) or any blind \(g>j\). Because \(h_g=0\), the exact cover \(E_8^\perp=\mathbf h\odot\mathbb R[X]_{\le4}(\mathbf c)\) gives \(\mathbf e_g\in E_8\). The true unary extension \(B\mathbf e_g\in E_9\subseteq E_{12}\) gives \(\mathbf h^{\mathsf T}B\mathbf e_g=0\). Equation (4) with \(q=1\) gives \(\boldsymbol\beta^{\mathsf T}B\mathbf e_g=0\), since \(h_g=0\) and either \(\beta_g=0\) or \(c_g=1\). By strictness every coordinate of \(B\mathbf e_g\) is zero at and before \(g\). Strictly after \(g\), the only positions outside \(H^+\) are on the pair at \(a\): \(j\le g\), all other positions are blind or \(\mathbf h\)-sites, and every \(\mathbf h\)-site after \(j\) is at \(a\). On the pair, the two zero weighted reads and independence just proved force both coordinates of \(B\mathbf e_g\) to be zero. This proves the two assertions.

Delete the sites of \(H^+\). Their weights are zero, and no remaining row reads any of their columns by invariance. Thus physical restriction commutes with the matrix action and the coordinatewise product; all remaining rooted profiles are precisely their restrictions, and every output weight on a rooted tree is preserved. In the reduced tableau the column of \(j\) is now zero. Move \(j\) to the final position, leaving the other rows in their relative order and permuting columns, weights, and \(\mathbf h\) accordingly. This is still a strict tableau: the moved row may read its old predecessors, and no other row reads its column. No rooted output changes under relabeling.

## 3. Restore order fifteen and apply the paid rank jump

In this shorter, permuted tableau put
\[
                    B^+\coloneqq B+\frac{\delta}{\beta_j}
                                            \mathbf e_j\mathbf h^{\mathsf T} ,      \tag{6}
\]
where the \(B,\boldsymbol\beta,\mathbf h,j\) on the right now denote the restricted and reordered data. This update is strict because \(j\) is last and \(h_j=0\). It changes no rooted profile through size fourteen: \(\mathbf h\) kills \(E_{12}\), which consists of profiles through size thirteen, and the lower grades surviving deletion are their actual restrictions. Thus clocks, all pure spaces through grade eight and their weighted moment tests are unchanged by the update. At size fifteen, only a unary root with a size-fourteen child changes. The change in its output is precisely \(\delta\) times the \(\mathbf h\)-read of that child, restoring the [exact original size-fifteen discrepancy](../erk16-width25-eighth-nine-two-first-seed-double-crop/README.md#2-the-exact-output-comparison-in-grades-fourteen-and-fifteen). The size-fourteen child profile and its \(\mathbf h\)-read were unchanged by deleting the invariant blind axes and by permutation. Hence \(B^+\) genuinely has order fifteen or higher. Order sixteen of \(B^+\) is not required.

The [paid grade-eight forward rank jump](../erk16-literal-terminal-jump-forward-payment/README.md) applies as follows.

* The true scalar moments through degree fifteen were transported from the original by same-clock reconstruction. Deletion of zero weights, permutation, and (6) leave them unchanged.
* For an original grade-eight pure column and a scalar clock polynomial through degree seven, the weighted product is paid at rooted size at most sixteen and transports exactly, since the scalar factor is uniform on the first-seed fibres. After restriction, these are the tests on every actual grade-eight pure column, since restriction is onto the shortened pure space.
* The literal \(\mathbf e_j\) belongs to \(E_8\) before deletion, as proved above, and projects to the literal axis in the reduced \(E_8\). The original-to-crop weighted product with \(E_8\) gives \(\boldsymbol\beta\odot F_7\subseteq E_8^\perp\) by the grade-seven fibre uniformity and the order-sixteen budget. Hence \(F_7\) vanishes at \(j\) since \(h_j=0,\ \beta_j\ne0\); it still does so after restriction and the unchanged low grades of (6). The final live row is \(j\) and its clock is \(1\).

The theorem forces \(f_8^+-f_7^+\ge2\). Yet actual restriction induces a surjection \(F_8/F_7\to F_8^{\rm reduced}/F_7^{\rm reduced}\); permutation preserves the dimensions and (6) preserves both spaces. Consequently \(f_8^+-f_7^+\le f_8-f_7=1\) by (1), a contradiction.

This finishes all three cases in (1) and hence the entire no-late, zero-pool case with the stated original hypotheses. The algebra in the exit uses only the paid small denominators; the proof as a whole uses the real rank census and does not assert that census over other fields.

## Exact arithmetic replay

The companion standard-library script checks the reverse integral factors in (5) as coefficient identities, the two constant repair reads, and the weighted-pair determinant identity. No grid search, symbolic dependency, or new Lean theorem is used in this exit.

    python3 -B replay.py | diff -u expected.txt -
