# The uniform two-label one-step case with a nonzero cyclic pool is impossible

Assume an original real strictly explicit 25-stage Runge–Kutta tableau has rooted order sixteen, pure ranks \(f_7=8,\ f_8=9\), and precisely two numerical labels on its nonzero first reverse seed. Assume original \(E_7\) is uniform on each of those full physical first-seed fibres. Form the actual 23-stage simultaneous crop \(B,\boldsymbol\beta,\mathbf h\) by [deleting both first-seed finishers](../erk16-width25-eighth-nine-literal-two-first-seed-labels-complete/README.md#2-the-actual-strict-deletion-and-the-rooted-product-budget). If at least one numerical \(\mathbf h\)-pool is nonzero, then there is no such tableau.

We do not assume a fourth-fit rank or a bound on the size of the terminal numerical fibre. Neither flat \(f_7=7\) nor nonuniform original \(E_7\) is being excluded in this note. There is no new unrestricted stage bound.

## 1. Find an exterior unit before the final cyclic clock

Use grade equal to rooted size minus one. Write \(F_k,E_k\) for the retained true pure and full spaces and \(\mathbf c=B\mathbf1\) for its forward clocks. A site is blind if it is not the origin and \(h_i=\beta_i=0\). The [full-fibre audit](../erk16-width25-eighth-nine-literal-two-first-seed-labels-complete/README.md#3-transfer-the-low-weighted-tests-and-the-original-terminal-debit) gives
\[
 E_8^\perp=\mathbf h\odot\mathbb R[X]_{\le4}(\mathbf c),\qquad
 \mathbf h\perp E_{12},\qquad
 \boldsymbol\beta\odot F_7\subseteq E_8^\perp .               \tag{1}
\]
For the last inclusion the original product has rooted size at most \(7+8+1=16\), and the \(F_7\) factor is uniform on each full first-seed fibre, so it pulls through the reconstruction of the \(E_8\) factor. All original grades used here survive on the retained sites. The audit also transports original scalar moments through exponent fifteen and all pure \(F_8\)-moments against \(\boldsymbol\beta\odot\mathbf c^{\odot k}\), \(0\le k\le7\), since in the latter case the scalar factor is uniform. These are actual crop identities, not an assumption of full order sixteen on the crop.

There are at least **fourteen** nonzero signed numerical \(\mathbf h\)-pools: otherwise a degree-at-most-twelve interpolation polynomial on the nonzero pools would isolate a nonzero one, contradicting \(\mathbf h\perp E_{12}\). In particular there are at least fourteen distinct labels on \(\operatorname{supp}\mathbf h\). No nonzero retained output weight can follow the last \(\mathbf h\)-site, by the [uniform late-weight exclusion](../erk16-width25-eighth-nine-two-first-seed-uniform-late-complete/README.md).

Let \(C=\operatorname{diag}(\mathbf c)\). The [paid outgoing Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) excludes invariance of \(F_7\): an invariant space of rank eight at grade seven would cost at least four new ranks, not one. The genuine clock mark satisfies \(CF_7\subseteq F_8\); since it gains at least one rank it gives the entire increment. Equation (1) then yields
\[
                 F_8=F_7+CF_7,\qquad
 \boldsymbol\beta\odot F_8
       \subseteq\mathbf h\odot\mathbb R[X]_{\le5}(\mathbf c).    \tag{2}
\]
This multiplies a known degree-four \(\boldsymbol\beta\)-fit by one clock; it does not apply a grade-eight times grade-eight rooted product beyond the paid order.

The same one-rank argument in the original tableau shows that original \(E_8\) is uniform on the two first-seed fibres. The [physical census](../erk16-width25-eighth-nine-two-first-seed-labels-physical-census/README.md#2-earn-the-number-of-physical-sites) identifies the original \(E_{13}\)-trace on those physical sites as the clock hull of its \(E_8\)-trace; its rank is the number of physical first-seed sites minus two. That trace is still uniform and has rank at most two. Both signed first-seed fibres have at least two physical sites, so there are exactly four sites, in two pairs. The [two-pair repair](../erk16-width25-eighth-nine-two-first-seed-double-crop/README.md) now gives the exact nontrivial discrepancy pair \((\delta,\eta)\).

Let \(t\) be the last \(\mathbf h\)-site and set
\[
                      a\coloneqq c_t,\qquad
                      \rho\coloneqq\beta_t/h_t .                \tag{3}
\]
The [terminal reverse tests](../erk16-width25-eighth-nine-uniform-zero-pool-complete/README.md#1-at-least-one-weight-outside-the-cyclic-support-is-necessary) did not use the zero-pool hypothesis for their equations (2)–(5): they use the actual \(L_2\)-projection, two nontrivial repair reads, and strictness at \(t\) with no nonzero weight after it. Thus in the present case
\[
 \begin{split}
 \bigl[B^{\mathsf T}(\boldsymbol\beta\odot q(\mathbf c))\bigr]_i
     &=\beta_i\int_{c_i}^1 q(X)\,dX-\rho h_i\int_a^1 q(X)\,dX
                              \quad(\deg q\le2),\\
 \delta&=\rho(1-a)\ne0,\qquad \eta=\rho(1-a)^2/2 .              \tag{4}
 \end{split}
\]
In particular \(t\) has nonzero ordinary weight. At any site with all later nonzero ordinary weights at \(a\), the tests \(q=X-a\) and \(q=(X-a)(3X-a-2)\) force \(c_i=a\) if \(h_i\ne0\), and force \(c_i=1\) if \(h_i=0,\ \beta_i\ne0\).

There is some nonzero weight with clock different from \(a\): otherwise the first three scalar moments would give \(1/3=(1/2)^2\). Let \(j\) be the **last physical** nonzero ordinary weight at a clock different from \(a\). Then \(h_j=0\) and \(c_j=1\) by (4). Every later nonzero ordinary weight has clock \(a\) by the choice of \(j\), and every later nonzero signed \(\mathbf h\)-site has clock \(a\) by the same stopped tests. Thus every position strictly after \(j\) with either weight nonzero has that single clock. Moreover \(j<t\): no nonzero weight follows \(t\), and \(h_j=0\).

## 2. Two aggregate zero reads imply pointwise zero ordinary weight in the suffix

Suppose \(\mathbf v\) is supported strictly after \(j\) and
\(\mathbf h^{\mathsf T}\mathbf v=\boldsymbol\beta^{\mathsf T}\mathbf v=0\). We prove
\[
                      \mathbf v\in F_8,\qquad
                      \boldsymbol\beta\odot\mathbf v=0.          \tag{5}
\]
On the support of either weight row in this suffix the clock equals \(a\); thus both rows still pair to zero after multiplying by any scalar clock polynomial. The \(\mathbf h\)-tests put \(\mathbf v\) in \(E_8\) by (1). Write its actual scalar/pure decomposition as \(p(\mathbf c)+\mathbf w\), with \(\deg p\le8,\ \mathbf w\in F_8\). The true origin precedes \(j\) because \(c_j=1\), so \(p(0)=0\). For \(0\le k\le7\), \(\boldsymbol\beta^{\mathsf T}C^k\mathbf v=0\), and the corresponding pure moments of \(\mathbf w\) vanish by Section 1. The scalar moments of \(p\) against \(X^k\) therefore vanish. Writing \(p=Xr\) with \(\deg r\le7\) gives \(\int_0^1 Xr^2=0\), so \(p=0\) and \(\mathbf v\in F_8\). By (2) its weighted column is \(\mathbf h\) times a degree-at-most-five polynomial. The polynomial vanishes at every \(\mathbf h\)-label other than \(a\), at least thirteen distinct labels, since \(\mathbf v\) is supported after \(j\). It is zero, proving (5).

Suppose a physical site \(g\) in this suffix has \(h_g\ne0,\ \beta_g=0\). Then the suffix cannot also have two different sites \(p,q\) with \(\beta_p,\beta_q\ne0\). Otherwise the actual column
\[
 \mathbf v\coloneqq h_g(\beta_q\mathbf e_p-\beta_p\mathbf e_q)
                   -(h_p\beta_q-h_q\beta_p)\mathbf e_g           \tag{6}
\]
is supported there and is annihilated by both weight rows, but
\((\boldsymbol\beta\odot\mathbf v)_p=h_g\beta_p\beta_q\ne0\), contradicting (5). Thus \(t\) is the suffix's sole nonzero ordinary weight.

Take the last such \(g\) with zero ordinary weight and nonzero \(\mathbf h\) after \(j\). The only \(\mathbf h\)-site after \(g\) is \(t\), and the only nonzero ordinary weight after \(g\) is also at \(t\). In the original tableau the transpose of \(A\) sends the original \(\mathbf h\)-row to \(E_{11}^\perp\): unary extension sends \(E_{11}\) into \(E_{12}\), which \(\mathbf h\) annihilates. The [exact original flag census](../erk16-width25-eighth-nine-two-first-seed-labels-physical-census/README.md#1-the-original-clock-and-transpose-components) gives \(E_{11}^\perp=L_3\) and
\(L_3=\operatorname{span}(\mathbf s_{a_0},\mathbf s_{z_0},\mathbf h,Y\mathbf h)\), with \(a_0,z_0\) the original reflected first-seed labels. The transpose of \(AR=RB+\boldsymbol\ell\mathbf h^{\mathsf T}\) kills the two seed rows on projection and changes the advance only by a multiple of \(\mathbf h\); in fact \(\boldsymbol\ell^{\mathsf T}\mathbf h=0\) since the original \(\mathbf h\) vanishes at both finishers. It follows that
\[
              B^{\mathsf T}\mathbf h
                          \in\mathbf h\odot\mathbb R[X]_{\le1}(\mathbf c).          \tag{7}
\]
The coefficient polynomial vanishes at \(a\) by strictness at \(t\). Since \(c_g=a\), \((B^{\mathsf T}\mathbf h)_g=h_tB_{tg}=0\), so \(B_{tg}=0\). But the first reverse identity (4) at \(g\) gives
\(\beta_tB_{tg}=-\delta h_g\ne0\). This contradiction shows that every \(\mathbf h\)-site after \(j\) has nonzero ordinary weight.

## 3. Make the exterior unit genuinely final and apply the paid rank jump

Let \(H^+\) be the coordinate space spanned by the blind sites strictly after \(j\). For \(g=j\) or any such blind site, \(h_g=0\), so \(\mathbf e_g\in E_8\) by (1). The true unary advance gives \(B\mathbf e_g\in E_9\subset E_{12}\) and \(\mathbf h^{\mathsf T}B\mathbf e_g=0\). The \(q=1\) reverse identity gives \(\boldsymbol\beta^{\mathsf T}B\mathbf e_g=0\) since \(g\) is blind or is the unit \(j\). By strictness its column is supported after \(j\), so (5) gives \(\boldsymbol\beta\odot B\mathbf e_g=0\) pointwise. Section 2 shows every later \(\mathbf h\)-site has nonzero ordinary weight. Thus all remaining coordinates of \(B\mathbf e_g\) are blind sites after \(j\). This proves \(BH^+\subseteq H^+\) and \(B\mathbf e_j\in H^+\).

Delete those literally zero-weight blind positions. Invariance says no retained row reads their columns, so restriction commutes with the advance and with products; all rooted profiles and their \(\mathbf h\)-reads restrict exactly. The column at \(j\) is now zero, so moving \(j\) to the physical end, keeping the other rows in their relative order, preserves strictness and all rooted outputs. There add \((\delta/\beta_j)\mathbf e_j\mathbf h^{\mathsf T}\). By the [one-read upgrade](../erk16-width25-eighth-nine-uniform-zero-pool-complete/README.md#3-restore-order-fifteen-and-apply-the-paid-rank-jump), this gives a genuine strict tableau of order at least fifteen: no rooted vector through size fourteen changes, and the single possible size-fifteen unary discrepancy is repaired.

The literal axis \(\mathbf e_j\) is still in \(E_8\), the final row has nonzero weight and clock one, and \(F_7\) vanishes there by (1). The paid scalar moments and grade-eight weighted pure tests are inherited by deletion and unchanged by the update. The [paid grade-eight forward rank jump](../erk16-literal-terminal-jump-forward-payment/README.md) therefore forces \(f_8-f_7\ge2\) in the shortened upgraded tableau. But before permutation and update the original one-dimensional quotient \(F_8/F_7\) on the crop surjects onto the quotient after restriction, and both subsequent changes preserve those low spaces. Thus \(f_8-f_7\le1\), a contradiction.

## Exact replay boundary

The two-port integrals already have the exact standard-library replay in the linked zero-pool proof. The companion replay.py verifies the three-site identities (6) and the single-label moment obstruction. The support, rank, and order arguments are proved above. No numerical scan, fixed quadrature grid, or new Lean theorem is used.

    python3 -B replay.py | diff -u expected.txt -
