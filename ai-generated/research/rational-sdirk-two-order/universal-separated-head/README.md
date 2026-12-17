# A separated quadrature head gives the sharp SDIRK leading term over all paid rings

**Theorem (written).** For every positive integer \(p\) there is an exact ordinary rooted-tree order-\(p\) strict SDIRK tableau with common diagonal \(1\) over \(A_p=\mathbb Z[1/p!]\), of width
\[
                        p^2/8+O(p^{5/3}).
\]
The same tableau base-changes to every nonzero commutative unital ring with \(p!\) a unit. Its cleared next bush defect is a unit. For the minimum restricted to unit diagonals, the [Lean-certified nonsingular word floor](../../../lean/RKCert/ReviewedNative/NonsingularACWordStageFloor.lean) gives the matching leading constant \(1/8\) over each such ring. The [one-lift-ahead refinement below](#improved-remainder-one-lift-ahead-probes) lowers this to \(O(p^{3/2})\) on the same domain; the [expiry schedule](#vary-the-depth-and-refresh-only-at-expiry) gives the explicit coefficient \(2\sqrt2/3\). All upper bounds here are written constructions.

The change is to separate scalar quadrature from the chronological weighted pivots. Prescribe each late pivot's weight to be \(1\), and solve the residual scalar moments on a large unrelated head. Nearly all its apparent width is paid by literal virtual copies. The two mixed sample banks are genuinely new old-prefix stages with zero old output, not extra weighted quadrature sites.

## 1. A literal two-order lift with unrelated head weights

The old tableau has common diagonal \(1\), ordinary order \(P=t-2\ge1\), and a linear decoder \(D_q\) for normalized elementary columns of trees through size \(q\), with \(\lfloor(t-1)/2\rfloor\le q\le P\). For a rooted tree \(u\) write \(u!=|u|\prod_{v\text{ child of }u}v!\), and let \(N_u\) be its stage column normalized by \(\prod_v v!\). Its scalar model is \(X^{|u|-1}\); unary extension has column \(|u|AN_u\). Let \(I,J,J^*\) be the paid polynomial integrals on \([0,1]\), \([0,X]\), \([X,1]\). Put \(a=t-q-1\).

Take \(t+1\) **head** rows at clocks \(0,\ldots,t\). After the entire head, append one block of \(a\) **pin** rows at \(\eta_k=2-2k,\ 1\le k\le a\), in reverse index order, with weight \(1\) each. For the head, solve the \(t+1\) scalar moments of degrees \(0,\ldots,t\) by the head-only Vandermonde: subtract the prescribed pin reads from \(1/(j+1)\) for \(j<t\), and from \(0\) for \(j=t\). There is no integration or division by \(t+1\). Head differences and pin differences within their own groups are units: \(1,\ldots,t\) are paid and \(2|k-k'|\) has only paid factors. In particular head \(0\) can and does coincide with pin \(0\). The actual physical weights of the head need not be units or even nonzero.

Prescribe each head's full row into the old prefix, with diagonal \(1\) and no taps to other new head rows, so its **true** local purity is at least \(q+1\). The head feed can be built by the real decoder below or can be a literal copy of such an old row. Both requirements mean only actual stage reads, not a scalar assertion on higher children.

Write \(P_j=\prod_{1\le k\le j}(X-\eta_k)\) and \(L_f=(w_i f(c_i))_i\) over the new rows, with each physical coordinate included even at equal clocks. For the strict part \(S\) of the new block solve just
\[
                          L_{P_j}S=-L_{P_{j+1}}/(j+1)
                         \quad (0\le j<a).
\]
For an early head donor this is a square monic-basis evaluation solve in the \(a\) late pin taps, since each pin weight is \(1\). For the donor pin \(\eta_k\), solve the first \(k-1\) rows in the \(k-1\) later taps; the remaining equations hold because their left and right polynomials vanish at the appropriate pin clocks. Thus no head–pin or old–new separation is used, and the prescribed head is untouched. Put \(B=1+S\), with \(1\) the identity matrix. On these monic basis polynomials the adjoint representative is \(G P_j=P_j-P_{j+1}/(j+1)\). The leading coefficients give
\[
                     h_j=J^*(X^j)-G(X^j),\qquad
            h_0=0,\quad \deg h_j\le j-1\quad (1\le j<a).
\]
In fact the coefficients of degrees \(j+1,j\) in \(J^*P_j-GP_j\) cancel: for the latter write \(s_j=\sum_{k\le j}\eta_k=j(1-j)\), so \(s_j/j-1-s_{j+1}/(j+1)=0\). The constant at \(j=0\) cancels by \(\eta_1=0\). Then change to the power basis.

Let \(T\) evaluate at the new clocks. Start the new-old feed \(U\) on the pins with \((TJ-BT)D_q\); on the head keep the actual prescribed feed. On each old tree \(v\) of size \(\le q\) the two choices agree: the prescribed head's local unary test is \(J(X^{|v|-1})\) there, and its own correct diagonal contribution is \(X^{|v|-1}\) evaluated there. Therefore the replacement preserves the low identity on the entire new block. Use the right inverse of \((L_{X^j})_{0\le j<a}\) supported on the pins (their unit Vandermonde) to correct \(U\) only on those rows, so that
\[
                      L_{X^j}U=(b_0\odot h_j(c_0))^\intercal
                        \quad (0\le j<a).
\]
This correction kills every old \(N_v\) of size at most \(q\): the initial left read there is \(I(h_jX^{|v|-1})\) by the genuine adjoint and the degree-\((t-1)\) quadrature, and the desired right read is the same by the old ordinary order. The quadrature degree used in this comparison is at most \(j+|v|\le t-2\), the old-tree cost at most \(|v|+j-1\), and \(h_0=0\). Hence every new row is now locally pure through \(q+1\), by induction on rooted size for all unary inputs and their products. The entire old prefix and every head row are unchanged in that correction.

For a tree of size at most \(t\), all children of size at most \(q\) are handled by this local purity and the quadrature. Otherwise there is exactly one child \(v\) of size \(m>q\); let \(j\) be the sum of its siblings' sizes, so \(j<a\). The old-feed term of its weighted read is \(m I(h_jX^{m-1})\), paid because the old cost is at most \(m+j-1\le P\), with \(h_0=0\). The \(B\)-term is \(m L_{G(X^j)}N_v^{\rm new}\). Its monomials of degrees at most \(j+1\) are actual reads of \(v\) with extra leaf children, all of size at most \(t\) and with largest root child of size smaller than \(m\). Strong induction on that largest size makes this term \(mI(G(X^j)X^{m-1})\). The sum is
\[
                 m I(J^*(X^j) X^{m-1})=1/(m+j+1).
\]
These are the actual ordinary conditions, with arbitrary head weights and possible equal clocks; no high-stage scalar model was used. All primitive degrees needed are paid. The new output is supported on the new quadrature, not on the old weights. Its degree-\(t\) moment is \(0\), so the cleared next bush reads \((t+1)\cdot0-1=-1\); this remains nonzero in every nonzero coefficient ring. The construction can equally use a nonterminal lift with this same exact-order choice.

## 2. Pay a higher decoder entirely inside the old prefix

Fix an actual old order-\(P\) tableau. For requested size \(d\le P\), the old data for \(N_u\), \(|u|\le d\), supply \(I(X^j f)\), \(0\le j\le r=P-d\), with \(f=X^{|u|-1}\). Indeed each of these is a paid tree \(u\) with \(j\) leaf children added at its root. If \(2d-1\le P\), the ordinary size-\(d\) Hilbert matrix gives the decoder (its Cauchy determinant and inverse use only paid primes). Otherwise put \(h=d-r-1>0\).

For \(h\) probe clocks \(u_i\) consider the square coefficient matrix \(M(u)\) on \(\mathcal P_{d-1}\) of the \(r+1\) moment rows followed by the \(h\) evaluations. The coefficient of \(\prod_{i=1}^h u_i^{r+i}\) in its determinant is the signed size-\((r+1)\) Hilbert determinant, a unit since \(2r+1\le P\). The separate degrees are at most \(d-1\). Choose one integer tuple with nonzero determinant, using the finite \(d\)-point grid over \(\mathbb Q\). There are finitely many primes \(q'>p\) dividing that value in \(A_p\). At each of these primes use the same nonzero coefficient and grid to choose a good residue tuple, and lift them to one integer tuple by CRT. The two determinants generate \(A_p\): no maximal ideal contains both. Combine their two adjugate solves by a Bézout identity between the determinants. This is one exact linear decoder at size \(d\), with neither determinant inverted singly. There is no unit separation assumption for the probes, or for any pair between their clocks and the future quadrature.

With an already true decoder \(D_{d-1}\), each probe is an actual row at its chosen clock \(x\), using the strict old feed \(E_x(J-\mathrm{id})D_{d-1}\) and its own diagonal \(1\) (where \(E_x\) is evaluation). On each smaller child this is the correct scalar primitive after adding its own true low contribution, inducting on the child size; hence the new row is locally pure through \(d\). Append both banks before making the size-\(d\) decoder, and give each probe **zero current old output**. All earlier stage equations and the old output reads at every tree are unchanged, since old rows do not read the appended rows. Thus the expanded old prefix still has order \(P\), and the moment payment just used remains valid at every subsequent depth. Earlier probe rows are never changed, and in the final two-order lift these banks are old rows, not protected head rows. All coefficients so far are in \(A_p\).

Once a final decoder \(D_D\) is available in this expanded prefix, the same row rule builds genuinely pure fresh quadrature head rows through size \(D+1\). A virtual copy of an existing such row copies precisely all of its strict old coefficients and uses its own diagonal \(1\); it does not also copy the original's diagonal as an old tap. It has no new-head tap. By induction on tree size its stage reads agree with the original for **every** tree, regardless of the grade through which either is pure. After the lift, redirect all later taps to the original, transfer the new quadrature weight there (not the obsolete old output weight), and delete the copy. The original physically precedes every new consumer, so all redirects remain strictly lower, the old stage equations are unchanged, and all weighted tree reads and clock moments are identical after folding. Existing old probes need not be kept zero in later steps for this argument, but the schedule never selects one for a quadrature head.

## 3. A common residue-class refresh count for both parities

Write \(p=2N+\epsilon\), \(\epsilon\in\{0,1\}\). Set \(L=\max(1,\lfloor p^{1/3}\rfloor)\), \(n_0=L+2\). Start from the order-one seed \((A,b)=(1,1)\) if odd, or the order-two diagonal-one seed with lower entry \(-1\) and weights \((1/2,1/2)\) if even. Their cleared next bushes are units. Up to \(n=n_0-1\) (or all the way for a small target), use the two-order lift above with \(t=2n+\epsilon\), \(q=\lfloor(t-1)/2\rfloor=n-1+\epsilon\), only the Hilbert decoder and all-fresh independent head. This uses \(O(L^2)\) stages before the main range. No prior sharp construction is an input.

For each \(n_0\le n\le N\), take \(t=2n+\epsilon\), \(P=t-2\), \(d_0=n-1+\epsilon\). Starting from the paid Hilbert decoder at \(d_0\), buy the actual depths \(d=d_0+k,\ 1\le k\le L+1\) in the expanded old prefix. Here \(r=n-1-k\ge0\), \(d\le P\), and \(h=2k+\epsilon-1\); the count is exactly \(2(L+1)(L+1+\epsilon)\) zero-output probes. For the two-order lift use \(q=d_0+1=n+\epsilon\), which is the first new paid depth, so \(a=n-1\). For fresh quadrature head rows use the last paid depth \(q+L\), making them genuinely locally pure through \(q+L+1\).

Maintain one physical representative of every integer head label \(x\in\{0,\ldots,t\}\). At the first main lift make all these representatives fresh. Thereafter make the two new labels fresh and refresh any already existing \(x\equiv n\pmod L\); otherwise use and then fold a virtual copy of its last representative. A label born in main step \(m\) remains usable at step \(n\) whenever \(n-m\le L\), since \(q_n+1\le q_m+L+1\). Its age before its first refresh is at most \(L\), and subsequent regular refreshes are exactly \(L\) apart. No purity of a refreshed predecessor, a probe, or a pin is assumed. More than one physical old row can legitimately have a given numerical clock, but the head-only quadrature lists each integer label once. Thus the full head of \(t+1\) unit-separated labels pays all scalar moments even close to characteristic \(p+1\), while the unrelated fixed pins always have unit physical weights.

After the first main step, at most \(2+\lceil(t-1)/L\rceil\) head rows per lift are physical additions; the earlier labels are exactly \(0,\ldots,t-2\). Together with the \(n-1\) pins and the probes, and including the first head and the bootstrap, the final width is at most
\[
 \sum_{n=n_0}^N(n-1)+O\!\left(L^2+\frac{p^2}{L}+pL^2\right)
              =p^2/8+O(p^{5/3}).
\]
The \(a\) pins always remain distinct physical rows after folding, including the pin at zero that coincides with the head label zero. No inversion of a head weight, mixed determinant separately, or head–pin difference appears anywhere. The normalized order identities, and the cleared unit next-bush defect, base-change from \(A_p\) to every paid coefficient ring.

## Exact sanity replay

Run the standalone [Python replay](replay.py) with no arguments (orders \(1,2,8,\ldots,13\)), or give it a list of orders. It implements the localized rational coefficient solves and nonunit mixed determinant Bézout combinations, the actual pin-column and old-feed equations, the clock coincidences, and the physical copies and refreshes. Its separate integer-scaled rooted recurrence checks every order condition, all marked pure reads through the target, and the next bush. The six main sanity orders give:

| Order | Physical width of this replay | Ordinary conditions | Local purity checks | Folded head copies |
|---:|---:|---:|---:|---:|
| 8 | 49 | 200 | 1,358 | 0 |
| 9 | 62 | 486 | 3,625 | 0 |
| 10 | 77 | 1,205 | 3,812 | 5 |
| 11 | 97 | 3,047 | 10,595 | 5 |
| 12 | 108 | 7,813 | 10,709 | 10 |
| 13 | 134 | 20,299 | 29,007 | 11 |

The order-ten tableau also passes the independent recurrence after actual reduction modulo \(121\), with two final head weights zero modulo \(11\). This is an exact test of the unit next-bush witness even when \(p+1\) is nonunit. The replay uses deliberately simple finite schedules; these widths are not small-order upper records.

## Improved remainder: one-lift-ahead probes

**Written all-ring refinement.** The separated-head construction improves to exact ordinary strict SDIRK order \(p\), diagonal \(1\), over \(\mathbb Z[1/p!]\) and every nonzero commutative unital ring with \(p!\) a unit, with
\[
                    s\le p^2/8+\sqrt2\,p^{3/2}+O(p).
\]
This is a one-sided upper correction. It does not supersede the tighter field coefficient and is not a Lean theorem.

**Literal next data.** Keep the separated-head quadrature, physical pin solves, high-child induction, and residue-class refresh unchanged. Write \(p=2N+\epsilon,\ t_n=2n+\epsilon,\ P_n=t_n-2\). Fix a positive integer \(L\), enter the main range at \(n_0=L+2\), and put \(q_n=n+\epsilon\), \(D_n=q_n+L\). The first main lift buys the highest paid decoder through \(D_{n_0}\) by the original \(L+1\) double-bank preparations. This is the only time the telescoping list of intermediate depths is needed. The first \(q_{n_0}\) coefficient-form rows of the highest decoder already give a genuine decoder of size \(q_{n_0}\): lower-degree input models have zero higher coefficients.

Immediately **before** applying the weighted lift at step \(n<N\), the old prefix already carries its true highest decoder of depth \(D_n\). Choose both sample-clock tuples for the next moment/evaluation coefficient matrix of parameters
\[
                   P_{n+1}=t_n,\qquad D_{n+1}=D_n+1 .
\]
The tuples and their Bézout identity depend only on \(p,P_{n+1},D_{n+1}\), never on the as-yet-unbuilt output vector or on its local accuracy. Append the true two banks on the old prefix using the size-\(D_n\) primitive feed. They have local purity through \(D_n+1=D_{n+1}\). Their old output weights are zero; the subsequent weighted lift keeps them zero in its *new* output as well: only head and pin rows have output weights, folded copies transfer weights only to assigned head representatives, and no probe is ever such a representative, even if clock-equal. The stage equations of these future probes are now old equations and never subsequently change. All index reads are to those exact physical rows.

After finishing and folding the current lift, the old method for \(n+1\) has ordinary order \(P_{n+1}\). Its moment rows therefore use the actual newly constructed and folded weights, not the old weights used to construct the probes. Its sample rows are the literal two banks just prepared. The same adjugate/Bézout decoder directly gives degree cap \(D_{n+1}-1\) from this data, with no intermediate-depth assumption. Retain its first \(q_{n+1}\) coefficient rows for the two-order lift and use all rows for the fresh high heads and the following probes. Additional old probes, if appended before the lift, only pad these decoder rows by zeros. Since \(n\ge L+2\), each requested top depth is at most the ordinary order paying its moments. This is the entire chronological modification; no previously weighted row, virtual copy, or future donor is used as a sample before its true local grade.

**Fixed-depth count.** The future banks have \(h=2D_{n+1}-P_{n+1}-1=2L+\epsilon+1\) samples each. Thus the extra probe count is
\[
      2(L+1)(L+1+\epsilon) + (N-n_0)(4L+2+2\epsilon),
\]
if \(N\ge n_0\), with no bank built after the last lift. Apart from the first main head, fresh quadrature births are still at most \(2+\lceil(t_n-1)/L\rceil\) each; all other head sites are folded into old representatives. With the \(n-1\) pins per main lift and \(O(L^2)\) bootstrap, the bound is
\[
          s\le p^2/8+\frac{p^2}{4L}+2pL+O(L^2+p).
\]
Set \(L=\max(1,\lfloor\sqrt{p/8}\rfloor)\) to get the displayed coefficient. The rounded depth changes this bound only by \(O(p)\); the finitely many targets with no main lift use the prior all-fresh initialization. The next bush is still the same cleared unit \(-1\) (or the unit seed defect at \(p=1,2\)). Every coefficient continues to belong to \(A_p\), and the universal quantifier is by base change, not a uniform choice over infinitely many residue fields.

**Replay.** The shared runner adds the mode \(\texttt{--future-probes}\), taking depth \(2\) at the sanity orders so actual folding and a nontrivial future bank both occur. The complete default mode has exactly its former stdout. The new mode gives:

| Order | Width | Ordinary conditions | Pure-read checks | Folded copies | Consumed future probe counts |
|---:|---:|---:|---:|---:|---|
| 8 | 49 | 200 | 1,358 | 0 | none |
| 9 | 62 | 486 | 3,625 | 0 | none |
| 10 | 69 | 1,205 | 3,556 | 5 | 10 |
| 11 | 85 | 3,047 | 9,767 | 5 | 12 |
| 12 | 92 | 7,813 | 9,869 | 10 | 10, 10 |
| 13 | 110 | 20,299 | 26,239 | 11 | 12, 12 |

The order-ten case again checks the actual base change modulo 121, now with 3,556 local reads, and uses two final head weights that are zero modulo 11. The mathematical count uses the separately stated square-root depth, not the sanity depth.

## One spare evaluation gives a global paid decoder

**Rank extension over the paid integers.** Let \(A_p=\mathbb Z[1/p!]\) and \(1\le d\le p\). Let \(M_0\) be an \(m\times d\) coefficient matrix over \(A_p\) with \(m<d\), full row rank over \(\mathbb Q\) and over every residue field of \(A_p\). There exist \(d-m+1\) integer clock evaluations on \(\mathcal P_{d-1}\) which make the augmented matrix admit an \(A_p\)-linear left inverse. Thus a square deficit of \(h=d-m\) scalar reads costs only \(h+1\) true evaluations, not two banks of \(h\) each. The new clocks need not be separated from any other clocks.

For \(0\le k\le h\), maintain the following with \(k\) appended evaluation rows: full row rank \(m+k\) over \(\mathbb Q\), and rank at least \(m+k-1\) modulo every prime \(q>p\). The base holds by hypothesis. At each step choose a nonzero maximal minor over \(\mathbb Q\); its numerator has only finitely many prime divisors, so the actually deficient primes form a finite set. At each such \(q\), the evaluations at \(0,\ldots,d-1\) span the \(d\)-dimensional row space by the unit grid Vandermonde. Since the current rank is \(m+k-1<d\), an evaluation outside the current row span exists. Choose a residue clock giving such an evaluation at each deficient prime and combine the choices by CRT. If \(k<h\), also choose a lift of that CRT clock giving an independent evaluation over \(\mathbb Q\): any \(d\) different integers in its residue class give a Vandermonde basis, and the old rational span has dimension \(m+k<d\). At a deficient prime the new rank goes up by one; elsewhere even no growth would leave a deficit of at most one. This proves the induction.

At \(k=h\) the square matrix has rank \(d\) over \(\mathbb Q\) and loses at most one rank at any residue. Apply the same finite-prime CRT choice once more, now with no rational rank growth required. The resulting matrix has rank \(d\) everywhere. For each residue the \(m\) initial rows are still independent, so some \(d\)-row minor containing them all is nonzero at that residue. The determinants of these minors generate the unit ideal of \(A_p\). Choose a Bézout combination of their determinants equal to \(1\), and sum their adjugate coefficient solves, composed with their respective selections of the data. This is an actual left inverse, with no individual determinant divided by. The statement needs no residual-field chosen global unit.

Without the extra evaluation this fails for general moment rows: in \(A_2=\mathbb Z[1/2]\), the row \((31,3)\) is unimodular, but its completion by \((1,x)\) has determinant \(31x-3\). This cannot be a unit even if \(x\in A_2\), since units reduce modulo \(31\) to \(\{\pm 2^j\}\), not containing \(-3\). This example does not assert an obstruction for the particular Hilbert moments of the SDIRK construction.

### Apply it to the all-ring separated-head schedule

For an old order \(P\) and a decoder size \(d\le P\), start with the \(m=r+1=P-d+1\) genuine old moment rows on \(\mathcal P_{d-1}\). If \(m\ge d\), use the ordinary paid dense decoder as before. Otherwise their first square size-\(m\) minor is the Hilbert determinant with largest denominator \(2m-1\le P\). It is a unit in \(A_p\). The rank-extension lemma therefore pays the \(h=d-m=2d-P-1\) evaluation deficit with \(h+1\) genuine probes. They all use the **same** already earned size-\((d-1)\) decoder to build their actual pure rows through size \(d\); the CRT selection is on rows of the coefficient matrix, not a chronological bootstrap using yet-unearned sample data. These physical rows are appended in the old prefix with output weight zero, exactly as in the previous proof.

The [fixed-depth coefficient-one proof](https://github.com/dzhang314/RKResearch/blob/b170e1446e759e7440687e7979a7ed1e2aff6ab4/ai-generated/research/rational-sdirk-two-order/universal-separated-head/README.md#apply-it-to-the-all-ring-separated-head-schedule) remains available at its original commit and in the shared replay's `--rank-repair` mode.

### Vary the depth and refresh only at expiry

**Refined written bound.** With the same one-surplus global decoder the all-ring diagonal-one exact ordinary construction satisfies
\[
                     s\le p^2/8+\frac{2\sqrt2}{3}p^{3/2}+O(p).
\]
The subleading coefficient is an upper bound, not a matching lower coefficient.

Use \(t_n=2n+\epsilon\), \(P_n=t_n-2\), \(q_n=n+\epsilon\) as before. Start the main range at \(n=3\) with \(L_n=\lfloor\sqrt n\rfloor\) and highest size \(D_n=q_n+L_n\), so \(D_n\le P_n\). The first lift buys its successive protected probes by the ordinary same-lift construction with \(L_3=1\). Thereafter the preceding lift's one-surplus bank always has true local purity through \(D_{n-1}+1\), paid by the preceding highest decoder. A non-jump step has \(D_n=D_{n-1}+1\), so this is its top decoder. At each perfect-square step, \(D_n=D_{n-1}+2\); the actual old bank then first gives \(D_n-1\), and one same-prefix bank of \(2L_n+\epsilon+2\) real additional zero-output probes gives the last size \(D_n\). The ordinary moment rows come from the finished old tableau in both solves, because newly appended probes have zero old weights. Build the next pre-birth bank only after reaching the current highest decoder. Neither kind of probe is ever a weighted head representative. The two-order Newton lift, folding identity, and cleared next-bush defect therefore do not change. The one-lift-ahead bank charges \(2L_n+\epsilon+2\) at each nonterminal birth \(n\); the extra square-step charges sum to \(O(p)\), since \(\sum_{k^2\le N} k=O(N)\).

A fresh output-head label at step \(m\) is genuinely pure through \(q_m+L_m+1\), so keep folding its copies until step \(m+L_m\) inclusive, and only refresh it at \(m+L_m+1\). New labels still enter when first required by the head-only quadrature. No limit on the number of fresh heads *within one lift* is needed: a burst merely replaces virtual copies at the same fixed integer head grid. Each completed life interval \([m,m+L_m]\) is charged exactly once, and throughout it \(L_n\le L_m+1\): indeed \(m<(L_m+1)^2\) and \(m+L_m<(L_m+2)^2\). Thus \(\sum_{n=m}^{m+L_m}1/L_n\ge1\). There is at most one unfinished interval per integer label. Summing across labels bounds the number of physical head births by
\[
                   (p+1)+\sum_{n=3}^N (t_n+1)/L_n.
\]
Since \((t_n+1)/\lfloor\sqrt n\rfloor=2\sqrt n+O(1)\) and \(2L_n+\epsilon+2=2\sqrt n+O(1)\), after the \(n-1\) pins per main lift the combined overhead is at most \(4\sum_{n=3}^N\sqrt n+O(p)=(2\sqrt2/3)p^{3/2}+O(p)\). For \(N<3\), use only the all-fresh initializer. All operations take place over \(A_p\) before base change to a paid ring.

The shared replay's \(\texttt{--expiry-depth}\) mode uses the actual \(L_n=\lfloor\sqrt n\rfloor\) schedule at both parities, with no forced small-order jump. At order eight or nine the real jump at \(n=4\) consumes the previous bank of size four or five and additionally buys a true six- or seven-probe bank at the highest depth. At orders ten and eleven the first head representatives actually expire at \(n=5\), after a fold at \(n=4\); the replay records seven or eight physical refreshes. The same order-ten tableau again passes modulo \(121\). Widths for orders \(6,\ldots,13\) are \(24,32,39,49,58,70,71,84\); they only check the proof mechanisms.

### One fixed deep decoder per block

**Sharper written bound.** The same diagonal-one construction has exact
ordinary order \(p\) and uses at most
\[
  \frac{p^2}{8}+\frac{\sqrt 2}{3}p^{3/2}+O(p)
\]
stages over \(\mathbb Z[1/p!]\), hence over every nonzero commutative
unital ring in which \(p!\) is a unit. The saving comes from using a
deeper decoder for the weighted lift itself, not just for creating head
rows.

Write \(p=2N+\epsilon\) and \(t_n=2n+\epsilon\). Use the same seeds
and the ordinary all-fresh Hilbert lifts for \(n<5\). At the start
\(m\ge5\) of a block take
\(B=\min(\lfloor2\sqrt m\rfloor,N-m+1)\).
The old tableau has order \(P=t_m-2\). Start from its Hilbert decoder of
size \(d_0=m-1+\epsilon\) and buy successive one-surplus banks up to
\(D=d_0+B\). Since \(B\le m-1\), all these sizes are at most \(P\).
At size \(d_0+k\) the additional cost is \(2k+\epsilon\) physical
zero-output stages, so the total decoder cost is \(B(B+1+\epsilon)\).

Use \(q=D\) at **every** lift \(n=m,\ldots,m+B-1\). This is legal:
\(\lfloor(t_n-1)/2\rfloor\le D\le t_n-2\). Build every head label
fresh at the first lift. Thereafter build only the two new integer
labels, and fold each other virtual head row into its representative
from the same block, which is pure through size \(D+1\). The decoder
is the original linear map on its physical prefix, padded by zeros on
new coordinates. Reassigning the output weights does not affect any old
stage vector or that fixed linear map; the original bank's moment rows
are not recomputed from the new output. Folding deletes only newly
introduced virtual copies, never any of the decoder's physical inputs.
The causal order proof, pin equations and unit next-bush defect are
therefore the same as in the separated-head lift.

The pin width is \(t_n-D-1=2n-m-B>0\). Relative to \(n-1\) pins
per lift, the saved width across the block is \(B(B-1)/2\).
The fresh head width is \(2m+\epsilon+1+2(B-1)\); adding the
decoder cost and subtracting the pin savings gives
\(2m+B^2/2+O(B)\) above the pin baseline. For a full block,
\[
  2m+B^2/2 = 2B\sqrt m+(2\sqrt m-B)^2/2
             \le 2B\sqrt m+1/2.
\]
Summing the first term is bounded by \(2\sum_{n\le N}\sqrt n\).
The final truncated block costs \(O(N)\), and the sum of the
linear remainders is also \(O(N)\). The pin baseline is
\(N^2/2+O(N)\); the excess is at most \((4/3)N^{3/2}+O(N)\).
Substitution gives the stated coefficient.

The [shared replay](replay.py) option `--block-reuse` uses the
same physical lift and independent rooted recurrence. The two-block
test `--block-reuse --block-cap=2 14 15` exercises both parities,
both a folded interior lift and a block refresh, and base change
modulo 289. The cap is for the finite replay, not the asymptotic
estimate. This sharper upper bound is not a Lean certificate.

### Prescribed unit diagonals

**Written corollary.** For every positive \(p\), every nonzero commutative unital ring \(R\) with \(p!\) a unit, and every prescribed \(\gamma\in R^\times\), there is a lower triangular, common-diagonal-\(\gamma\) tableau of exact ordinary order \(p\). The written retained-decoder bound remains
\[
  s\le p^2/8+(\sqrt2/3)p^{3/2}+O(p).
\]
The construction has literal output moment \(b^{\mathsf T}c^p=0\), so its cleared next bush defect is \(-1\). This is a written corollary of the retained-decoder construction above, not a generalization of the [Lean diagonal-one theorem](https://github.com/dzhang314/RKResearch/blob/313df162047fcba7d4ce3bdef92af79f70d1464f/ai-generated/lean/RKCert/ReviewedNative/SDIRKPaidRingLeading.lean).

**Transfer of the actual lift.** Work over \(A_p[g,g^{-1}]\), \(A_p=\mathbb Z[1/p!]\), then specialize \(g\) to \(\gamma\) by the paid integer map. Keep the same integer head \(0,\ldots,t\) and the same old probes. Put the single late pin block in reverse index order with
\(\eta_k=1-(2k-1)g\), \(1\le k\le a=t-q-1\), and physical pin weights one. A pin difference is a unit \(2(i-j)g\); the head-only Vandermonde is unchanged. No difference between a head, a pin, a probe, or an old row is inverted. Solve the same triangular strict pin equations \(L_{P_j}S=-L_{P_{j+1}}/(j+1)\), \(P_j=\prod_{k\le j}(X-\eta_k)\), where \(L_f=(w_i f(c_i))_i\). The physical new block is now \(B=gI+S\). Its adjoint is
\[
 G(P_j)=gP_j-P_{j+1}/(j+1),\qquad
 h_j=J^*(X^j)-G(X^j),\qquad J^*f(X)=\int_X^1 f .
\]
The pin sums \(s_j=j(1-jg)\) give \(s_j/j-g-s_{j+1}/(j+1)=0\) for \(j\ge1\); hence the top two coefficients cancel, and \(\deg h_j\le j-1\). At \(j=0\), \(g+\eta_1=1\) gives \(h_0=0\). All divisions are by the same paid integers or the unit pin and head determinants. The pin-only correction of the old feed, low-child purity, and actual high-child induction therefore use exactly the previous degree inequalities.

A fresh head or old probe uses its own diagonal \(g\) and old strict feed \(E_x(J-g\,\mathrm{id})D\). Probes retain zero old output during preparation; sample-bank selectors and their left inverses already lie in \(A_p\) and still work after scalar extension, since the old ordinary order pays the same monomial moments. A virtual head copies only its donor's strict row and uses its own diagonal \(g\); the same rooted recurrence proves equality on every tree, and the same causal fold preserves the weighted reads and degree-\(t\) zero moment. Head and pin counts, retained decoder, block depth, and expiry data all stay unchanged.

**Both initial parities.** Start with one row of diagonal \(g\) and give that row weight zero. For odd parity append a row at clock \(0\), with weight one. For even parity append three rows at clocks \(0,1,2\), with weights \(1/4,1,-1/4\). Each appended row has strict tap \(x-g\) to the original row, its own diagonal \(g\), and nothing else. These are respectively exact orders one and two; their next clock moments are both zero. The order-two case only needs \(2\) invertible. This adds at most two seed rows to the earlier count. All later orders still increase by two and the \(t\)-th moment target is literally zero (no inverse of \(t+1\)). Thus the nonzero cleared next bush survives every allowed specialization.

**Nonunit obstruction to these adjoints only.** Suppose \(2\) is a unit in \(R\), and a finite lower triangular new block \(B\) of common diagonal \(\gamma\) is required to satisfy, for its weights \(w\), clocks \(c\), and some scalar \(h\),
\[
  L_1 B=L_{1-X},\qquad
  L_X B=L_{(1-X^2)/2-h},\qquad L_1\mathbf1=1,\quad L_X\mathbf1=1/2.
\]
These are exactly \(j=0,1\) of the strong adjoint with \(h_0=0\), \(h_1=h\), when both degrees are used. If \(\gamma\) were a nonunit, reduce at a maximal ideal containing \(\gamma\), making the diagonal zero. The latest nonzero output weight has clock \(1\) by the first row identity; the second at that same coordinate gives \(h=0\) in this residue. If any nonzero output lies off clock \(1\), take its latest position. All later nonzero weights are at clock \(1\), so the two **left** reads there coincide by strictness and the zero diagonal. The difference on the right is \(-w_i(c_i-1)^2/2\), which cannot vanish. Thus every nonzero residue output is at clock \(1\), making the two prescribed scalar moments equal instead of \(1\) and \(1/2\). This contradiction needs no pin geometry or nonzero weight in the original ring. It does not forbid a different construction or an ordinary SDIRK tableau with a nonunit prescribed diagonal. It does not apply to a lift that has no \(j=1\) adjoint.

**Bounded sanity (not the proof).** The read-only overlay switches only the actual diagonal operations, pin abscissae, and parity seeds in the pinned replay. Exact rational orders \(1,2,3,4,12,13\) passed. At \(\gamma=2\), orders \(12,13\) had respectively 61 and 70 physical rows, 11 and 12 real folds, and passed the full independent rooted recurrence again modulo \(13^2\) and \(17^2\). No tracked runner changes.

### Centered head clocks reduce output-weight cancellation

The same written bound and exact ordinary order hold if at order
\(t=2n+\epsilon\) the head clocks are taken to be
\[
  \{2j:-n\le j\le n+\epsilon\}.
\]
Their nonzero differences are \(2k\) with \(1\le |k|\le t\), so
the head-only Vandermonde is still invertible over \(A_p\). They
add one label at each end at each lift. Keeping representatives
indexed by their numerical labels therefore gives the same folds
and stage count. The pins, retained decoder, and zero next-bush
moment are unchanged. Some head labels coincide with pin clocks;
the separated-head lift never inverts a difference between them.

Let \(\ell_j\) be the cardinal polynomials for the centered head
in physical clock coordinates. Each pin \(-2k\) is precisely one
head label. The head weights are therefore \(I_0(\ell_j)\) minus
the corresponding pin indicator, where \(I_0\) agrees with
integration on \([0,1]\) through degree \(t-1\) and sends \(X^t\)
to zero. For \(0\le y\le 1/2\), pair the factors at \(\pm k\)
in the product \(\prod_k|y-k|\); it is at most
\(y\,n!(n+\epsilon)!\). The cardinal denominators
\((n+j)!(n+\epsilon-j)!\) are at least \(n!(n+\epsilon)!\).
Consequently \(|\ell_j(2y)|\le y/|y-j|\), with the limiting
value at \(y=0,j=0\). Summing and integrating bounds the ordinary
quadrature-weight norm by \(1+H_{n+\epsilon}+H_n/2\), where
\(H_n\) is the \(n\)-th harmonic number. Since the absolute
leading coefficients in physical coordinates sum to \(1/t!\),
removing the top moment costs at most \(1/(t+1)!\). With \(a\)
unit-weight pins, the triangle inequality and its reverse give
\[
  \left|\|\mathbf b\|_1-2a\right|
       \le 1+H_{n+\epsilon}+H_n/2+1/(t+1)! .
\]
At the final lift of the retained-block construction \(a=n-1\),
so the output-weight norm is \(p+O(\log p)\).

For comparison, the original head \(0,\ldots,p\) extrapolates
to the same negative pins. At a negative clock \(-m\), \(m>0\),
its cardinal polynomial values have sign \((-1)^j\) and magnitude
\[
  |\ell_j(-m)|=\binom pj\binom{m+p}{p}\frac{m}{m+j}.
\]
The pin contributions thus add without cancellation in each
coordinate. The furthest pin has \(m=p-O(1)\); the sum over the
closer pins is bounded by a fixed multiple of the furthest
contribution, since the binomial coefficient decreases by at
least a factor four per two-clock step. The ordinary integration
contribution is only \(O(2^p)\), including the removed moment.
This gives \(\|\mathbf b\|_1=\Theta(8^p/\sqrt p)\) for the
original grid.

Run the shared replay with `--block-reuse --centered-head`,
or `--block-reuse --centered-head --block-cap=2 14 15`
for exact two-block tests of both parities, including base change
modulo 289. The rooted recurrence passed at orders 10–15 with the
same widths and fold counts as before. Independently rebuilding the
order-21 output weights and rounding each once to nearest binary53
(ties to even), then summing the stored values **exactly**, gives
\(\sum_i\widehat b_i-1\approx-1.01126\) on the original grid and
\(3.11514\cdot10^{-16}\) on the centered grid. This isolates storage
of the output weights. It says nothing about rounding the stage
matrix, arithmetic inside a step, or accuracy of an ODE solve.

### Exact stability is independent of the head grid

**Claim.** The original and centered heads give the same exact rational stability function at every order \(p\) in the retained-block construction, including any common block cap. More generally the two instantiations may use any admissible head grids with the same scalar moment functional through degree \(t\) at each target \(t\), common pins and block partition, and common decoder-bank choices. Within each block all literal or virtual head rows must use the same frozen decoder that is used in the weighted lift. This is a written algebraic identity, not an inference from sampled amplifications or a statement about rounded or nonlinear methods.


**Single-lift moment transfer.**

Work over the paid coefficient ring with formal \(v=z/(1-z)\). For a diagonal-one tableau define the scaled scalar stages \(y=(I-v(A-I))^{-1}\mathbf1\); this is a finite polynomial vector. The stability function is \(R(z)=1+v\,b^{\mathsf T}y\), so the desired assertion is the invariance of the \(f=1\) read in the following moment family:
\[
    \mu(f)=\sum_i b_i f(c_i)y_i .
\]
An append does not affect earlier entries of \(y\), independently of any change to output weights.

At one lift of target \(t\) use decoder length \(q\), and write \(a=t-q-1\). Let \(y_0,\mu_0\) denote the actual old scaled stages and actual old output moments, with any already appended zero-output probes included. On the new head and pin coordinates, before folding, write \(U\) for the corrected old feed, \(S=B-I\) for the strict new block, and \(L_f=(w_i f(c_i))_i\). Thus
\[
    y_+=\mathbf1+v U y_0+v S y_+,\qquad
    \mu_+(f)=L_fy_+ .
\]
Put \(P_j=\prod_{k=1}^j(X-\eta_k)\), \(P_0=1\). The actual adjoints are
\[
     L_{P_j}S=-L_{P_{j+1}}/(j+1),\quad
     L_{P_j}U y_0=\mu_0(h(P_j)),\qquad 0\le j<a,
\]
where \(h(P_j)=J^*P_j-G(P_j)\), \(\deg h(P_j)\le j-1\), and \(h(P_0)=0\). Here \(G\) and \(h\) depend only on the common pins. These adjoints immediately give the descending recurrence
\[
 \mu_+(P_j)=\mathcal I_t(P_j)
      +v\,\mu_0(h(P_j))-\frac{v}{j+1}\,\mu_+(P_{j+1}),\qquad j<a,
\]
where \(\mathcal I_t\) is the scalar quadrature functional through degree \(t\): \(\mathcal I_t(X^i)=1/(i+1)\) for \(i<t\) and \(\mathcal I_t(X^t)=0\). Equivalently, \(L_{P_i}S^k=(-1)^k i!L_{P_{i+k}}/(i+k)!\) for \(i+k\le a\), then zero.

The two terminal readouts are \(f=P_a\) and \(f=XP_a\). Both vanish on every pin, and \(S\) has only pin rows, so \(L_fS=0\). Each head's uncorrected strict feed is exactly \(E_x(J-\mathrm{id})D\), with one common decoder \(D\) of length \(q\), padded by zero on coordinates outside its frozen prefix. The pin-only correction of \(U\) does not change this. A previously retained head has this same strict feed because it was originally born from that very \(D\); its virtual copy preserves the feed and uses its own identical diagonal. Define the polynomial \(F(X)=\sum_{k=0}^{q-1}(D y_0)_k X^k\), with coefficients in the formal \(v\)-polynomial ring. Then
\[
     \mu_+(f)= \mathcal I_t(f)+v\,\mathcal I_t(f(J-\mathrm{id})F)
                   \qquad(f=P_a,\ XP_a).
\]
In the second formula the product has degree at most \(a+1+q=t\), not \(t-1\). The specified top moment therefore matters, and no moment above degree \(t\) is used. The first formula is paid through degree \(t-1\). There is no head–pin separation assumption; a coincident pin contributes zero to either formula because of its \(P_a\) factor.

Consequently \(\mu_+\) on all \(f\) of degree \(\le a+1\) is determined by \(\mathcal I_t\), the pins, \(D y_0\), and the old \(\mu_0\) through degree \(a-2\) (no such reads if \(a\le1\)). Indeed \(P_0,\ldots,P_a, XP_a\) are a monic basis. If \(a=0\), the adjoint recurrence is empty and the two terminal formulas still hold. Each virtual head and its actual representative have the same clock and scaled response \(1+v E_x(J-\mathrm{id})D y_0\). Redirecting pin taps and transferring output to these representatives thus preserves every new \(\mu_+(f)\); the old weight vector is not retained as part of this new output. Equality of this moment family is an equality of polynomial responses, not equality of the two physical weight vectors or of their supports.

**Chronological induction, including odd parity.**

Let \(t_n=2n+\epsilon\). The common seeds at orders one/two give the start. At a block starting at \(m\) of length \(B\), the incoming order is \(P=2m+\epsilon-2\), and preparation starts from the Hilbert decoder of length \(d_0=m-1+\epsilon\). Its action on the scaled stages is a fixed Hilbert inversion of the actual incoming \(\mu_0(X^j)\), \(j\le d_0-1\). At each upgrade to depth \(d_0+k\) the newly appended zero-output probes have responses
\[
      1+v E_x(J-\mathrm{id})F_{\rm prev},
\]
where \(F_{\rm prev}\) is formed from the previous decoder's action. The enlarged old moment family has not changed. The upgraded decoder's action is the same prescribed linear combination of these probe responses and the old moments through \(P-(d_0+k)=m-1-k\), which is at most \(d_0-1\). Therefore all prepared decoder actions are head-grid invariant if the entering moment range has been earned. This uses the common exact matrix/left-inverse recipe; there is no assertion that differently chosen banks give the same decoder action.

Within the block \(q=d_0+B\) is fixed, is the length used for both lift and heads, and \(a_n=2n-m-B\ge m-B\ge1\) by the actual guard \(B\le m-1\). This increases by two on each step. The new recurrence's old moments through \(a_n-2\) are therefore already available. The polynomial \(F\) is **fixed within the block** because \(D\) reads its fixed closed prefix, whose scaled stage entries cannot change under appending or folding. Conversely \(\mu_0\) in the lower adjoints uses the **actual previous weighted output**, which does change with the lift.

At the last step \(n=m+B-1\), \(q=n+\epsilon\) and \(a_n=n-1\). Thus the outgoing range includes degree \(n\), which pays the next Hilbert action through \(n+\epsilon-1\) in both parities. In particular the extra \(XP_a\) read is needed to justify the odd case at this interface: relying only on \(P_0,\ldots,P_a\) would stop one degree too early. At the first step of the next block, its possible lower-adjoint old degree \(a_{n+1}-2\) is at most \(n-2\), since the new length is at least \(n+1+\epsilon\). This is also inside the range.

For a bootstrap lift \(n<5\), \(q=n-1+\epsilon\) and \(a_n=n\ge1\); all head rows are fresh and use that same \(q\)-decoder. The preceding bootstrap range \(a_{n-1}+1=n\) pays both the Hilbert action through \(n-2+\epsilon\) and the old adjoints through \(n-2\). The first bootstrap uses the literally identical seeds. The last bootstrap, if there is a main block, supplies at least the just-stated next block ranges. For \(p=1,2\) there is no lift and equality is immediate.

Induction now proves exact agreement of \(\mu(1)\) and hence \(R(z)\) for all matched orders and common caps. Nothing compares different block schedules, promises stability or small roundoff, or covers a different construction whose head donors come from different decoders or whose fresh feed has length greater than \(q\). No numerical checks are required for the identity.

### What centering does not fix

The [scalar one-step check](one_step_storage.py) compares the two
grids on \(y'=\lambda y\), starting from one. It solves the
triangular stage equations exactly with rational coefficients, then
with only the output weights rounded, and then with both the
stage matrix and output weights rounded. Finally it executes the
stored tableau in binary64 using accurate summation. This splits
the signed error into exact-method, output storage, stage-matrix
storage, and arithmetic increments without subtracting an unknown
ODE reference.

For the tested pairs at orders 10, 12, and 15, the two grids have
**identical exact stability functions**, not just equal amplification
at the sampled arguments. The check compares every coefficient after
writing the rational function as a polynomial in \(z/(1-z)\), using
strict nilpotence of \(A-I\). The common degrees are respectively
20, 25, and 31. At order 12 and \(h\lambda=-1/8\), the increment from storing the stage
matrix was about \(1.13\cdot 10^3\) on the original grid, compared
with \(-1.03\cdot 10^{-8}\) on the centered grid. Centering is not
a general remedy: at order 15 and \(h\lambda=-1/128\), the
centered tableau's output-weight storage increment was about
\(3.86\cdot10^{-15}\), but the stage-matrix storage increment was
about \(-3.55\cdot10^6\), even with exact arithmetic on the stored
coefficients. These are fixed scalar test steps, not a stability
region calculation or a claim about nonlinear ODE solves.

### Storage and execution in a residual representation

The [same-clock residual experiment](RESIDUAL-STORAGE.md) keeps the actual centered tableau and changes only coefficient storage and evaluation. It separates exact scalar storage error from binary64 arithmetic and compares both with simple nonlinear stage solves. The factored order-12 example is substantially less sensitive; the order-15 stress case remains unusable in these tests. The existing scalar replay and the generator’s default output are unchanged.

### Exact degree for the deterministic retained-block replay

**Written addendum.** In `replay.py`'s diagonal-one `--block-reuse` family, with either its original or centered head and any valid `--block-cap`, let \(p=2N+\epsilon\), \(M=\min(N,4)\). If the main blocks start at \(m\) and have length \(B\), then
\[
   \deg_v R=\epsilon+\frac{M(M+3)}2+\sum_{\rm blocks}(Bm+1),
   \qquad v=z/(1-z).
\]
This is also the pole order at \(z=1\) over \(\mathbb Q\). Source: replay SHA `d91fa7a7d25604f7fa5037467449ea643993654801c566729d74152b3535ec0a` at `d10b51a`, unchanged at `0ed3aa1`. The formula uses the replay's actual first repair choices and parity seeds. It is not asserted for another bank chooser, the native train with a separate terminal lift, or reductions of the coefficients to residue fields.

**Follow the last pin.** Write \(y=(I-v(A-I))^{-1}\mathbf1\), \(\mu(f)=b^{\mathsf T}f(C)y\), and \(r=\deg_v\mu(1)\). After each lift the unique stage of maximal \(v\)-degree is its last actual pin, of clock zero and weight one, so its degree equals \(r\). This will follow from the sharp bound below. If the incoming maximum has this property and its leading weighted coefficient is \(w\ne0\), then the leading moment coefficient is \(w f(0)\). The length-\(d_0\) Hilbert action on \(y\) thus has highest coefficient \(w K_{d_0}(X)\), with \(K_q=\sum_{i=0}^{q-1}(2i+1)(-1)^i L_i\) and \(L_i(1)=1\) the shifted Legendre polynomials. Its endpoint evaluations are \(K_q(0)=q^2,\ K_q(1)=(-1)^{q-1}q\).

Let \(a=t-q-1\ge1\) be the pin count, \(F(X;v)\) the action of the decoder used in both the head and weighted lift, and \(d_F=\deg_v F\). With the preceding head-moment notation,
\[
 \mu_+(1)=
 \sum_{j<a}\frac{(-v)^j}{j!}[\mathcal I_t(P_j)+v\mu_0(h(P_j))]
  +\frac{(-v)^a}{a!}[\mathcal I_t(P_a)+vI(P_a(J-\mathrm{id})F)] .
\]
The boundary integral is ordinary (\(X\)-degree \(\le t-1\)). Head stages have degree \(\le d_F+1\), and each pin's old-feed action before multiplication by \(v\) has degree \(\le\max(r,d_F)\), directly from its pin-only solve against the paid old moments and head-feed actions. Thus pin \(k\) in chronological order has degree at most \(\max(r+1,d_F+2)+k-1\). When the formula for \(\mu_+(1)\) attains this bound at \(k=a\), the maximum is unique: every older stage, head, and earlier pin has lower degree. A virtual head and its representative have identical scaled response, and folding transfers only head weight, never a pin.

**Bootstrap in both parities.** The even seed has degrees \(0,1\), with maximum at the zero clock. The odd order-one seed has a single degree-zero stage at clock one; its first lift uses \(q=1\), so only the constant Hilbert moment matters. For a bootstrap lift \(a=n<5,\ q=n-1+\epsilon\), there are no probes and \(d_F=r\). The seven boundary integrals \(I(P_a(J-\mathrm{id})K_q)\) are:
\[
\begin{array}{c|rr}
a&\text{even}&\text{odd}\\\hline
1&-&-1/6\\2&-5/12&26/15\\3&257/30&851/140\\4&16871/420&13208/315
\end{array}
\]
These follow by integrating \(P_a=\prod_{i=0}^{a-1}(X+2i)\) against the primitive-minus-identity images of \(K_1=1,\ K_2=4-6X,\ K_3=9-36X+30X^2,\ K_4=16-120X+240X^2-140X^3\). The last boundary term therefore raises \(r\) by \(a+1\). Including the two seeds and the final extra power of \(v\) in \(R=1+v\mu(1)\) gives the bootstrap degree \(\epsilon+M(M+3)/2\).

**First repair in a main block.** Here \(d_0=m-1+\epsilon,\ P=2m+\epsilon-2\); the first upgrade has \(m-1\) moment rows. The actual grid scan chooses \(0,0\) in the even case and \(0,1,0\) in the odd case (the last zero is the spare). Adding evaluation at zero pays the first \(m\) columns, with residual shifted Hilbert matrix \(1/(i+j+2)\), \(0\le i,j\le m-2\). For the odd extra column the next independent evaluation is at one: in the basis \(1,X,X(X-1)X^j\), the square minor reduces to the moment block for weight \(-X(1-X)\). The monic norm product has only paid factors: the shifted Jacobi polynomial of degree \(j\) has leading \(\binom{2j+2}{j}\) and squared norm \((j+1)/[(2j+3)(j+2)]\), by Rodrigues and \(j\) integrations by parts. Here \(2j+3\le P\). Hence the square is already full in every residue field and the spare scan can repeat zero.

At \(v\)-degree \(r+1\) the first repair's old moment data vanish, and the evaluations are those of \(w(J-\mathrm{id})K_{d_0}\). Its top action \(Z_1\) is a nonzero multiple of \(L_{m-1}\) in the even case (endpoint value \(-w d_0^2\) at zero). In the odd case it is \(\alpha L_{m-1}+\beta L_m\), where \(\sigma=(-1)^{m-1}\) and
\[
 \alpha=w(1-\sigma m-\sigma m^2)/2,\qquad
 \beta=w(1-\sigma m+\sigma m^2)/2.
\]
This exactly matches the zero moments and the endpoint values \(-wm^2,\ w(1-\sigma m)\), even with the duplicate spare. Each next upgrade removes one moment condition. Every square solve in the adjugate combination includes all its moment rows, so its action matches them on any data. Above degree \(r\) those moments are zero. The new top data are therefore those of \(Z_k=(J-\mathrm{id})Z_{k-1}\): it matches the literal evaluations and the zero moments, since transpose by \(J^\ast-\mathrm{id}\) costs at most one older moment. It is nonzero by its \(X\) leader. Thus the entry uses \(d_F=r+B\) with top polynomial \(Z_B\), and the expanded prefix has no stage above degree \(r+B\).

**Entry and held steps.** At entry \(a=m-B\). Its leading boundary factor is \(I(WZ_1)\), \(W=(J^\ast-\mathrm{id})^B P_a\). The two top coefficients of \(W\), at \(m,m-1\), are \(\lambda=(-1)^B a!/m!\) and \(\lambda m(m-1)\), since \(P_a\)'s next coefficient is \(a(a-1)\). The subleader of \(L_m\) is \(-m/2\) times its leader, so \(W\)'s \(L_{m-1}\)-coefficient is \((2m-1)^2\) times its nonzero \(L_m\)-coefficient. Nonvanishing follows in even parity; in odd parity the remaining test is
\((4m^2-1)\alpha+\beta=wm^2[2-\sigma(2m^2+2m-1)]\ne0\).
Thus entry adds \(B+a+1=m+1\) to \(r\) and uniquely reaches the final pin bound. Inside that block \(F\) is still frozen and the new pin count is \(a=m-B+2j\ge3\) at offset \(j\ge1\). Now \(r\ge d_F+2\), so the boundary term is lower. The \(P_{a-1}\) term uniquely gives degree \(r+a\) because its top old moment is \(w h(P_{a-1})(0)=w I(P_{a-1})\ne0\). Its strong adjoint vanishes at zero, and \(P_{a-1}\) is positive on \((0,1]\). This again reaches only the last pin. Summing the \(B-1\) internal increments gives \((B-1)m\), proving the block contribution \(Bm+1\).
