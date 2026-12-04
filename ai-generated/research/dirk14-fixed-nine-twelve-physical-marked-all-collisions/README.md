# Twelve individually marked rows are impossible, including every repeated-clock arrangement

Keep the first nine rows of the [signed real inlet](../dirk14-eleven-active-rough-weight-physical-order-eleven/README.md), and impose no restrictions on the other eleven rows or any output weights. For an order-fourteen completion in twenty stages, the number of physical rows with $b_i f_i\ne0$ **cannot be twelve**, regardless of repeated abscissae or sign cancellations. As in the [eleven-distinct-physical case](../dirk14-fixed-nine-all-eleven-distinct-physical-marked/README.md), the two zero-scalar discrepancies are
$$
\mathbf h\coloneqq A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3,\qquad
\mathbf f\coloneqq A\mathbf h .
\tag{1}
$$
This is an exclusion for a specific nine-row beginning, not a general twenty-stage lower bound. Neither the number of distinct abscissae alone nor the number of nonzero output weights is the physical count in this statement.

Call R the set of physical indices where $b_i f_i\ne0$, and d the number of distinct abscissae they occupy. Write r for the number of the five original rows $3,5,7,8,9$ in R and a for the number of original rows $2,4$ in R. The former five have pairwise distinct clocks, nonzero f and zero h. The latter two have the same clock u, opposite nonzero h, and different nonzero f. The only other original rows are 1 and 6 at $0,s$, with both discrepancies zero. Stage 5 also has clock s.

## 1. Distinct physical abscissae: a general two-discrepancy reduction

In fact, if the $N=11+m$ true marked entries lie at N different abscissae, for any $m\ge0$, then **h vanishes throughout R**. Let $P_R$ be the monic hull of its clocks. The scalar moments on $b_i f_i$ through degree nine give
$$
 b_i f_i=L(c_i)/P_R'(c_i)\quad (i\in R),\qquad \deg L\le m .
\tag{2}
$$
For a true stage vector of a tree of size $n\le10$, its values multiplied by L on R agree with a polynomial of degree at most $m+n-1$: this is the Vandermonde kernel from its marked moments of powers zero through $10-n$. These statements apply by linearity to (1).

If h is nonzero somewhere on R, its numerator has degree at most $m+3$, so at least eight distinct R-sites are h-active. Write q for the number of h-zeros in R; $q\ge r$. Only $r+a-m$ new physical rows outside R are available to support $b_i h_i\ne0$: their number follows by subtracting the $N-r-a$ new R-stages from eleven, and every old row outside R with nonzero f has zero weight. The total number of nonzero $b_i h_i$ entries is at most $11+a+r-q\le12$, since $a\le1$ for distinct R-sites. Its moments through degree ten force at least twelve distinct sites: otherwise every pooled h-marked weight vanishes, but at most $r+a-m\le6$ outside entries cannot cancel the eight distinct active R-sites. Thus there are exactly twelve distinct h-marked entries, $a=1,\ q=r$, and every new row outside R is h-active.

On those twelve h-marked sites, barycentric interpolation for the size-four discrepancy h gives genuine polynomials H, p of degrees at most three, four for h, f. These polynomials hold throughout R as well: on the $N-r$ common sites they give the same L-multiplied numerators as (2); $N-r>m+4$. In particular $r\le3$. The f-only sites and h-only sites are disjoint even as abscissae, since p is nonzero throughout R but zero at each h-only site. Let U, V be their respective monic hulls, of degrees r and $r+1-m$, and W the monic hull of common sites. On them the h-marked weights are barycentric with constant numerator $\beta\ne0$, whereas the f-marked numerator is L. Accordingly
$$
 LHV=\beta pU .
\tag{3}
$$
This holds first at the $11+m-r$ common sites, then identically since both degrees are at most $4+r$. Since H vanishes at all U-sites, write $H=UD$. Equation (3) gives $\beta p=LVD$. Dividing either marked row by its discrepancy now expresses every ordinary weight on the union as $\beta/[D(x)(UVW)'(x)]$. Here $D\ne0$, $\deg D\le3-r$, and the union has $12+r$ distinct sites. The only other possible contributions to scalar quadrature are old 0 and s. Testing it on $\{x(x-s)D(x)\}^2$ gives zero from the anchors and zero from the union by the barycentric rule through degree $10+r$ applied after removing one D. The integral of the square is positive. This proves the asserted h-vanishing and in particular $b_2=b_4=0$.

For $N=d=12$, the f-trace is also an ordinary quartic p on R **without** any h-activity assumption. Let F and G be the polynomials representing $Lf$ and $Lf^2$ there. The second discrepancy product has size nine, hence $\deg F\le5,\ \deg G\le9$. The identity $F^2=LG$ at twelve points is polynomial since both degrees are at most ten. If L is linear it divides F, giving f equal to the quartic $F/L$; if L is constant the very same identity forces $\deg F\le4$.

For this p the ordinary and marked moments imply the quadrature
$$
 \int_0^1 p(x)q(x)\,dx=\sum_{i\notin R}b_i p(c_i)q(c_i),\qquad \deg q\le9 .
\tag{4}
$$
Its possible nodes are old 0 and s plus at most $r-1$ new sites. There is one fewer site than in [the previous moment analysis, Step 2](../dirk14-fixed-nine-all-eleven-distinct-physical-marked/README.md). For $r=5$ the uniquely fixed quartic cannot use six sites including the anchors; for $r=4$ its four-anchor pencil cannot use five. For $r=3$ or $2$ the checked sextic-divisor minors rule out four sites including the anchors with even two old interpolation values. For $r=1$, the two-anchor rule is contradicted by positivity: (4) applied to $x(x-s)^2p$ has zero right-hand side and positive integral of $x(x-s)^2p^2$. The case $r=0$ has too few physical rows. This excludes $d=12$.

## 2. Exactly one doubled abscissa

If $d=11$, the f-marked weights pooled at the eleven sites give the nonzero barycentric row; it cannot be zero since ten sites are singletons. Average each stage vector at a site using these marked weights divided by their nonzero pool. Marked moments show that a size-n vector has polynomial *average* of degree at most $n-1$, exactly as for eleven singletons. For size $n\le5$, compare the polynomial average of its entrywise square, of tree size $2n-1$, with the square of its polynomial average. Both have degree at most eight and agree on the ten singleton sites. At the double they agree too; the difference there is the product of the two nonzero normalized weights times the square of the difference of the two entries. Hence the entries themselves agree. The same argument applies to homogeneous combinations such as h and f. Both have true polynomial traces H,p, not just pooled ones. Both original rows 2 and 4 therefore cannot occur at the double: their h-values differ. Thus $a\le1$.

If H is nonzero, at least eight R-abscissae have nonzero *pooled* h-marked contribution: at the double both f and h agree, and the f-marked pool is nonzero. At most $r+a-1\le3$ outside physical positions are available since $\deg H\le3$ and $r\le3$. Thus the h-marked moments again need twelve distinct h-sites. This is impossible. If the double is h-active, the physical count $12-r+(r+a-1)\le12$ loses one distinct site there. If the double is h-inactive, at least $r+1$ physical R-rows have zero h (there are at least r distinct zero sites), and the same count already gives at most eleven physical h-entries. So H vanishes throughout R. With both old repeated stages dead and the quartic p already established, (4) and the same short-quadrature cases exclude $d=11$.

## 3. All f-marked pools cancel

For $d\le10$, the zero-through-nine f-marked moments force every pool to vanish, so all occupied labels have multiplicity at least two, and $d\le6$. The product moments with f and h separately also vanish at each such label: after marking by the size-five f the remaining clock powers for those vectors reach five and six respectively. Thus in any pair the two f-values agree, the two h-values agree, and the *ordinary output weights* also sum to zero.

A scalar rule using at most seven distinct potential sites **including 0** cannot integrate every polynomial through degree thirteen. If Q is the monic hull of the at most six other sites, $xQ^2$ gives the contradiction, including when the actual weight at 0 vanishes.

* At $d=6$, all six are pairs. They all disappear from scalar quadrature and $a\le1$. The potential unmarked positions number $1+r+a\le7$, including 0. This is impossible.
* At $d=5$, there are at most two groups larger than pairs. The two global moments of the row $(b_if_i)f_i^2$ with powers 0 and 1 isolate those groups, since every other pair contributes zero. Within a triple, therefore, the f-marked weights have vanishing moments against $1,f,f^2$; Vandermonde on at most three f-values forces all pools at equal f to vanish. Thus only a quadruple, if present, can contribute an ordinary scalar weight. If $a\le1$, the unmarked positions plus that group give at most $1+r+a+1\le7$ potential sites including 0. If $a=2$, the u-group must be the unique quadruple (a triple would need f constant, since every individual f-marked weight is nonzero). The other four groups are pairs. The quadruple separately annihilates $1,h,h^2,h^3$ against its f-marked weights: the original tree sizes are at most fourteen and the pairs vanish for all these products. The two old h-values differ, so exactly two h-values occur, with two opposite f-marked entries at each value. The moments against $f$ and $fh$ similarly separate their two h-groups. Hence f agrees within each pair and its ordinary weights cancel. Once again the at most $1+r+a\le7$ unmarked scalar sites include 0.
* For $d\le4$, keep the potential known old scalar abscissae $K=\{0,s\}$ together with the r old active T-sites and, if $a>0$, u. The remaining possibly new scalar abscissae number at most $k=d-1+a-\mathbf1_{a>0}$: at most $d-r-\mathbf1_{a>0}$ f-marked clocks are not at a selected old site and at most $r+a-1$ new rows are outside R. If $|K|+2k\le13$, put $B=\prod_{z\in K}(x-z)$. A scalar quadrature would require a monic Q of degree k with $\int BQx^j=0$ for $0\le j\le k$. But the matrix of moments of B on these powers is nonsingular in every listed case.
* In the only exception to the degree budget, $d=4,\ a=2,\ r=3$, old stage 5 is not among the selected T-sites, $|K|=6$ and $k=4$. All four marked clocks are known and different from both 0 and s. For each label, the f-marked moments against $1,h,h^2$ vanish separately: even $h^2$ leaves three clock powers. The u-group contains two distinct old h-values, so it cannot have just two or three rows: on at most three h-values each pool must be zero and no h-value can be a singleton. Thus some other group has at most two rows and is an output-canceling pair. Drop that marked group from K; if an unmarked new row reuses it the k free sites still allow it. Now $|K|+2k=13$ and the same Hankel argument applies.

Across these distributions there are 94 different anchored Hankel tests, each checked on the actual old abscissae with determinant magnitude exceeding $3.70\times10^{-29}$. This completes the twelve-physical case without a sign, disjointness, or generic-rank assumption on the remaining tableau.

## Replay

With python-flint and SymPy, run the following in this directory:

    python3 -B replay.py | cmp - expected.txt

Set RK_RESEARCH_DIR to the repository's research directory if the two pinned earlier packets are not adjacent. This new replay enumerates every small-label distribution, each permissible removal in the four exceptional configurations and the resulting moment determinants. The earlier pinned result supplies the signed quartic and sextic obstructions. The algebraic counts above, rather than an assumed numerical shape of the later rows, prove the exclusion.
