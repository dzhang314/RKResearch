# No eleven distinct individually marked stages after the fixed nine rows

Fix the first nine physical rows of the [signed inlet](../dirk14-eleven-active-rough-weight-physical-order-eleven/README.md). There is no real twenty-stage lower-triangular completion of order fourteen with **exactly eleven physical indices** satisfying $b_i f_i\ne0$, at pairwise distinct abscissae, where
```math
 \mathbf h\coloneqq A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3,
 \qquad \mathbf f\coloneqq A\mathbf h .
 \tag{1}
```
Unlike the [five prescribed old sites](../dirk14-fixed-inlet-eleven-distinct-marked-sites/README.md) result, **none of the original output weights is prescribed**. The case in which more physical rows occupy eleven marked abscissae is different and is not asserted. No new global DIRK stage bound follows.

Let R be the eleven physically marked rows. In the original array the five old rows $T=\{3,5,7,8,9\}$ have nonzero $f_i$ and zero $h_i$, at distinct abscissae. The old rows 2 and 4 share an abscissa and have opposite nonzero h-values and nonzero f-values. The two remaining old rows 1 and 6 have zero h and f at 0 and $s=c_6=c_5$. All these are facts about the original nine-row construction; rows 5 and 6 are physically different.

First, the marked row $b_i f_i$ annihilates the scalar powers zero through nine. Its eleven nonzero entries therefore give the unique barycentric row on R, up to scale. For a size-n tree with $n\le10$, its Butcher weight vector multiplied by the same row annihilates powers zero through $10-n$. The kernel on R has dimension n and contains all polynomial values of degrees at most $n-1$. Thus every such vector is a polynomial of degree at most $n-1$ on R. Write p and H for the resulting polynomials for f and h, of degrees at most four and three.

## 1. If both discrepancies are active, only the two old anchors remain for scalar integration

Let r be the number of rows of T in R, and let a count the members of R among old rows 2 and 4. Their common abscissa gives $a\le1$. Suppose H is not zero. It has q distinct zeros on R with $r\le q\le3$, leaving $11-q\ge8$ individually h-active rows in R. Outside R at most $r+a$ physical rows can have $b_i h_i\ne0$: these are precisely the available new rows not used by R. Every omitted old row with nonzero f has zero output weight, and the two other old rows have zero h.

The h-marked row annihilates powers zero through ten. If it used at most eleven distinct abscissae, the sum at each such abscissa would vanish. The nonzero entries on R occur at distinct sites and could not all cancel against just $r+a\le4$ outside rows. Therefore the h-marked row uses at least twelve distinct sites. The physical upper bound is $11-q+r+a\le12$; equality forces $a=1,q=r$, and **all twelve h-active physical entries have different abscissae**. On these twelve rows the same barycentric interpolation argument for discrepancy size four gives degree at most $n-1$ for every size-n tree of the orders used below. The polynomial for f there must still be p: the two candidates for it agree on $11-r\ge8$ common stages.

Consequently the $r+1$ h-only rows have f-value zero and occupy distinct roots of p; they cannot share an abscissa with any f-active row. The r f-only rows occupy the r known old roots of H. Let U and V be the monic products of the f-only and h-only scalar factors respectively, and let W be the monic product on the common sites. On the common sites the two marked rows have coefficients $\alpha/(UW)'$ and $\beta/(VW)'$, with $\alpha\beta\ne0$. Dividing them gives
```math
 H(x)V(x)=(\beta/\alpha)p(x)U(x).
 \tag{2}
```
Both sides have degree at most $4+r$, less than the $11-r$ common sites. Hence (2) is a polynomial identity. There is a nonzero D of degree at most $3-r$ with $p=VD,\ H=(\beta/\alpha)UD$. On the entire union of $12+r$ marked sites the physical weights are now $\alpha/[D(x)(UVW)'(x)]$, including the sites on just one side. Every other possible nonzero weight is at old row 1 or 6. The barycentric rule makes the contribution of this union to $D(x)q(x)$ zero for every q of degree at most $10+r$. Take $q=x^2(x-s)^2D$, which also vanishes at the two anchors; the scalar order conditions would give zero for the integral of the nonzero square $[x(x-s)D]^2$. Thus H is zero on R after all.

In particular neither stage 2 nor stage 4 is in R, both have zero output weight, and exactly r of the eleven new rows are unmarked. Together with 0 and s these are the only possible contributors to
```math
 \int_0^1p(x)q(x)\,dx=\sum_{i\notin R} b_i p(c_i)q(c_i),
 \qquad \deg q\le9 .
 \tag{3}
```
Indeed the subtracted contribution from R is the f-marked moment. Here $p(c_i)=f_i\ne0$ at each retained old member of T.

## 2. Short signed quadratures and their exact finite obstructions

The case $r=5$ is already [excluded](../dirk14-fixed-inlet-eleven-distinct-marked-sites/README.md). The following consequences of (3) use its r possible new sites plus both old anchors, admitting vanishing weights and repeated clocks.

* For $r\le1$, multiply p by the monic hull of the r potential new sites, to get a nonzero polynomial F of degree at most $r+4$. Equation (3) gives $\int x(x-s)Fq=0$ through degree $7-r$. Taking $q=(x-s)F$ contradicts positivity.
* Four potential sites **including 0 and s** give a monic quadratic Q (pad with arbitrary real sites as necessary) such that $Qp$ is orthogonal to $1,x,\ldots,x^5$ for weight $x(x-s)$. The corresponding degree-five Hankel matrix is nonsingular. Thus $Qp$ is a nonzero multiple of the unique monic orthogonal sextic J. All six roots of J are real and simple. Hence p must be proportional to one of its fifteen monic quartic divisors. None fits even two of the original five f-values: all $15\binom52=150$ cross-multiplied two-point minors have magnitude greater than $6.50\times10^{-8}$. This excludes $r=2$; when $r=3$ it forces all three new sites to be effective, distinct and different from either anchor.
* When $r=3$, $p(0)=0$ would give a rule supported on s and the three new nodes, without 0. Write $p=xP_3$. Orthogonality of the product of $P_3$ and the monic cubic new-site hull through degree five for the same weight again gives a multiple of J. Thus p would be x times a cubic divisor of J, up to scale. The case $p(s)=0$ similarly gives $x-s$ times a cubic divisor. All 200 two-point minors for each alternative are nonzero, bounded below respectively by $5.03\times10^{-9}$ and $1.13\times10^{-7}$.
* Suppose p agrees with the old f at four of T, active or not. Write $p=p_0+\lambda L$, where $p_0$ interpolates all five and L is the monic hull of the four selected sites. Five potential quadrature sites including the two anchors would give a monic cubic Q with $\int x(x-s)pQx^j=0\ (0\le j\le4)$. In particular the first and last four rows of the five-by-four Hankel matrix must both have zero determinant. These are quartics in $\lambda$. Their Sylvester resultant is nonzero for **each of the five choices** of L. Thus at $r=3$ neither omitted old value can agree with p; at $r=4$ all four new positions must be effective and distinct from each other and both anchors.
* At $r=4$, the specialization $p(0)=0$ fixes $\lambda=-p_0(0)/L(0)$. Its rule can use only s and four new sites, so the five-by-five Hankel determinant with weight $(x-s)p$ must vanish. None of the five determinants vanishes. The same check for $p(s)=0$ with weight $xp$ is needed only when original stage 5 is omitted, since otherwise $p(s)=f_5\ne0$. Finally $\lambda=0$ would give the all-five quartic with at most six sites including both anchors; its necessary monic quartic site factor has [negative discriminant](../dirk14-fixed-inlet-eleven-distinct-marked-sites/README.md). Hence the one omitted old f-value disagrees with p as well.

This leaves only $r=3,4$. There are precisely $r+2$ distinct scalar sites M from (3), with p nonzero at each; the r new rows all have nonzero weights, hence zero f. On M, h is zero too: the old anchors have zero h from their fixed rows, every stage in R has zero h by Step 1, and the h-marked moments isolate every new weighted entry on M. All omitted old members of T have zero h. Thus h and its entrywise square now span the two independent coordinates of old rows 2 and 4, as in the preceding proof.

## 3. Two different kinds of site collision, and the final contradiction

Combine M and the $5-r$ omitted old members of T: exactly **seven physical positions**. The componentwise difference $\Delta=\mathbf f-p(\mathbf c)$ vanishes on R and is nonzero on all seven. At omitted old rows this was the last conclusion of Step 2; at M it follows from nonvanishing of p. Values at old rows 2 and 4 can always be removed using h and its square.

Let d be the number of collisions within the seven positions. The M sites are distinct, as are the omitted T sites, so every collision is a pair, one of each type, and $0\le d\le 5-r\le2$. There is no prohibition on coincident clocks between R and these seven positions. By the [strict codimension theorem](../dirk-marked-krylov-strict-codimension/README.md) the span of tree weight vectors through size ten has dimension at most eighteen. The ten scalar powers through degree nine are already independent on R, to which the two old-pair vectors add two more dimensions.

If $d\ge1$, let $m=7-d\le6$ be the number of distinct values on the seven positions. The m vectors $\Delta x^j\ (0\le j<m)$, corrected at the old pair, are independent there. After dividing coordinate i by $\Delta_i$, their span is the entire space of functions constant on each same-clock pair. But the corrected vector $\mathbf f^{\odot2}-p(\mathbf c)^{\odot2}$, of tree size at most nine, then has values $f_i+p(c_i)$, whose difference on each pair is the omitted nonzero physical f-value. For $d=2$ take its first clock multiple as well, of size at most ten. The differences at the two pairs form an invertible two-point Vandermonde matrix times their two nonzero f-values. Thus the seven physical coordinates contribute all $m+d=7$ dimensions: the actual through-ten span has dimension at least nineteen. This is impossible.

If $d=0$, the six clock multiples of $\Delta$ through degree five give six independent directions. With the previous twelve they already exhaust the dimension budget. Every size-eight tree equals a polynomial P of degree at most seven on R. Subtract its scalar evaluation and correct the old pair. The resulting vector is supported on the seven positions and equals $\Delta D$ there with $\deg D\le5$. Its first two clock multiples are also in the through-ten span. Comparing successive polynomial representations at **seven distinct sites** forces $\deg D\le3$. Consequently on the output-support stages the tree's vector is $U(\mathbf c)+\mathbf fD(\mathbf c)$, $U=P-pD$, with $\deg U\le7$. For the exact scalar stage polynomial $S_t$, the ordinary order conditions through six extra clock factors and the marked moments through degree nine give $\int(U-S_t)q=0$ for $\deg q\le6$. The zero first row gives $U(0)=S_t(0)$; testing with $(U-S_t)/x$ gives $U=S_t$ by positivity. The tree would be exact at row six even if its output weight vanished (this row is in M). The actual size-eight primitive error there is $s^7/2100\ne0$. This is the final contradiction.

## Replay

Run `python3 -B replay.py | cmp - expected.txt` with python-flint and SymPy. The two earlier inputs must be adjacent, or set RK_RESEARCH_DIR to their parent research directory. The script verifies their manifests, recomputes all moment matrices from the fixed physical nine rows, evaluates each polynomial determinant coefficient by its permutation formula, and isolates all six sextic roots by disjoint sign brackets. No approximate root fit or late tableau enters the proof. This result is a mathematical argument with outward arithmetic certificates, not a new Lean endpoint.
