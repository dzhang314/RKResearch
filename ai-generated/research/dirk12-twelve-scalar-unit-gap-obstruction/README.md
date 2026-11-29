# A twelve-site unit-gap obstruction for the DIRK12 reverse interface

**Theorem (restricted interface).** Put $S=\mathbb Z[1/12!]$. Choose twelve scalar sites $0,1,x_1,\ldots,x_{10}$ with every pairwise difference a unit of $S$, in any physical order with 1 first on the reverse side. There are no degree-eleven scalar weights, moment-zero cubic profile, and lower-triangular reverse taps in $S$ satisfying the five low actions below. In fact one needs the five actions only on the terminal and first three proper physical reverse rows. The proof allows arbitrary signs and zero scalar weights. There is no assumed forward bank, prescribed copy location, fixed scale, top pairing, or bound on rational heights.

This closes the robust, fully unit-separated version of the 12-scalar-site, 17-physical-stage Boole splice. A successful factorial-only continuation using this interface **must have a scalar-clock collision modulo some prime above 12** (or use repeated sites). It need not have an unpaid final tableau coefficient: nonunit gaps can cancel in physical taps. Other reverse interfaces and arbitrary 17-stage DIRK methods are not ruled out. The uniform upper remains 18, and the 17-stage local portfolio is unaffected.

## The five hypotheses

Let $V$ be the ten proper sites, $y_x=1-x$, and let $w$ include the separate scalar weight at zero. For $0\le j\le11$, require $\sum_x w_x x^j=1/(j+1)$. On the eleven reverse slots $\{1\}\cup V$, define $W_j(x)=w_xy_x^j$. Require $\sum x^jG_x=0$ for $1\le j\le8$ on the reverse slots, and the actual low actions
\[
KW_0=W_1,\quad KW_1=W_2/2,\quad KW_2=W_3/3+G,\quad
KW_3=W_4/4+3yG/2,\quad KG=yG/2 .
\]
Products by $y$ are componentwise. These are the literal equations in the [rational Boole construction](../dirk12-seventeen-rational-boole/README.md); they are not necessary for all order-twelve methods. The terminal $KW_2$ equation gives $G_1=0$. In the ordinary three-copy Boole fold the first three proper reverse rows and the terminal belong to the unmerged suffix, so the failed tap below remains a physical coefficient, not something eliminated by redirection.

## Complete finite mesh set

For each proper $x$, both $x$ and $1-x$ are units of $S$. Up to signs and permutation, such a pair comes from three relatively prime positive 11-smooth integers $A+B=C$, $A\le B$. The **completeness input** is von Känel and Matschke's [author data, S-unit Table 1, $n=5$](https://bmatschke.github.io/solving-classical-diophantine-equations/#data-for-s-unit-equations) and [proof source](https://arxiv.org/abs/1605.06079): exactly 190 such triples exist. The replay regenerates 190 through $C=18225$, so there are no missing triples at larger heights. The six sign/permutation ratios give precisely 1,137 distinct proper anchored possibilities. No outside data is downloaded by the replay. SHA-256 of the sorted numeric triple list as compact JSON with terminal newline is `7116c47e6881dbe2be1dc377ea4567897016019da362d2eb28bb76d4aa285ffe`; the sorted string ratio list hashes to `5d8cd5ff00f798ef98163d39b6aeafc857bfba207942ffea4cefdf93051b3596`.

Connect ratios whose gap is also a unit. Their denominators have only primes from $12!$, so it suffices to test the integer cross-numerator. The graph has 60,120 unordered edges. Enumerating its ten-cliques in increasing index order gives exactly **927,498 unordered anchored meshes** (with 0 and 1 fixed). Every required mesh appears once, because at each recursion we intersect the common-neighbor bitset with the remaining larger indices. As a narrower check, marking a scaled Boole copy triple $z,3z/2,2z$ gives 312,128 marked meshes on 107 scales; at $z=1/3$ there are 18,432. The proof below uses the whole class, not that subcount.

## Necessary first-three tests over the rational fraction field

At twelve distinct sites the scalar weights are uniquely fixed by the Vandermonde equations. For fast integer calculation put
\[
 H_i=27720\int_0^1\prod_{j\ne i}(d_jt-n_j)\,dt,\qquad x_j=n_j/d_j
\]
in reduced form. Because $27720=\operatorname{lcm}(1,\ldots,12)$ and all gaps and $d_j$ are units, each $H_i$ and its scalar $w_i$ differ by a unit of $S$; their vanishing and outside divisibility are identical. The full enumeration finds $w_0w_1\ne0$ on every mesh. Exactly 2,584 meshes have a zero weight, each at a single proper site.

The eight positive moments on ten proper coordinates imply
\[
 G_x=(A+Bx)g_x,\qquad g_x=1/\left[x\prod_{v\in V\setminus\{x\}}(x-v)\right].
\]
The two vectors shown annihilate those moments by the leading coefficient of degree-nine Lagrange interpolation; independence and rank eight give equality of the spaces over $\mathbb Q$.

Write $a,b,c$ for the first three live reverse **ordinates** $y=1-x$ and $h_x=G_x/w_x$ at a live site. The first live row gives diagonal $a/2$, terminal tap $w_a a/(2w_1)$, and $h_a=a^3/6$ (subscripts here identify rows). As $a$ is a unit, the terminal must divide that weight in $S$. This conclusion holds even if a zero-weight site precedes it: that first silent row has zero $G$ by the $KW_2$ equation and its power inputs vanish.

For the second live row let $d$ be its diagonal and $u=K_{b,a}w_a/w_b$. A single silent row between first and second live rows has zero $G$ also: its $KW_1$ equation kills its only earlier nonterminal live tap, then $KW_2$ forces $G=0$. Thus the second live row still has
\[
 ua+db=b^2/2,\quad ua^2+db^2=b^3/3+h_b,\quad
 ua^3+db^3=b^4/4+3bh_b/2,\quad ua^3/6+d h_b=b h_b/2 .
\]
The first and last imply $(b/2-d)(h_b-ba^2/6)=0$. If $d=b/2$, $u=0$, $h_b=b^3/6$ and $w_1\mid w_b$ is again necessary. Otherwise the two middle equations give $a-2b+6d=0$ and $(a+b)(b-4d)=0$, hence $b=-a$ or $b=2a$ and $h_b=ba^2/6$. Distinct sites and nonzero $a,b$ are the only divisions here. These are the [two genuine second-row phases](../dirk12-boole-eleven-scalar-contraction/README.md).

Once $h_a,h_b$ are fixed, affine interpolation of $G/g$ fixes $G$ everywhere. For a third live row not preceded by a silent site, put $h=h_c$ and interpolate $h_j/y_j$ on $a,b,c$ by $p_0+p_1Y+p_2Y^2$. Its $KG$ row requires the exact identity
\[
 p_0 c^2/2 + p_1(c^3/3+h)+p_2(c^4/4+3ch/2)=ch/2 .
\]
It uses only the three positive-power row equations. In the fast implementation $w_i/g_i$ is computed, up to one common factor, as $H_i d_i/(x_i-1)$.

## The final three all-live cases

Of the all-live meshes, only 318 allow a first paid tap (987 possible first rows). There are 6,820 admissible ordered two-row phases and 54,560 three-row tests. Exactly three pass the displayed equality. An **independent direct rational solve** then recomputes each survivor's scalar weights from the twelve Vandermonde equations and evaluates all five literal low equations at the physical rows. The entries shown are uniquely forced, even allowing the other taps to be rational:

| Proper reverse prefix (scalar $x$ clocks) | First unpaid tap $K_{x,z}$ | Denominator prime above 12 |
|---|---|---|
| $9/8,5/4,3$ | $K_{5/4,9/8}=31640625/1526726656$ | 13 |
| $3/2,2,9/8$ | $K_{2,3/2}=143/77112$ | 17 |
| $5/4,3/2,11/8$ | $K_{11/8,3/2}=35/208$ | 13 |

For instance the third mesh is $\{0,1/8,1/4,3/8,1/2,5/8,3/4,7/8,1,5/4,11/8,3/2\}$. Its terminal weight is $-3/550$. In reverse order $1,5/4,3/2,11/8$, the successive nonterminal rows are
\[
(185/1701,-1/8),\quad(481/112266,-13/1320,-1/8),\quad
(-37/972,35/528,35/208,-1/32).
\]
If $A,B,C$ are the three nonterminal taps of the last row, its three positive-power equations, cleared of denominators and common integer content over $\mathbb Q$, are
\[
 -660A-52B+336C=-63,\quad660A+104B-504C=77,\quad
 -5280A-1664B+6048C=-819.
\]
Taking twelve, twenty and one times these equations forces $208B=35$. The two earlier rows are paid. The corresponding two-positive-power combinations for the other two meshes are also verified in the [stock Lean companion](LastLiveGate.lean). Clearing common content is done in the fraction field, *before* reducing integer equations; the second example is not an uncancelled rank test modulo 17.

## Silent slots are not discarded

Of the 2,584 silent meshes, 2,576 have no possible first live tap. On each of the eight remaining meshes the first two live labels and their two permissible phases again specify $G$, whether the silent site is before, between, or after these rows. Enumerate all physical prefixes respecting that live order and test the actual five-row system by exact RREF, without dividing by the silent weight. A system is rejected only when inconsistent, or when a tap fixed throughout its entire affine solution space is unpaid. For the silent labels $-11/5,-1/4,-1/7,8/7,5/4,16/5$ there are 72 live-pair phases each; for the silent labels $1/9,8/9$ there are two each. Every reconstructed prefix fails by its third proper **physical** row. Thus the all-height result includes the degenerate weights as claimed.

## Replay and scope of formal verification

Run from this directory with Python 3.10+; only the standard library is needed:

~~~sh
python3 -B check.py > /tmp/dirk12-twelve-gap.txt
cmp exact.txt /tmp/dirk12-twelve-gap.txt
sha256sum -c SHA256SUMS
lean LastLiveGate.lean
~~~

[Exact output](exact.txt) records the survivors and rational rows. [Four stock Lean outputs](lean-four-releases.txt) check the final integer combinations/obstructions on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The S-unit classification, graph enumeration and derivation from the five low actions are mathematical and exact-replay results, **not** a kernel proof of the full theorem.
