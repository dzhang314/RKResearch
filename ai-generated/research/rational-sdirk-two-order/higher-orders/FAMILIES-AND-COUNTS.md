# Smaller rational strict SDIRK families through order twenty

These are exact ordinary rooted-order constructions over the rationals. Literal common diagonals are \(1/7\) on the odd branch and \(1/4\) on the even branches. The outputs can be signed. The stage counts are not asserted to be minima, and do not change the real-algebraic upper table.

The proof has three parts. HEAD-PREPARATION-AND-FRONTIER.md gives the freedom and induction for protected early rows and the genuine scalar frontier payment. RATIONAL-GATES.md supplies the rational quadratures, next-order defects and any mixed sample determinants. The recipes below specify the physical counts, stages and dependencies. In ordinary two-order steps below the only old decoder invoked for order is the stated one; if the old stage space happens to supply extra frontier moments they pose no obstruction.

## Odd branch: a free midpoint sample pays one frontier

Begin with the already proved eleven-stage rational order-seven seed, common diagonal \(1/7\), and its grade-four decoder supplied by ordinary order. The \(p=9\) receiver has four early output stages, at \(-1,-2,1/2,z\), and four pivotal ladder clocks, in order \(0,2/7,4/7,6/7\). Use the rational scalar gate for precisely these clocks in RATIONAL-GATES.md. The first two early rows are individually exact through size five. The old moment observations and these two real stage values give a grade-five decoder on the old tableau together with those two early rows. The next row at \(1/2\) is therefore individually exact through size six. No stage is added outside this eight-row output block, giving 19 stages at exact order nine.

For exact order eleven, use \(q=5\), the old order-nine decoder through five, and the actual old midpoint row exact through six. The midpoint alone pays the grade-six frontier, by reflection parity; a full old grade-six decoder is not used and no zero-output startup/sample row is appended. Hence only four final fixed clocks are needed. Use ten scalar sites with the midpoint first, four fresh negative early clocks, and the solved \(z\) followed by the four pins as the five correction pivots. The first row merges with the existing midpoint. The first fresh negative row is locally exact through six. Together with the old midpoint it completes a grade-six decoder inside the head. The last three early fresh rows become locally exact through seven. There are \(19+10-1=28\) stages.

For each later odd \(p=2n+1\), take \(q=n\) and \(d=n+1\). Any two of the preceding fresh negative samples give the stronger old decoder, using ordinary order \(2n-1\). Merge every preceding fresh high sample. Use \(q-t\) new fresh negative clocks, one solved arbitrary pivot, and the last \(a-1\) fixed clocks. All newly protected fresh rows are exact through \(d+1\), so the procedure continues. The fixed ladder at diagonal \(1/7\) has exactly three interior clocks whenever there are at least three pins; all later donor and fresh clocks on this branch are independent negative parameters. The scalar generic lemma therefore applies.

| Exact order | Reused old stages | New high-ready rows | Total |
|---:|---:|---:|---:|
|9|0|1 midpoint through size 6|19|
|11|1|3 through size 7|**28**|
|13|3|3 through size 8|**37**|
|15|3|4 through size 9|**48**|
|17|4|4 through size 10|**60**|
|19|4|5 through size 11|**74**|

## Even seed: the 13-stage order-eight branch

Begin with the already proved seven-stage rational order-six method at common diagonal \(1/4\), with its actual fifth row at \(1/2\) exact through size four. Use the previously verified exact order-eight scalar rule with early clocks \(1/2,-1,1090/1081\) and last fixed clocks \(-3/4,-1/4,1/4,3/4\). Its scalar gate is unchanged. The old decoder through three comes from order six; copy the first old high row and merge it. Choose the next early row at \(-1\) to be pure through size four. It supplies the one missing sample for the grade-four decoder on the old and already assigned rows. Prescribe the third early row at \(1090/1081\) from that decoder so it is exact through size five. This uses the same seven virtual new rows as the known 13-stage construction but an altered strict head, not a reused unverified local profile.

The old order-eight moments plus this one exterior sample now give a true decoder through size five. In particular \(1090/1081\) is beyond 1 and not a root of the relevant shifted Legendre polynomial.

## A branch optimized for order twelve

At \(p=10\), take \(q=4,d=5\) and use the old local-five row at \(1090/1081\) as the single donor. The \(p-1=9\) scalar sites consist of that donor, three fresh negative clocks, the solved point, and four fixed clocks. The three fresh rows become pure through size six, and the total is \(13+9-1=21\). At \(p=12\), merge all three, use \(q=5,d=6\), and choose two fresh negative clocks followed by the solved pivot and the five fixed clocks. The decoder uses one of the old high samples. This gives \(21+11-3=\mathbf{29}\) stages. Continuing with this pattern alone yields even stage counts \(40,51,65,79\) at 14, 16, 18, 20.

## A branch that carries two spare clocks without separate preparation

At \(p=10\) instead use \(q=d=5\) with no merge. Of the five early sites, use two negative and the solved clock as the first three low receivers, each pure through size six. They yield a grade-six decoder on the old and these three rows, using old order-eight observations. The other two early sites are independent negative variables, and their rows become pure through size seven. The mixed sample determinant is paid by the rational rule proof: a variable among those last two sites changes the solved clock, but not the two fixed negative sample coordinates. The order-ten tableau now has 22 stages, with two local-seven rows.

At \(p=12\), take \(q=d=6\) and merge those two local-seven rows. The next early site is the solved clock, made pure through seven. These three sample rows and the old order-ten moments give a grade-seven decoder on the available coordinates. The mixed determinant is again paid by varying one of the remaining independent negative clocks. Those last three early rows are then individually exact through eight. With \(11\) scalar sites and two merges the total is 31. The six early sites are therefore the two merged negative samples, one newly solved local-seven sample, and three newly added negative local-eight samples. Five of them are negative independent parameters for further use, and three are high enough to supply the next degree-eight decoder.

At \(p=14\), use the normal low cap \(q=6\) and the old decoder \(d=8\). The old order-12 moment observations and three negative size-eight samples give this decoder. The spare clock count is now two. Two arbitrary pivots, of which one is the solved clock, precede the \(a-2\) prescribed ladder clocks. Thus no further initial preparation is needed. In a continued branch keep exactly three newly protected fresh stages at each even target; this requires \(t=q-3\) merges. Each added fresh row is locally exact through \(q+3\), so it is eligible as a donor two successive lifts later as well as one lift later. An eligible old stage can be reused more than once; a merge never removes its original row. For an independent terminal target, merge additional eligible old stages if no further high receiver capacity is needed.

Throughout this branch the ladder at diagonal \(1/4\) has at most two interior fixed clocks. In each generic scalar construction use the previous negative clocks and the new negative clocks as separate entries of a joint parameter list. The special solved size-six/size-seven samples at orders ten and twelve are not reused as old donor times in subsequent quadratures. All other required mixed sample gates are covered in RATIONAL-GATES.md. This establishes the following costs without running any solver, compiler or tableau checker:

| Exact even order | Continuing path | Terminal variant of this path | Where its old donors come from |
|---:|---:|---:|:---|
|8|13|13|order-six known row at \(1/2\)|
|10|22|22|no merges|
|12|31|31|two local-seven rows from the 22-stage seed|
|14|41|**39**|three for continuation; five negative local-seven/eight rows for termination|
|16|52|**50**|four for continuation; three order-12 local-eight and three order-14 local-nine rows for termination|
|18|64|**63**|five for continuation; three order-14 local-nine and three order-16 local-ten rows for termination|
|20|**77**|**77**|three order-16 local-ten and three order-18 local-eleven rows|

Each total is the number of physical retained stages plus \(p-1-t\) for its own extension, not a count of contributing clocks. The two initial even targets that build the bank use only ordinary output rows. The order-fourteen-to-twenty path retains the two paid spare clocks in every lift.

## Combined result and scope

The best exact rational counts from the branches above, for orders \(11,\ldots,20\), are
\[
                     28,\ 29,\ 37,\ 39,\ 48,\ 50,\ 60,\ 63,\ 74,\ 77 .
\]
The preceding spare-clock results gave \(29,31,38,40,49,52,61,65,75,79\) in the same range. The improvements come from making output receivers prepare one another, and in the odd branch from paying a scalar frontier rather than buying a whole old decoder at the first step. These are proofs of existence with deterministic rational coefficient recipes and, for the revised order-nine rule, an explicit hand modular check. The generic rational parameter choices need not be expanded into literal coefficient tables to establish the upper bounds. No such later table, Lean theorem replay, held endpoint, or positivity statement is asserted here.

## A rational upper matching the quadratic leading term

**Theorem.** For every \(p\ge1\), there is a rational strict SDIRK
tableau with common diagonal \(1/7\), exact ordinary rooted-tree order
\(p\), and stage count
\[
 s\le \frac{p^2}{8}+\frac13 p^{3/2}+O(p).
\]
The same tableau works over every characteristic-zero field. The
[Lean-certified nonsingular word floor](../../../lean/RKCert/ReviewedNative/NonsingularACWordStageFloor.lean)
applies since ordinary order pays every word test. The larger parity
census is \(\lfloor((p+1)^2+4)/8\rfloor\): for \(p=2m\) both sums
are \(m(m+1)/2\); for \(p=2m+1\) the larger is
\(\lceil(m+1)^2/2\rceil\). Thus the minimum divided by \(p^2\)
tends to \(1/8\). The upper is a written construction and its improved remainder is
one-sided. The [earlier bound](https://github.com/dzhang314/RKResearch/blob/1705546bcea3d17725e1f10c3954ccd82fe37672/ai-generated/research/rational-sdirk-two-order/higher-orders/FAMILIES-AND-COUNTS.md#a-rational-upper-matching-the-quadratic-leading-term)
remains pinned at \(p^2/8+(3/8)p^{5/3}+O(p^{4/3})\).

**The paid head.** At target \(p=2n+1\) the old order is \(P=2n-1\).
For a decoder through size \(d\le P\), the old observations give
moments through \(P-d\). Add \(2d-P-1\) distinct negative samples
when this number is positive: factor their product from a kernel
polynomial of degree at most \(d-1\) and pair the polynomial with
the quotient. This is paid, since the quotient degree is at most
\(P-d\), and the integral has a definite sign. If no samples are needed, pair the polynomial
with itself. In particular, two old negative samples pure through
\(n+1\) give \(q=n+1\).

Use the [two-order tail](../TWO-ORDER-NEWTON-TAIL.md) with all
\(a=p-q-1=n-1\) fixed ladder sites last, in reverse ladder order.
The first \(n+1\) slots consist of \(n\) distinct negative sites and
one solved site. The [protected-row lemma](HEAD-PREPARATION-AND-FRONTIER.md)
lets us prescribe their strict rows in full, including their old
feeds, as long as they give the low profile through \(q+1\).
The Newton and old-feed corrections only change the last \(a\) rows.
In the ordinary-order proof, a child of size \(m>q\) leaves other
child sizes totaling \(j\le a-1\). The reflected discrepancy has
degree at most \(j-1\) and vanishes at \(j=0\), so the old moment
cost is at most \(m+j-1\le P\). The remaining terms are that child
with extra root leaves, paid by induction on the largest child size.

**Borrowed depth and reusable rows.** At step \(n\) put
\(L_n=\lfloor\sqrt{n/2}\rfloor\) and \(H_n=2L_n+6\).
Mark \(H_n\) newly protected negative rows pure through
size \(n+L_n+2\). The old moments need \(2k\) actual negative
samples pure through \(n+k\) for the decoder of that size.
If \(L=L_n\) is unchanged, the immediately preceding high
cohort supplies \(2(L+1)\) genuine old samples through
\(n+L+1\). This decoder prepares the fresh high rows
without intermediate preparation.

When \(L\) increases by one, the preceding high cohort
supplies \(2L\) samples through \(n+L\). Make
\(P_n=2(L+1)\) fresh negative rows pure through \(n+L+1\)
from that decoder. These actual rows pay the decoder
through \(n+L+1\), after which the remaining fresh rows
are high. Otherwise put \(P_n=0\). Both cases already
have two old samples for the base \(q=n+1\), and the
solved row needs only that base profile.

For copying into step \(n\), the purity certificate of a
high row born at \(m\) pays the required size \(n+2\) if
\(n-m\le L_m\). Place virtual copies first, without extra
early taps, followed by any preparation and then the
fresh high rows.
[Fold each copy's later taps and output weight](../REUSE-AND-COUNTS.md)
onto its physical original. Decoder evaluations use only
the original old coordinates and already assigned fresh
rows, not the virtual copies. The old equations and their
certified local purity survive every fold.

**Choosing the clocks.** The \(1/7\) ladder has at most three interior
sites, so the [rational scalar gates](RATIONAL-GATES.md) apply with
at least four negative variables. Label each fresh negative site once,
keep the label when reusing a donor, and use distinct labels within
each lift. Each gate is a nonzero polynomial in the joint list.
A rational negative tuple can avoid their product, all coincidences
between labels, and the finitely many fixed clocks. The solved site
is never a sample or donor. With \(I(f)=\int_0^1 f(X)\,dX\), let \(H\)
be the hull before the solved site \(z=I(XH)/I(H)\). Then the full
hull \(F=(X-z)H\) has \(I(F)=0\) and \(I(XF)\ne0\). Thus the \(p-1\)
sites integrate through degree \(p-1\) and fail degree \(p\), the bush
of size \(p+1\). The folds preserve this witness.

**Starting and counting.** Put \(n_0=100\) and \(m=n_0-1\).
Begin with the two-stage order-two tableau of diagonal \(1/7\), lower
entry \(5/7\) and weights \((1/2,1/2)\). Its next bush reads
\(37/98\ne1/3\). Use the
[one-order tail](../../newton-tail-order-raising/NEWTON-TAIL.md)
through order \(2n_0-3\), using at most \(r\) exterior rational nodes
at target \(r\ge3\). At target \(2m+1\), use \(q=m\), \(m\) fixed
ladder sites, \(m-1\) fresh negative sites and one solved site.
The first two negative early rows are pure through \(m+1\), giving
a decoder through \(m+1\). At least two later negative early rows
are then pure through \(m+2\). They supply the two old samples at
step \(n_0\).

At \(n_0\), use the one-time full preparation at \(L=7\):
\(2k\) fresh samples pure through \(n_0+k\) for
\(k=2,\ldots,L+1\), in chronological order. The
\(L^2+3L=70\) preparations leave 30 high slots, enough
to mark \(H_{n_0}=20\). Use no merges through step 107;
the bootstrap and warmup are fixed costs.

For \(n\ge108\), take \(t_n=n-H_n-P_n\) distinct copies
from the last \(L-1\) marked cohorts, \(L=L_n\). They
exist and have \(L_m\ge L-1\), since
\(m\ge n-(L-1)\ge2(L-1)^2\). They supply at least
\((L-1)(2L+4)=2L^2+2L-4\) eligible labels. On the
other hand \(n\le2(L+1)^2-1\) gives
\(0\le t_n\le n-H_n\le2L^2+2L-5\).
Reuse does not consume a marked row.

The steady increment is \(2n-t_n=n+H_n+P_n\).
Here \(H_n=\sqrt{2n}+O(1)\), and upgrades occur
only at \(n=2L^2\), with total \(\sum_{n\le N}P_n=O(N)\).
Summing to \(N\) gives
\[
 s\le \frac{N(N+1)}2+\frac{2\sqrt2}{3}N^{3/2}+O(N)
   =\frac{p^2}{8}+\frac13p^{3/2}+O(p),\qquad p=2N+1 .
\]

For even \(p\), the one-order tail from \(p-1\) adds at most \(p\)
distinct negative rational sites. The old odd next bush is
now paid. The new monic degree-\(p\) hull has positive integral
and zero quadrature readout, giving the new unpaid bush of
size \(p+1\). For the small targets, use the one-row tableau
\((1/7,1)\) at order one, the two-stage seed above at order two,
and the one-order tails thereafter.

## The same upper bound over paid coefficient domains

**Theorem.** Let \(p\ge1\), and let \(K\) be a field in which \(p!\) is
invertible. Suppose \(K\) is infinite or
\[
                    |K|>20p(1+\lceil\sqrt p\rceil).
\]
There is a strict SDIRK tableau over \(K\) with literal common diagonal
\(1\), exact ordinary rooted-tree order \(p\), and at most
\(p^2/8+\frac13p^{3/2}+O(p)\) stages, with an absolute \(O(p)\) constant.
The same holds for a nonzero commutative semilocal ring with \(p!\) a
unit if each residue field satisfies the stated size condition. This
is a written construction; the rational \(1/7\)-diagonal construction
and the finite rational table above are unchanged.

**Keep the protected schedule.** At odd target \(t=2n+1\) use \(t\)
sites instead of \(t-1\), so ordinary Lagrange quadrature suffices. For
\(n\ge100\) keep the \(a=n-1\) reflected pins last, now at
\(1-(2i-1)\), \(1\le i\le a\). Their differences are units. The
first \(n+2\) rows contain the same \(n\) designated slots for copies,
preparations and high rows, followed by two basic unsampled rows:
one replaces the solved site and one is new. The strict block and
old-feed corrections still affect only the last \(a\) pivots. Copies
remain first, and the mixed banks sample actual old rows or completed
fresh rows, never virtual copies. The same folds retain the original
donors and their purity. At \(n=99\) use \(q=a=99\): with old order 197,
two of the 100 free head rows are pure through size 100 and pay the
decoder through 100; two later rows then become pure through 101 for
the next step. The 70 preparations at \(n=100\), the warmup, and the
moving-depth schedule above are unchanged. Thus every odd lift
costs just one additional row, an \(O(p)\) total. Use the same
one-order construction with \(t\) free sites for the initial lifts
from order two and the final even lift.

**Quadrature gates.** Use the formal moments \(I(X^j)=1/(j+1)\) on the
paid degree range. Treat each fresh clock as a variable, retaining its
label when it is copied later. Require unit differences between sites
used in each one lift. A cardinal weight has numerator
\[
                 I\!\left(F(X)\prod_{i=1}^r(X-u_i)\right),
\]
where \(F\) is the surviving monic fixed-pin hull, of degree \(f\),
and \(r=t-1-f\ge f\). Indeed \(2f+1\le t\) for all the odd lifts,
including the bootstrap; there are no fixed pins in the one-order
lifts. The squarefree coefficients include, up to sign, all
\(I(X^jF)\), \(0\le j\le f\). They cannot all vanish over an
admissible field: the size-\((f+1)\) Hilbert matrix has unit Cauchy
determinant, with largest denominator \(2f+1\). Thus each weight
numerator is a nonzero polynomial there. Unit differences and those
numerators give unit physical weights.

**Mixed-bank gates.** From old order \(P\), a decoder through size
\(d\le P\) can use \(h=\max(0,2d-P-1)\) pure samples. If \(h=0\),
use the ordinary size-\(d\) Hilbert solve. Otherwise subtract the
sample interpolant and factor the monic sample hull
\(G(X)=\prod_{i=1}^h(X-u_i)\). Unit sample differences justify this
factorization even over a ring. The remaining quotient has degree at
most \(r=P-d\), and its moment matrix has entries \(I(X^{j+k}G)\),
\(0\le j,k\le r\). Its largest denominator is \(h+2r+1=P\).
The coefficient of \(\prod_i u_i^{r+1}\) in its determinant is
\((-1)^{h(r+1)}\) times the size-\((r+1)\) Hilbert determinant.
Hence this gate is nonzero over each admissible field and has
separate degree at most \(r+1\le p\). A unit gate gives the mixed
inverse on the actual samples of the protected construction, with no
ordering or sign hypothesis on the field.

**Simultaneous choice and exact order.** A label enters the scalar
sites at birth and in at most \(L_m\) later lifts if born at step
\(m\). Per such visit its degree contribution from the pair
differences, cardinal-weight numerators and optional terminal hull
gate is at most \(2p\). A marked label enters at most two mixed
determinants, the immediate next base and deep banks; unmarked
preparatory labels enter at most one. The same budgets apply during
the fixed startup and warmup, whose successive preparation batches
are distinct. The separate degree of the product of all the gates
is therefore below \(20p(1+\lceil\sqrt p\rceil)\). A nonzero
polynomial of separate degree below the field size cannot vanish
on every tuple, by induction on the number of variables and the
univariate root bound. For a semilocal ring choose such a tuple in
each residue field, and lift the finitely many component choices by
the Chinese remainder theorem. Every required gate is then a unit
in the ring. All remaining equations are identities of the same
paid Newton, feed and fold constructions, not equations to be
lifted separately.

If \(p+1\) is a unit, include the terminal gate \(I(\mathcal H)\ne0\)
(a unit over a ring), where \(\mathcal H\) is the monic hull of all
\(p\) terminal sites. This gate uses the same Hilbert argument with
\(r=p-f\) and the now-paid denominator \(p+1\). The hull reads zero
at the sites, and all its lower-degree terms are already paid;
therefore the degree-\(p\) moment fails. The next bush, of size
\(p+1\), is the exact-order witness for the final lift, including
the even lift. If \(p+1\) is not a unit, order \(p+1\) is impossible
by its cleared tall-tree equation. At order one use \(A=b=[1]\);
at order two use diagonal \(1\), lower entry \(-1\), and weights
\((1/2,1/2)\). Their next bush defects, when paid, have magnitudes
\(1/2\) and \(1/6\), respectively.

The nonsingular word lower floor applies in the fields and descends
to a residue field in the ring case. Thus the sharp leading
coefficient is \(1/8\) as \(p\) grows through admissible orders and
domains. The theorem does not cover all paid rings or all paid prime
fields close to \(p\), and a fixed positive characteristic cannot
support unbounded \(p\).

## One extra clock improves the paid-field size cutoff

**Theorem.** The above written diagonal-one construction has the same
exact ordinary order and stage bound over a paid field \(K\) if it is
infinite or satisfies the following size condition. For \(p\ge199\), put
\(N=\lfloor(p-1)/2\rfloor\) and \(L_N=\lfloor\sqrt{N/2}\rfloor\); it suffices that
\[
             |K|>\max\{3N+10L_N+9,\;2N+257,\;p+2\}.
\]
This threshold is \((3/2)p+O(\sqrt p)\) and is smaller than \(3p\).
For \(3\le p<199\) keep the previous bound \(|K|>3p\); the two seeds
need no size condition. The claim also holds for a nonzero commutative
semilocal ring with \(p!\) a unit if each residue field satisfies the
condition. In particular every paid finite field of extension degree
at least two qualifies, since \((p+1)^2>3p\) for \(p\ge3\). This does not
cover all paid prime fields or all paid rings.

**Free the degree-\(t\) moment.** At a lift to order \(t\ge3\) take
\(t+1\) distinct sites with unit differences. Prescribe the moments
\(1/(j+1)\) for \(0\le j<t\), and a freely chosen \(\mu\) for \(j=t\).
The resulting linear functional on polynomials of degree at most \(t\)
applied to the cardinal polynomials gives the unique quadrature weights.
Every weight is affine in \(\mu\), with unit slope
\[
                 \frac{1}{\prod_{k\ne i}(x_i-x_k)}.
\]
Thus, after the sites have been chosen, avoid at most \(t+1\) values
of \(\mu\) to make every weight a unit in a field. In the terminal
lift when \(p+1\) is a unit also avoid \(\mu=1/(p+1)\). The actual
degree-\(p\) moment then misses the next bush. If \(p+1\) is not a unit,
the cleared next tall-tree condition already rules out order \(p+1\).
The choices of the \(\mu\)'s are independent between lifts. Over a
semilocal ring choose them in each residue field after choosing the
sites, and lift by the Chinese remainder theorem.

There is no \(1/(t+1)\) in the order-\(t\) construction. In the
[one-order Newton rule](../../newton-tail-order-raising/NEWTON-TAIL.md#2-reverse-newton-integration-on-the-new-stages),
the reverse basis now has \(t+1\) covectors. The first \(t\) shift
equations divide by \(j+1\le t\); the last equation is directly
\(W_tS=0\). The full hull has degree \(t+1\) and is used only as a
nodal zero, not in a divided primitive. The one-order adjoints use
only \(j\le t-\lfloor t/2\rfloor-2\). The
[reflected two-order rule](../TWO-ORDER-NEWTON-TAIL.md#exact-high-degree-action)
uses only \(j<a=t-q-1\), where the monic representatives and the
second leading cancellation have their original paid indices.
For a prescribed early head, impose only those first \(a\) Newton
row equations, solved on the same last \(a\) pinned pivots as before,
not the unused equations at the end of the complete basis.
The degree cap on the old feed and the largest-child induction
are unchanged.

Use the new unsampled basic slot before the suffix, after the
protected copies and prescribed fresh rows. At \(t=2n+1\) for
\(n\ge100\), the \(a=n-1\) fixed pivots leave \(n+3\) head rows:
the same \(n\) designated slots and now three basic rows. At the
\(n=99\) bootstrap, the exact \(q=a=99\) lift from old order \(197\)
has \(101\) free head slots. The old Hilbert decoder through
size \(99\) still pays the first two pure size-\(100\) samples,
then the next two pure size-\(101\) samples for the base bank at
\(n=100\). The \(70\) startup preparations, warmup and later reuse
are unchanged. One extra unmerged row per lift adds only \(O(p)\)
to the already proved count. For targets below \(199\) one can use
only the one-order lifts after the two seeds; the fixed finite
range is absorbed in the absolute \(O(p)\) constant.

**Select the clocks with a coefficient bound.** Keep the fixed label
schedule of the above proof. In the product of clock gates include the
required variable-variable and variable-pin differences, each once,
and the scheduled mixed determinants. No weight numerator or terminal
hull gate is needed. Order the variables lexicographically with
younger births first, breaking same-birth ties chronologically.
The leading monomial selects the younger variable in each variable
difference. For each mixed determinant on \(h\) labels with quotient
dimension \(r+1\), the monomial \(\prod_i u_i^{r+1}\) reaches the separate
degree cap at every sampled variable. Its coefficient is the signed
size-\((r+1)\) Hilbert determinant and is a unit over each residue
field. It is therefore its lexicographic leading monomial and has
full total degree. The leading monomial of the product also has full
total degree and nonzero coefficient.

In any present or future lift, an older label that meets one born
at step \(n\) must come from a marked cohort born at \(m<n\)
with \(n\le m+L_m\). It cannot have expired already at \(n\).
Since \(L_m\le L_n\), there are at most \(L_n\) such older cohorts
with at most \(2L_n+6\) labels each. So earlier births charge at
most \(n+6L_n\) to the exponent of this new variable.
Let \(2N+1\le p<2N+3\) be the last odd lift. Each marked cohort
at birth \(m\ge100\) is pure through \(m+L_m+2\). In lift \(m+1\),
choose disjoint samples within it for the base bank (two marks) and
the deep bank at unchanged depth or the intermediate bank at a depth
increase (\(2L_m+2\) marks). Their sum \(2L_m+4\) fits within
\(H_m=2L_m+6\). At a depth increase the deeper bank uses the newly
prepared batch, not those marks. The bootstrap's size-100 and size-101
samples and the 70 startup preparations already come in distinct
batches; the virtual copies are never sampled. Thus each label belongs
to at most one mixed determinant. At odd lift \(2m+1\) the old order
is \(P=2m-1\); a nonempty mixed bank has \(2d-P-1>0\), hence \(d\ge m+1\).
It charges at most \(P-d+1\le N-1\) to each sampled label.

For \(n\ge108\) there are only \(n+3-t_n=H_n+P_n+3\le4L_n+11\)
actual head births, so same-birth pairs charge at most \(4L_n+10\)
to any variable. For \(99\le n\le107\) keep the looser bound \(n+2\),
also valid for the 101 free bootstrap rows. The nested fixed pin
sets contain at most \(N\) distinct pins. Combining the old-birth,
same-birth, pin and sample charges gives
\[
 \begin{array}{ll}
 (n+6L_n)+(4L_n+10)+N+(N-1)\le3N+10L_N+9,& n\ge108,\\[2pt]
 (n+6L_n)+(n+2)+N+(N-1)\le2N+257,& 99\le n\le107
 \end{array}
\]
since \(L_{107}=7\). The initial one-order lifts and the final even
lift have no reused labels, pins or mixed gates, so their bound stays
\(p\). The separate weight and final-exactness choice forbids at most
\(p+2\) values.

For a polynomial with a nonzero coefficient at a full-total-degree
monomial \(\prod_i u_i^{e_i}\), choosing \(e_i+1\) candidate values at
coordinate \(i\) suffices for a nonzero grid evaluation. Indeed, apply
in each variable the Lagrange coefficient functional at degree \(e_i\).
It kills any smaller exponent, and every other monomial of total
degree at most \(\sum_i e_i\) has a smaller exponent somewhere.
A field of the stated size supplies these grids. A semilocal ring
again uses the residue-field choices and CRT, making all scheduled
gate values units. The Newton solves, actual mixed samples, literal
folds, and count are those of the preceding construction.
This strengthens only the written coefficient-domain theorem, not
the finite table or the scope of the native Lean results.

**Limit of this gate-product certificate.** For \(N\ge108\), put
\(L=L_N\). Of the \(t_N\) labels copied into the last odd lift, at
least \(k=t_N-4(L-1)\ge N-8L-4>0\) were used in a deep or intermediate
bank immediately after birth: that bank used all but four marks in
each of the last \(L-1\) cohorts. For such a label born at \(m\),
the bank used \(P=2m+1\), \(d=m+L_m+2\). The unique top-total-degree
monomial of that determinant forces an exponent \(m-L_m\ge N-2L+1\).
The \(N-1\) fixed-pin factors in the last odd lift force a further
\(N-1\) powers of the same label. The selected labels occur together
in that lift, so their pair differences contain their Vandermonde.
Every term of this Vandermonde has exponents \(0,\ldots,k-1\) in some
order. Hence every monomial in the product's top-degree part has
some selected exponent at least
\[
                    2N-2L+k-1\ge 3N-10L-5 .
\]
Other factors only add exponents; cancellation cannot create an
absent monomial. For \(|K|\le3N-10L-5\) no other variable order or
full-total-degree monomial of this product can give a coefficient-grid
certificate. This does not rule out assignments by another argument,
a different schedule, or tableaux over those fields.

A [separate fixed-depth schedule and selective completion](TWO-COLOUR-PAID-FIELDS.md)
uses the same decoder to obtain a written \(p^2/8+O(p^{5/3})\)
bound for all paid fields and semilocal rings, without an extra
size condition. It changes the subleading count, not this proof.
