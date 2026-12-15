# The measured right end needs eight sites and one repeat fiber

**Result.** In the real ordinary order-14,
width-20, one-dead critical row-twelve receiver chart, assume the
actual supported model plane is `x^k P_1`, `1<=k<=5`, and
row nineteen is measured. All eight nonterminal tail sites must
then be measured. Only these two measured clock patterns can remain:

* Seven distinct labels, with one double at the last nonunit
  clock and canceled aggregate there.
* Six distinct labels, with one triple at the last nonunit
  clock and a nonzero aggregate there.

The continuation below rules out three different cubic reads in the triple. Both surviving patterns then have a canceled two-site cubic support at rows 12 and 19 or rows 13 and 19; the latter forces the row-12 clock to a fixed quartic. Neither placement is excluded. The unmeasured case is separate. No fifth-rank hypothesis, weight-sign condition, or order-fifteen identity is assumed.

## The applicable fifth ranks are automatic

Use the actual bank `S=12:20`, `I=12:19`,
`W=(F6^-|_S)^perp=span(Z,CZ,C^2Z,e20)`, monomial model
`x^k` for `Z`, and `s_i=b_i Z_i` on measured sites.
The rank-six bank gives `q6=5,r6=9`, and restriction is injective
on `F6^-` (hence on the earlier pure spaces). The outgoing
dead tap `z` gives `r5<=8`. In the formal rooms
```
T_i={Q in P_i : (B Q(1-c))|_S in F_i^-|_S}
```
the ranks give `dim T6=3, dim T5=6+q5-r5`.
As in the published degree/primitive growth proof in
`DIRK14-ROW12-MODEL-PLANE-AND-TERMINAL.md`, both the clock
`y` and primitive from zero advance `T5` into `T6`.
A finite nonzero polynomial space is not clock invariant,
so `dim T5<=2`. At dimension two, equality of clock growth
gives `T5=span(Q,yQ)`, `T6=span(Q,yQ,y^2 Q)`. The least
power of the primitive of `yQ` forces it proportional to
`y^2Q`, so `Q` is a monomial. But `y^a in T6` would
pair with the actual supported monomial model to give
`0=integral_0^1 x^k(1-x)^a dx>0`. Thus at most one
formal fifth direction is possible. Strict lower pure growth
gives `q5=f5^- >=3`, so the displayed count forces
`q5=f5^-=3,r5=8,dim T5=1`. Also `f4^-=2`.
In particular no lower total fifth rank gives an exception.

We use the following two-detector consequence: if the actual
`F4^-` is clock invariant then `f5^- >= f4^-+2`.
A direct proof in this setting is short. Work in reverse physical
chronology with `Y=I-C`, `N=A^T`, constant column `b` and
`U=F4^-`. Its clock blocks have coordinate sum zero because
`U` annihilates the forward constant. The exact scalar moments
give at least two distinct nonzero reflected clock labels with
nonzero aggregate of `b`: otherwise a polynomial
`y(y-a)^2` (or `y` if none) would give zero numerical moment
against strictly positive integral. Choose the first two nonzero
labels `a,b_*` detected in the reversed chronology, where a
detection means that the truncated `b` block is not matched
by the corresponding truncation of the clock block of `U`.
At each choose a linear read through its detection, annihilating
that block of `U` and reading the `b) block as one.

For `p(y)=y(y-a)(y-b_*)u(y)`, `deg u<=1`, the row
`p(Y)b` through the second detection is matched by some
`v in U`: the two detected blocks and the origin vanish,
and each other block is undetected. Clock invariance permits
combining the block matches. The actual fifth pure
`N p(Y)b - b Jp(Y) - N v` thus reads
`-Jp(a),-Jp(b_*)` by inclusive triangularity. Those two
coordinates are independent as `u` varies, since otherwise
a nonzero primitive of degree at most five would have the
three double roots `0,a,b_*`. They cost two dimensions
modulo `U`, as claimed. This contradicts the automatic
`f4^-=2,f5^-=3` whenever the fourth pure space is invariant.

## The paid mixed vector and seven measured sites

Let `d=Ac^2-c^3/3`, `lambda=c19`, and
`T=B_S^{-1} A_SS^T B_S`. The monomial-plane Gram proves that
row nineteen is the last nonunit site, `d19!=0`, and all
nonzero measured cubic reads are at `lambda`. The paid
six linear and three square moments give the linear and
square pools zero there. The positive degree-four clock
space gives at least five positive aggregate labels.
If the active measured fiber is a double, its two cubic
reads agree and its aggregate is canceled; otherwise the
fiber uses at least three sites. This leaves at least seven
measured sites: at least two plus five outside the canceled
pair, or at least three plus four outside the larger fiber.
So six or fewer measured sites cannot occur here.

Let `U_s` be the nondegenerate orthogonal complement of the
degree-four clock space in the diagonal form of the measured
weights `s_i`. Both `d` and `Td` on measured sites lie in
`U_s`: `Bd` is third pure, `A^T Bd` is fourth pure, and
the grade-six reflected clock room paired against the cyclic
bank pays through exponent four for the latter. Also
`<d,d>_s=<d,Td>_s=0`. For the mixed identity use the actual
ordinary rooted expression
`b^T[d (A(d Ztilde))]=0` with pointwise factors, where
`Ztilde` is the true sixth lift of `Z`. Its grade before
output is `3+(1+3+6)=13`. The dead-coordinate correction
vanishes since `(A^T Bd)_j=0` (fourth reflected pure
against the seventh-pure axis).

Write `tau=a19,19` and `V=(A^T-tau I) Bd`. Its
normalized suffix is `r=Td-tau d`. It is an actual fourth
pure, and `r19=0` because the only later stage is the
literal terminal with zero cubic. The terminal reflected
pure read is also zero. On measured sites `r in U_s` and
`r perp d`.

If exactly seven sites are measured, `U_s` is a nondegenerate
two-space with nonzero null vector `d`. Its orthogonal
line to `d` is that same line. Thus the measured `r`
is proportional to the measured `d`, and `r19=0`
forces it to vanish. Let `q` be the sole unmeasured
nonterminal site. Both `V|_S` and
`G|_S=((C-lambda I)Bd)|_S` are supported only at `q`.

If either is nonzero, choose that row as `E`. The two rows
`Bd,E` are independent by their tail reads and span
`F4^-` (dimension two). On the tail `CE=c_q E`;
the difference is a fifth pure, and injective restriction
lifts this equality globally. Likewise `(C-lambda I)Bd`
has tail read proportional to `E`; the difference is a
fourth pure and injectivity lifts the proportionality.
This makes `F4^-` clock invariant, impossible by the
two-detector consequence. If both tail rows vanish, restriction
injectivity makes both zero globally. Then the nonzero
`Bd` is a common eigenline for `A^T,C), and annihilates the
forward constant. Moving every word of `A,C` onto that line
shows it kills all forward words, contrary to the published
full `E11^+`. This excludes seven measured sites, with no
condition on the cubic at the unmeasured site.

## Eight measured sites: the only remaining fiber patterns

All sites are now measured. The same injectivity makes
`(C-lambda I)Bd=0` globally. Also `V!=0`, since otherwise
we get the common eigenline just excluded. If the actual
normalized `r` is supported on just one clock on the tail,
injectivity lifts its clock eigenrelation (a fifth-pure
difference) to `V`. Then `Bd,V` span the clock-invariant
fourth pure space, again impossible. We use this test below.

There are at least five distinct clock labels and at most
seven because of the active repeat. If there are five, all
aggregate weights are strictly positive: the degree-four
clock profiles interpolate their five values. Thus `U_s`
is the space of variations with zero `s)-pool separately
on each fiber. The active fiber cannot be a double, because
a double with nonzero cubic has canceled aggregate. If it
has four sites, all other fibers are singletons, so `r`
is supported only at `lambda`, impossible. If it has
three, the other five physical sites consist of three
singletons and one double at a clock `eta`. The
zero-pool subspace of the active triple is a nondegenerate
two-space: its constant has nonzero norm (positive aggregate).
The active `d` is a nonzero null vector in it and
`r|_lambda` is orthogonal to it. Hence `r|_lambda`
is proportional to `d`, and `r19=0` forces zero.
Only the outside double can carry `r`, also impossible.

With six distinct labels, either there is one triple or
there are two doubles. In the latter case the active double
has equal cubic reads and canceled aggregate. The mixed
identity gives its `r`-pool zero; since `r19=0` both
individual `r` entries there vanish. The five remaining
clock pools of `r) vanish by the five linear moments
and Vandermonde. Thus `r` is supported on the other
double, impossible. If there is one triple, it is the
active fiber. If its aggregate vanished, the linear
and square cubic pools, together with that aggregate,
would force each group of equal cubic reads to have
zero `s`-mass (Vandermonde among at most three values).
Every `s_i` is nonzero, and a heterogeneous triple has
a singleton value group, so all three reads would have to
agree. Then the mixed identity again kills the active
`r`-pool; other labels are singletons and their five
pools vanish by Vandermonde. This would confine `r`
to the one active clock, impossible. Its aggregate is
therefore nonzero.

Seven distinct labels mean just one double. It must be the
active repeat, with canceled aggregate and equal cubic
reads as already proved. The two displayed patterns are
necessary only. All mixed and linear tests above are paid
at order fourteen.


## A measured active triple cannot have three different cubic reads

**Result.** Keep the real ordinary
order-14 width-20 critical, one-dead row-twelve chart with
supported model plane `x^k P1`, `1<=k<=5`. Assume the
measured-terminal survivor of eight measured sites, six
distinct labels, and one triple of nonzero aggregate at
the last nonunit clock. Exactly three distinct cubic
reads on that triple are impossible. Its only possible
cubic pattern is an equal nonzero canceled pair and one
zero read. The surviving pair must occupy `{12,19}` or
`{13,19}`, with the fixed Jacobi clock condition in the
latter placement. Neither placement is excluded here.

### The triple and the actual reverse head

Use `S=12:20`, `I=12:19`, `B=diag(b)`, `Z` the
actual supported monomial column, and `s_i=b_i Z_i`.
Let the triple `F` be at `lambda=c19`; write
`m=sum_(i in F)s_i != 0`. The measured-terminal proof
gives `f5^-=3,f4^-=2`, the genuine cubic
`d=Ac^2-c^3/3` nonzero at nineteen and zero outside
`F` on the tail, and the two zero weighted pools
`sum_F s_i d_i=sum_F s_i d_i^2=0`.
Every nonterminal tail site is measured.

Let `tau=a19,19` and define `r` on live sites by
```
B r = (A^T-tau I)Bd
```
there. Its masked value at the dead site is zero
because the right side is fourth pure and the dead
axis is seventh pure. On the suffix this is exactly
`(T-tau I)d` for the actual normalized reverse
primitive `T=B_S^(-1)A_SS^T B_S`. Its grade-four
reflected source gives linear moments against the
signed `s` weights through exponent four. The paid
mixed cubic identity gives `sum_I s_i d_i r_i=0`.
The last actual primitive row gives `r19=0` and
the literal terminal read is zero.

On `F`, the `s`-diagonal form is nondegenerate, and
the constant is nonisotropic since its norm is `m`.
Its orthogonal complement is a nondegenerate two-space
with the nonzero null vector `d|F`. Orthogonality to
that vector forces the zero-mean part of `r|F` to be
proportional to it. Thus for real scalars `rho,gamma`,
```
r_i=rho+gamma d_i   (i in F).
```

The pooled linear moments of `r` across the six labels
form a one-dimensional Vandermonde kernel, and its pool
vector is not zero. Otherwise all five singleton reads
would be zero, so the fourth pure `Br` would restrict
to just one clock and injective pure restriction would
lift its clock eigenrelation. Also `Bd` itself is a
clock eigenvector globally by the measured-terminal
argument. If `Br` were zero, the cubic line would be
a common eigenline of `A^T,C` invisible to the forward
constant, contrary to full `E11^+`. Otherwise it is
independent of `Bd` by the nineteenth read, and would
give a clock-invariant fourth space, contradicting the
automatic fifth rank three by the two-detector lemma.
Thus every pooled entry in the barycentric line is
nonzero; in particular each of the five singleton
`r_i` is nonzero.

### The three-distinct alternative

Three distinct cubic reads must all be nonzero: if one
were zero and the two nonzero reads were different, the
two zero pools in degrees one and two would give a
nonsingular two-by-two system for their nonzero weights
times their reads. Hence in this alternative the
functions `1,d,d^2` on the triple are independent.

By the tight seams the true rooted sixth/seventh pure
spaces agree with the word spaces; masking the sixth
space gives `B F6^+=F6^-`, and every masked seventh
pure lies in `F7^-`. Both reflected pure spaces
restrict injectively to `S`. In particular `Bd^2`
is an actual sixth pure by the genuine rooted square,
and `C^j Br` belongs to the sixth reflected space
for `0<=j<=2`. The five rows
```
Bd, Bd^2, Br, CBr, C^2 Br
```
are independent: on five distinct singleton clocks
the last three are a nonzero column times degree-two
clock polynomials, while the first two restrict to
independent columns on the triple. They therefore
span the sixth reflected pure space.

Let `Ztilde` and the lift of `CZ` be the true forward
grade-six lifts (the difference from the supported
columns is only at the dead coordinate). Subtracting
their monomial models and using the five-row basis
gives on the live sites
```
Z  = c^k     + alpha d + beta d^2 + r P(c),
CZ = c^(k+1) + alpha' d + beta' d^2 + r Q(c),
                        deg P,deg Q <= 2.
```
The actual relation between the two supported columns
on the five singleton sites gives `Q=x P` identically:
its degree is at most three and all five singleton
`r` reads are nonzero. In particular `deg P<=1`.

There is also a true forward fourth-pure lift of `r`
on the live sites. Indeed take any actual forward
fourth pure `g`. Both `Bg` and `B C^2g` are sixth
reflected pures. The same five singleton sites compare
the moving multiplier for `g` with its second clock
advance; the degree-four polynomial difference has
five roots, so the multiplier for `g` is constant.
Thus on the live sites `g=a d+b d^2+t r`.
The genuine rooted test
`b^T[Ztilde d g]=0` costs `6+3+4=13` before the
output root. It puts the restriction of `g` to
`F` in the orthogonal complement of `d`, which
is exactly `span(1,d)` there since `d` is nonzero
and null and is orthogonal to the constant. The formula
for `r` and the independence of `1,d,d^2` force
`b=0`. The actual fourth forward pure space has
dimension at least two; masking it is injective
(the dead axis is not sixth pure). Hence some such
`g` has `t!=0`, giving the claimed actual fourth
pure `H=(g-a d)/t`. Its live reads agree with `r`.

The product `d H` is a genuine seventh pure.
On the tail its masked read equals that of
`rho d+gamma d^2`, by the affine triple formula
and the zero cubic outside the triple. Seventh pure
restriction injectivity therefore gives that
identity on **all live stages**. In particular on
live cubic-active sites `H=rho+gamma d`.

### A paid square and its contradiction

The signed clock space through degree four is positive
of dimension five, so its orthogonal complement on
the eight measured sites is nondegenerate of dimension
three. It contains the actual measured `d,r`.
These are independent because `d19!=0,r19=0` and
`r` has nonzero outside reads. They are orthogonal and
`d` is null. Thus `r` cannot be null too: a totally
isotropic subspace of a nondegenerate three-space has
dimension at most one.

But the actual forward lift, the model expression for
`Z`, and the terminal pure read give
```
sum_(i in I) s_i r_i^2 =
  b^T[c^k H^2] + alpha b^T[d H^2]
  + beta b^T[d^2 H^2] + b^T[P(c) H^3] = 0.
```
The first, second and fourth terms are genuine rooted
pures of grades at most thirteen (respectively
`k+8<=13`, eleven, and `12+deg P<=13`).
The apparently unpayable third contraction **reduces on
live sites** to
```
d^2 H^2 = rho^2 d^2 + 2 rho gamma d^3 + gamma^2 d^4 .
```
It therefore pays by the actual rooted grades six, nine
and twelve. This is the missing degree saving, not an
assumed weighted square of a reverse pure. It contradicts
non-nullness of `r` and rules out the three-distinct
alternative.

### The remaining triple reduces to the canceled pair

All three reads cannot agree: the nonzero nineteenth
read and the nonzero aggregate contradict the zero linear
pool. If there are exactly two distinct nonzero values,
group the two equations in degrees one and two by those
values. Their two aggregate weights would both vanish,
but a triple with two values has a singleton group,
impossible. Hence the two distinct values include zero.
A nonzero singleton would itself violate the linear pool.
The actual triple therefore has two equal nonzero reads
and one zero; the equal pair's signed weights sum to zero.

Use **those two sites**, not the whole clock fiber, as
the active canceled pair. The six remaining inactive
tail sites have distinct clocks, including the zero-cubic
site at `lambda`. The canceled-double proof uses just
these features: it globalizes the indicator by the
sixth-pure square, compares active fourth reads by the
paid product with `Ztilde d`, and uses Vandermonde
on the six inactive sites. Thus the same rank-three
single head and the placement `{12,19}` or `{13,19}`
hold. Removing the canceled pair also leaves the same
six-point quadrature for the terminal-subtracted measure,
so the fixed quartic condition for `{13,19}` applies
unchanged. The extra zero-cubic site at the same clock
does not turn either remaining placement into an exclusion.

## The measured canceled double has only one fourth head

**Result.** Keep the actual
`x^k P1` supported model plane in the real one-dead critical
DIRK14 row-twelve chart. Assume all eight nonterminal tail
sites measured, with seven distinct labels. By the measured
terminal test the sole double is at the last nonunit clock
`lambda=c19`, has canceled aggregate, and carries two
equal nonzero cubic reads. The true inactive fourth-head
clock band has rank exactly three and one fourth head.
The normalized reflected fourth head is proportional to
this actual forward head on every live site. The resulting
one-head case, and the separate triple pattern, are not
excluded here.

### The active pair forces the global mask and grade-four reads

Write `delta=d19` for the actual forward cubic read,
`S=12:20`, and `I0` for the six nonterminal sites outside
the active pair (their six clocks are distinct). The
sixth-pure masked identity
`B(d^2-delta d)` restricts to zero on `S`, as does
`(C-lambda I) Bd`. The pure restriction injectivity
lifts both equalities globally. The unmasked residuals
are true pures of grade at most six supported only at
the dead site, hence zero by its nonpure-axis guard.
Thus all nonzero cubic reads have value `delta` at
one clock `lambda`, even at the dead coordinate.

For every elementary profile combination `g` of grade
at most four the genuine rooted contraction
```
b^T[Ztilde d g] = 0
```
is paid at grade at most `6+3+4=13` before output,
since `Ztilde` is the actual grade-six lift and `d`
has zero model. The dead-coordinate lift difference is
invisible to output. On the tail only the active double
can read `d`, so the two nonzero opposite signed weights
`s_i=b_i Z_i` give equality of the two reads of `g).
The masked pure `B[d(g-g19)]` belongs to `F7^-` by
the ordinary product and terminal seam; its restriction
is zero on `S`. Hence all live cubic-active stages
have the same reads through grade four, exactly as in the
isolated single-read globalization.

Let `u=Ad-sigma d` and `v=A c^3-c^4/4-nu d`, with
the constants chosen to vanish on the live active set.
These are genuine fourth pures. Their first two clock
advances are still supported off that live set.
The head `u` is nonzero on live sites: otherwise it
would be a pure on the dead axis, hence zero, so the
nonzero cubic would be a common invisible eigenline of
`A,C`, contradicting the full eleventh reflected space.

### The six inactive reads pay enough linear moments

Let `L4` be the span of the heads on the live inactive
sites, `L5=L4+C L4` and `L6=L5+C^2 L4`. After masking
by `B` the tail restrictions of `L6` are injective and
supported on `I0`: they are reflected sixth pures with
zero active and terminal reads. No nonzero clock-invariant
subspace of `L6` is possible. If there were one, its
injective tail image would be invariant and supported
on six distinct clocks, so it would contain a physical
axis by diagonal polynomial projection. This axis cannot
be in the reflected sixth space, as the actual annihilator
column `Z` is nonzero on all six sites.

The rank of `L6` is at most four (the fifth independent
sixth pure `d` has disjoint live support). At rank four,
the head ranks must be two and three at grades four and
five: if either increment were zero in the wrong place,
`L4` or `L5=L6` would be invariant. Just as in the
isolated rank-four proof, the one-dimensional kernel of
`C:L4 -> L5/L4` then supplies independent `H,CH` in
`L4`. Choose true fourth lifts; their difference after
a clock advance is a pure of grade at most five on the
dead axis, hence zero. Therefore both `H,CH` would be
genuine grade-four pures.

Their advances include `C^3 H` at grade six. Pair them
with the three actual cyclic columns `Z,CZ,C^2 Z` to get
```
sum_(i in I0) s_i H_i c_i^n=0    (0 <= n <= 5).
```
There are just six distinct inactive clocks in this sum,
so Vandermonde gives zero reads, contradicting injectivity.
Thus rank four is impossible **by linear payments alone**.
Rank at most two would produce a nonzero invariant head
chain; rank three with two fourth heads would make either
`L4` or `L5=L6` invariant. Consequently rank is three
and `L4` is one-dimensional.

For any nonzero true fourth head `H`, the five moments
through exponent four on `I0` give the unique
barycentric line `s_i H_i = kappa/N0'(c_i)`, where
`N0(x)=product_(i in I0)(x-c_i)` and `kappa!=0).
The measured-fiber proof puts
`r=(T-a19,19 I)d` on exactly this same inactive support
and pays its five linear moments too; it is nonzero
by the fourth-pure and full-eleventh arguments. Thus
`r` is proportional to the actual forward head on
the six sites and both are zero on the pair and terminal.
Equivalently `(A^T-a19,19 I)Bd` is proportional to
`B H` globally, by injective pure restriction. No
forward/reverse ordinary order symmetry is assumed.

### The earlier active occurrence is in row twelve or thirteen

Let `p<19` be the other measured active site at `lambda),
`y=1-c`, and `tau=a19,19=(1-lambda)/2`.
Since `r_p=r19=0` and the suffix cubic has equal
nonzero values on the two copies, the true reverse tap row
has `T_pp+T_p,19=tau`. Also
`F5^-|_S=span(Bd,BH,BCH)|_S`:
the three columns are independent by the nonzero pair and
the six distinct inactive reads, and the fifth rank is three.
Hence every normalized fifth pure has equal reads at `p,19`.

Apply this equality to the actual primitive discrepancies
of `y^m`, for `m=1,2,3,4`. Since the two input clock
values agree and their diagonal/copy taps sum to `tau`,
subtracting the literal later row gives
```
sum_(p<i<19) T_p,i y_i^m=0       (m=1,2,3,4).
```
Also `T H` is a normalized fifth pure and is zero at
row nineteen, since `H19=H20=0`. Equality of its pair
reads gives `sum_(p<i<19) T_p,i H_i=0`.

If `p>=14`, there are at most four intervening sites.
The first four moments at their distinct nonzero `y)
values force those taps zero; at most one has `y=0`,
and the extra `H` equation forces its tap zero since
each inactive `H_i!=0`. Then in the actual normalized
reverse recurrence the two sites at the common clock
have only their copy block and the terminal as inputs.
Their copy aggregate is `tau`, and their terminal tap
agrees by `T1=y`. Starting from the normalized constant
one, induction over both clock and primitive shows their
reads are identical for **every** reflected word. This
contradicts full `E11^-` (the original rows just rescale
the two reads by their nonzero weights).

Thus `p<=13`, i.e. the earlier copy is row twelve or
thirteen. At `p=13) the five intervening sites must
all have nonzero reflected clock: with a unit-clock
site the preceding Vandermonde argument again forces
all five taps zero. The actual five-by-five matrix of
their `y,y^2,y^3,y^4,H` reads must be singular, since
otherwise the same full-word row-identification follows.
These are necessary placement and tap restrictions, not
a contradiction of the two remaining placements.

## A fixed Jacobi clock when the canceled double starts at thirteen

**Result.** In the measured canceled
double branch of the actual monomial model plane for critical
one-dead DIRK14, assume the earlier active copy is row thirteen.
Its six inactive nonterminal sites are row twelve and rows fourteen
through eighteen. The preceding singular tap condition forces
`c12` to be one of four fixed interior Jacobi roots. It does not
exclude the row-thirteen placement.

Write `a=c12`. The actual first four reflected-power taps and
head tap give a singular matrix on rows 14 through 18, with rows
`y,y^2,y^3,y^4,H`, where `y=1-c`. Those five `y` values are
distinct and nonzero. Thus a polynomial `P` of degree at most
four with `P(1)=0` interpolates the actual fourth head `H`
at all five intervening clocks.

On the six inactive sites the signed quadrature is exact
through degree eight for
```
mu = x^k dx - (1/56) delta_1 ,
```
since the two active measurements cancel at their common
clock. Its form on degree-four polynomials is positive
definite. Write `R` for the endpoint representer:
`<R,p>_mu=p(1)` for every `p` of degree at most four,
and `R(1)=<R,R>_mu>0`.

The actual head is orthogonal to clock polynomials up
through degree four, and `H-P(c)` is zero on the five
intervening sites. Hence for every such polynomial `p),
```
<P,p>_mu = -s12 (H12-P(a)) p(a).
```
The coefficient is nonzero (otherwise positivity forces
`P=0`, against the nonzero head reads). Taking `p=R`
and using `P(1)=0) gives `R(a)=0`. The polynomial
`R` has degree four and is the unique orthogonal
direction for weight `x^k(1-x) dx`: test the endpoint
representer by `(1-x)p) for degree-at-most-three
`p`; the subtracted endpoint term vanishes.

The actual formal fifth generator `Q(y)` gives the
same fixed direction. It is anchored at reflected
zero, and the supported cyclic tests against `Q`
and its first clock advance give
```
integral_0^1 x^(k+n) Q(1-x) dx = 0      (0<=n<=3).
```
For the third exponent use `C^2 Z` and the physical
fifth/sixth test `x Q(1-x)=Q(1-x)-(1-x)Q(1-x)`.
Thus `Q(1-x)=gamma (1-x)R(x)` with `gamma!=0`.

By the actual fifth-line membership, on all six inactive
sites `Q(1-c_i)=M(c_i) H_i` for an affine `M` (the
normalized fifth space is `span(d,H,CH)`). At row
twelve `Q(1-a)=0` and `H12!=0` give `M(a)=0`.
At the five intervening sites use `H_i=P(c_i)`.
The resulting equality
```
gamma (1-x) R(x) = M(x) P(x)
```
holds at all six distinct inactive clocks and has
degree at most five on each side; hence it is an
identity. In particular
```
M(x) proportional to x-a,
P(x) proportional to (1-x) R(x)/(x-a).
```
These are consistent factors, not a further contradiction.
In particular `P` represents evaluation at `a` up to
scale; it is not the endpoint representer `R`.


## The surviving measured pair must be unequal in the cyclic coordinate

**Result.** Consider either measured
terminal branch after the distinct-triple exclusion: the actual
nonzero cubic occurs on a canceled pair at `p,19`, where
`p=12` or `p=13`; possibly another site at the same clock has
zero cubic. All eight sites are measured. The six inactive
tail clock labels are distinct, and their actual single
fourth head is `H`. Then `Z` has no fifth-grade lift and
has **different** reads at the two cubic-active tail sites.
Their true output weights do not cancel, so at least one
additional earlier live cubic-active stage is necessary.
This is not an exclusion of either placement.

### The inactive Gram forbids a shorter lift

With `s_i=b_i Z_i`, the canceled cubic pair contributes
zero aggregate to scalar moments. On the six remaining
measured sites the form of `s_i) is nondegenerate and
its degree-four clock space is positive of dimension five.
The nonzero actual head `H` annihilates that space by its
five paid linear moments. It therefore spans the
one-dimensional nondegenerate complement, and
```
sum_(inactive tail) s_i H_i^2 != 0.
```
If the supported `Z` had a true fifth-grade lift,
the same scalar would be its genuine rooted square
pairing with `H^2`, paid at `5+4+4=13` before
output. It would vanish. Thus the grade-six lift of
`Z` cannot be shortened.

### Rank five forces a nonzero extra direction at the pair

The live fourth heads have rank one and their two clock
advances give three independent inactive pure columns
`H,CH,C^2H`. Choose a fifth independent sixth pure
`K` after adjoining `d`. It must have unequal readings
on the active pair. Otherwise every sixth pure would
agree there; subtracting a multiple of `d` would
make it zero at both active sites. On the six inactive
tail sites its three clock moments vanish (pairing with
`Z,CZ,C^2Z`), leaving at most three independent
inactive reads. There is also the terminal zero and
only one possible constant pair read. Injectivity of
the masked sixth restriction would force total
rank at most four, contrary to rank five.

On live sites the two true sixth lifts therefore give
```
Z  = c^k     + alpha d + H P(c) + gamma K,
CZ = c^(k+1) + beta  d + H Q(c) + gamma' K,
                                  deg P,deg Q<=2.
```
The pair shares clock `lambda` and has equal cubic
reads, with `H=0` there, so comparing the two
differences gives `gamma'=lambda gamma`.
If `gamma=0`, comparison on the six distinct
inactive sites (all `H_i!=0`) gives `Q=xP` identically,
hence `deg P<=1`. Then `c^k+alpha d+H P(c)` is a
true fifth-grade lift of `Z`: its difference from
the actual sixth lift is a sixth pure supported only
at the dead site, hence zero (or use simply the
definition of a lift on live coordinates). This is
impossible by the inactive Gram. Thus `gamma!=0`
and the real `Z` reads differ on the pair.

Since `b_p Z_p+b19 Z19=0` and their `Z` reads are
nonzero and unequal, `b_p+b19!=0`. The global live
active pool has weight sum zero from the ordinary cubic
and its indicator value, so another earlier live site
has the same nonzero cubic and the same clock. This third
or later live active site must precede row twelve.
Together with the strict inactive inertia bound for
rank three (the six distinct inactive measured sites
exclude any invariant head-band line, so the next clock
requires one additional orthogonal dimension), the global active set now has size three,
four, or five.

### A single unresolved sixth-pure contraction

On the live sites one can refine the highest-degree
coefficient using the actual seventh image. Since
`(C-lambda I)K` is seventh pure and zero at the active
pair, its masked tail reads lie entirely on the six
inactive nodes and have the two clock annihilations
from the seventh pure seam `F7^-=(E6^+)^perp cap e20^perp`,
testing the two supported degree-six lifts (the masked
row is zero at the dead coordinate). Equivalently
they are the four-dimensional moving tail space
spanned by `H,CH,C^2H,C^3H) after masking (their
barycentric numerators have degrees zero through
three). Thus
```
(C-lambda I)K = H S(c)      on live sites,     deg S<=3.
```
Here the tail equality lifts by injectivity of the masked
seventh pure restriction. Comparing `CZ-lambda Z`
above (the active pair read is zero) gives coefficient relation `p2+gamma s3=0`,
where `p2=[x^2]P` and `s3=[x^3]S`: its pure
part has degree at most six, so it cannot contain
a nonzero `H C^3` multiplier with zero active pair read
(the inactive sixth-pure numerator has degree at most
two on those six distinct nodes).

On expanding the nonzero inactive Gram against `Z`,
all terms pay at order fourteen except
```
gamma b^T[H^2 (K - s3 C^2 H)]
   = sum_(inactive tail) s_i H_i^2 != 0.
```
This is one true sixth pure against two true fourth
pures, hence ordinary order fifteen. No claim is made
that this contraction is a paid zero in order fourteen.
In particular its nonvanishing obstructs treating the
contrast `K-s3 C^2H` as a mere fifth-grade profile.


## The surviving measured triple selects a terminal Jacobi clock

**Result.** Keep the surviving measured
triple at the last nonunit clock: two equal canceled nonzero cubic
reads, at rows `p,19` with `p=12` or `13`, and a third measured
same-clock site `q` with zero cubic. In the monomial advancing-plane
chart this forces exactly **six live stages** at that clock and
forces the clock to be one of the six proper Jacobi roots of the
terminal model. The zero-cubic observed member cannot be row twelve,
even when `p=13`. This is a restriction on the survivor, not a
full exclusion.

### Two clock-local invariant directions

Use the preceding measured canceled-pair result. Write
`lambda=c19` and let `H` be the true fourth head, nonzero
on all six inactive measured sites and zero on the live
cubic-active set. The global cubic `d` is a constant
nonzero indicator on its own live support at `lambda`.
The active pair has opposite signed measurements and
different reads of the extra sixth pure `K`. On live sites,
```
(C-lambda I)K = H S(c),        deg S<=3 .
```
See the seventh tail extension in the separate survivor note.
At `q`, the left side is zero and `H_q!=0`, so
`S(lambda)=0`. Put
```
v = K - H [S/(x-lambda)](C).
```
It is a true sixth pure (the quotient has degree at most
two), supported on the single clock `lambda` on live
sites. Its readings on the active pair differ. Its masked
tail pairing with the supported `Z` is zero, so the
opposite signed weights of that pair require `v_q!=0`.
The same argument also explains why `S(lambda)=0)
is impossible in the branch without the third site: if
only the active pair had that clock on the suffix, the
nonzero difference would be uncancelled.

Now the previously identified nonzero inactive Gram is,
up to a nonzero factor, `b^T(v H^2)`. Indeed the sixth
contrast in that calculation is
`K-[x^3]S C^2H`; its difference from `v` is
`H` times a polynomial of degree at most one, whose
product with `H^2` is paid at grade thirteen. Also
`b^T(v H)=0` is genuinely paid (grade ten).
Since `b_q v_q H_q!=0`, there is another live inactive
site of that same clock with `v_i H_i!=0`. In fact
some such site must have `H_i!=H_q`, otherwise
`b^T(v H^2)=H_q b^T(v H)=0`. This other site is before
row twelve.

### Terminal model and exact clock multiplicity

The actual live sixth pure room is
`span(d,v,H,CH,C^2 H)`: replacing `K` by `v`
does not change the span. Both `d,v` are clock
eigenvectors on live coordinates, with eigenvalue
`lambda`. The published exact seam
`BF7^+=F6^-+CF6^-` therefore gives the live seventh
pure room `span(d,v,H,CH,C^2H,C^3H)`.
The literal terminal axis in grade seven has scalar
model `phi(x)=xD6(x)`, with `D6(1)=1` and
`D6` orthogonal for `x(1-x) dx`. Consequently on
the live coordinates
```
e20 = phi(c) + alpha d + beta v + H J3(c),  deg J3<=3 .
```
Here `J3` denotes a polynomial multiplier, not
integration. Comparing on the two active sites gives
`beta=0` because their clock and nonzero cubic agree,
their head is zero, and their `v` reads differ.
At the two inactive `lambda` sites with different head
reads just proved, it follows that
`J3(lambda)=phi(lambda)=0`. Since `lambda=c2!=0)
and is nonunit, it is a proper root of the fixed
terminal degree-six Jacobi polynomial.

Let `m_lambda` count all live sites at this clock.
The restrictions of `1,d,v,H` to its sites have
rank four: a linear relation first compares the
active pair to kill the `v` coefficient, then the
two inactive unequal `H` reads to kill the constant
and head coefficients, then the nonzero active
read to kill the `d` coefficient. The live word
space through grade seven restricts to exactly
this trace, since it is generated by clock powers
and the displayed pure room. Hence its
annihilator supported only on the live `lambda`-block
has dimension `m_lambda-4` and belongs to `F6^-`
by the tight seam `F6^-=(E7^+)^perp`.

On this block the subspace of `F6^-` is exactly
`span(Bd,Bv)). Indeed in the sixth pure representation
any extra moving term is `BH` times a polynomial of
degree at most two; it must vanish at the five measured
singleton clocks outside `lambda`, where the head
is nonzero, and is thus zero. The two invariant rows
are independent by their different active pair readings.
This proves `m_lambda-4=2`, i.e. **six** live sites
at the last nonunit clock. At least three of the six
are cubic-active (the measured pair plus the earlier
weight-canceling partner), and at least two are
cubic-zero, so the global live active count here is
three or four.

Finally if `q=12`, the active pair must be `{13,19}`.
The fixed-quartic test for that placement forces
`lambda=c12` to be a root of the degree-four
orthogonal polynomial for `x^k(1-x) dx`. The companion
exact check verifies orthogonality of the explicit
integer representatives and reports `gcd(D6,R_k)=1`
modulo 101 for all five models, with unit leading
coefficients. Thus no common real root exists and
`q!=12`. The observed zero-cubic member of the
triple is always an intervening site. No unpaid
order-fifteen moment is asserted to vanish.

### Four active live sites are impossible

The exact six live sites at `lambda` consist of three
tail sites (the active pair and the measured cubic-zero
site) and three sites strictly before row twelve.
If four are active, the earlier three consist of two
active and one inactive. In the live model formula for
`Z`, replace `K` with `v+H S/(x-lambda)`; at the
two earlier active sites `Z=0` and `H=0`, so their
`v` reads agree (the `v` coefficient is the nonzero
survivor coefficient). The single earlier inactive
site has nonzero `v` by the paid cancellation
`b^T(v H)=0` with the measured inactive site.

Consider the actual genuine grade-six column
```
U_lambda = [phi(x)/(x-lambda)](c) + H [J3(x)/(x-lambda)](c).
```
Both displayed divisions are polynomial divisions, because
`phi(lambda)=J3(lambda)=0`; the multiplier of `H`
has degree at most two. On live sites off `lambda` its
read is `e20/(c-lambda)`, from the terminal model
identity and the support of the cubic. On the active
`lambda` sites its read is `phi'(lambda)`, regardless
of the physical position. Add a multiple of `v` to
kill its read at the earlier inactive site, then a
multiple of `d` to kill the common value at the two
earlier active sites. This grade-six profile now
vanishes strictly before row twelve at **all live**
sites.

Subtract its possible dead-coordinate read. Since the dead
axis is seventh pure, this gives an actual supported vector
in `W0=W cap C^(-1)W`: the lift has grade six and its
one clock advance has grade seven. The scalar model of
the supported vector is still `phi(x)/(x-lambda)`.
The scalar room of `W0=L+span(e20)` is
`x^k P1 + span(phi)`. This model has degree six, so
the coefficient of `phi` of degree seven is zero.
But `phi/(x-lambda)` is not in `x^k P1`: for
`k<=4` compare degrees, and for `k=5` compare the
simple zero at the origin with divisibility by `x^5`.
This contradiction excludes four live active sites.

Exactly three live sites are now cubic-active (one
early and the pair), with the other three live
`lambda` sites inactive (two early, one measured).
Their head reads are all distinct, and their `v`
reads are all nonzero. Indeed `b^T v=0` and
`b^T(d v)=0` imply zero `b v` mass on these three
inactive sites, and `b^T(v H)=0` supplies the first
head moment. If there were at most two head values,
these would force the second head moment zero too,
contrary to `b^T(v H^2)!=0`. With three distinct
head values, a nonzero vector in that two-row
Vandermonde kernel has no zero entry. No exclusion
of this three-active configuration is claimed.

Run `python3 -B dirk14-measured-triple-jacobi-check.py` for the exact Jacobi conditions and common-root check.


## The pure measured double has exactly three live cubic-active sites

**Result.** Consider the measured
canceled-double survivor with **seven** distinct measured labels,
so there is no additional same-clock zero-cubic tail member.
The common active clock `lambda=c2=c19` has exactly three live
cubic-active stages (one early and the measured pair). It has
no inactive live stage there unless it is a proper terminal
Jacobi root; at a terminal Jacobi root it has exactly one
such inactive live stage, necessarily early. The paired
placements `{12,19}` and `{13,19}` are not excluded.

### The invariant subspace at this clock

Use the preceding survivor decomposition, in which the actual
fourth head is `H`, the extra sixth pure `K` reads differently
on the measured active pair, and on the live sites
```
(C-lambda I)K=H S3(c),     deg S3<=3 .
```
Here `S3(lambda)!=0`: otherwise
`K-H[S3/(x-lambda)](C)` would be a sixth pure supported
on the live lambda block, and its signed active-pair pool
would be nonzero because its two reads differ. There is
no other lambda site on the suffix, so this contradicts
pairing with the actual supported `Z`.

It follows that `H=0` at **every** live lambda site,
including any inactive one. The part of the global
reflected sixth space supported on this live block is
exactly `span(Bd)`. Indeed the live sixth pure basis is
`d,H,CH,C^2 H,K). If a combination supported on the
block has `K`-coefficient `beta` and moving part
`H P2(c)`, then on the six distinct measured inactive
clocks (all different from lambda), the nonzero head
and the primitive relation give
```
beta S3(x) + (x-lambda) P2(x)=0 .
```
The degree is at most three, so the equality at six
points is identical. Evaluating at lambda gives
`beta=0`, then `P2=0`. Thus only `Bd) remains.

The live seventh pure room follows from the published
mask identity `BF7^+=F6^-+CF6^-`: it is
`span(d,K,H,CH,C^2H,C^3H)`, since the additional
clock on `K` has the displayed relation. The trace of
`E7^+` at the live lambda block is therefore exactly
`span(1,d,K)` there. Its rank is two if all sites are
active, or three if one is inactive: compare the two
different active `K` values and then an inactive `d=0)
read. The full trace annihilator supported in the block
is precisely the one-dimensional reflected sixth
subspace just calculated (the tight seam
`F6^-=(E7^+)^perp`). Thus the number of live lambda
sites is three in the first case and four in the
second. There are already at least three live active
sites: the observed measurement pair does not cancel
in the original output weights, so the
actual cubic weight pool needs an additional early
active site. The stated exact active/inactive counts
follow.

### Jacobi clock if and only if the inactive site exists

The literal terminal axis now has live representation
```
e20 = phi(c) + alpha d + beta K + H J3(c),
```
with `phi=xD6` its fixed Jacobi model, and `J3` of
degree at most three. The active pair has equal clock
and cubic and different `K` reads, forcing `beta=0`.
Since `H` vanishes at every live lambda site, an
inactive lambda site would give `phi(lambda)=0`.

Conversely suppose `phi(lambda)=0` and there is no
inactive lambda site. Divide
`J3=eta S3+(x-lambda) Q2` with `deg Q2<=2`
using `S3(lambda)!=0`. The genuine grade-six column
```
U_lambda = [phi(x)/(x-lambda)](c) + eta K + H Q2(c)
```
has read `e20/(c-lambda)` on live sites off lambda.
At the sole early active lambda site its read can be
canceled by subtracting a multiple of `d`.
Hence after removal of any dead-coordinate read it
is a supported vector with true grade-six lift.
Such a vector is in `W0`, so its scalar model has
to belong to `x^k P1+span(phi)`. But the model
`phi(x)/(x-lambda)` has degree six, rules out the
degree-seven terminal component, and is not in
`x^k P1` (degree if `k<=4`, or simple origin zero
if `k=5`). Contradiction. Exactly one early live
inactive lambda site is therefore required when
lambda is a Jacobi root.

In the group of three live active sites, all three
`K` reads are distinct. The equations
`sum_D b=0,sum_D b K=0` follow from the cubic and its
product with the true sixth pure. Two value groups
would force each aggregate to vanish, impossible
for a singleton group. Consequently
`sum_D b K^2!=0` by the three-node Vandermonde.
Equivalently `b^T(d Z^2)!=0`, since on that block
`Z=constant+gamma K` with `gamma!=0`. This last
expression is an **order-sixteen** contraction,
not a paid zero at order fourteen.

Finally, if the one early inactive lambda site
sees only one earlier distinct nonzero label
`t!=lambda`, its zero cubic **and** zero fourth
primitive defect (both `d,H` vanish there) give
`t=lambda/2`. The pooled primitive weights on
`0,lambda/2,lambda` are exactly
`lambda/6,2lambda/3,lambda/6` by the first three
power moments. The actual tap from the sole early
active stage to this inactive site is zero because
`Ad` vanishes there and the dead stage cannot yet
tap it. This is a conditional local shape, not
a promise that only one buffer occurs.

## One scalar determines the earlier copy's reverse taps

**Result.** Keep the pure measured
canceled double of the real ordinary width-20 DIRK14 monomial
plane. The two cubic-active tail rows are `p,19` with
`p=12` or `13`; the other six nonterminal tail clocks are
distinct and inactive. The actual reverse taps from row
`p` into those six sites are determined up to one nonzero
scalar by a fixed endpoint kernel. This is an exact
smaller residual, not an exclusion of either placement
or of any allowed common clock.

### The endpoint representer selects the unique tap direction

Write `I0` for the six inactive nonterminal tail sites,
`s_i=b_i Z_i`, and `T=B_S^(-1) A_SS^T B_S` for the
actual normalized reverse primitive. Set `y=1-c` and
`tau=a19,19=(1-lambda)/2`. Let `H` be the one genuine
fourth head; normalize it by
```
s_i H_i N'(c_i)=1  (i in I0),     N(x)=product_(i in I0)(x-c_i).
```
This is allowed by the nonzero barycentric line of the
six inactive reads. The polynomial quadrature on `I0`
is exact through degree eight for the signed functional
`mu=x^k dx-delta_1/56`: only the canceled pair's
measure was removed. In the diagonal form of weights
`s_i` on `I0`, the degree-four clock space has a
positive Gram and `H` spans its nondegenerate
one-dimensional orthogonal complement.

With `ell_i=T_p,i` on `I0`, use zero entries before
row `p`. The paid placement equations already give
```
sum ell_i y_i^m=0   (1<=m<=4),       sum ell_i H_i=0 .
```
Thus the vector with reads `ell_i/s_i` is orthogonal
to `(1-x)P3` and to `H`. The latter puts it in
the degree-four clock space, since that positive
five-space has full orthogonal complement `span(H)`.
Within the clock space, the former four equations
leave exactly the endpoint evaluation representer
`R`, normalized by
```
<R,f>_mu=f(1)   for every f in P4.
```
Therefore for some nonzero real `t`,
```
T_p,i=t s_i R(c_i),          a_i,p=t b_p Z_i R(c_i)
                                      (i in I0).
```
Here `t!=0` because if the intervening taps were all
zero the two normalized reflected rows would agree
on every word, contrary to full `E11^-`. The shape
formula is valid also at row twelve when `p=13):
there the structural zero on the left forces
`R(c12)=0`.

The representer is a degree-four polynomial and is
proportional to the fixed orthogonal direction for
`x^k(1-x) dx`: test it against `(1-x)P3`.
Thus the published formal fifth generator
`Q(1-x)` is proportional to `(1-x)R(x)`.
On actual inactive sites it equals `H` times a
nonzero affine polynomial, by the normalized
fifth basis `d,H,CH`. This multiplier is not zero:
otherwise a nonzero formal polynomial of degree
five would vanish at all six distinct inactive
labels. Since `H_i!=0`, at most one inactive
site can have `R(c_i)=0`. Hence:

* If `p=12`, at least five of the six actual later
  inactive taps `a_i,p` are nonzero.
* If `p=13`, row twelve is the unique omitted
  root and **all five** actual intervening taps
  `a_i,p` are nonzero.

### Exact endpoint and sixth-pure calibrations

The active copy tap sum is `T_pp+T_p,19=tau` from
the actual cubic-head read. Since `sum_(I0) s_iR(c_i)=1`,
the exact first reflected identity `T1=y` gives
```
T_p,20=tau-t,                 a20,p=b_p(tau-t)/b20.
```
Define the signed row `omega` supported on `I0`
by `omega_i=s_i R(c_i)`. Then the entire normalized
reverse row difference is explicitly
```
(e_p-e19)^T T
  = a_pp(e_p-e19)^T + t(omega^T-e20^T).
```
In particular the endpoint and active row corrections
do not add another tap degree of freedom.

There is a canonical true forward sixth pure whose
live reads equal the normalized `T(CH)): indeed
`A^T C B H` is an actual reflected sixth pure,
and `BF6^+=F6^-`. Call this lift `K^flat`.
The literal right end gives `K^flat_19=0`, while
the row-difference formula gives
```
K^flat_p = t sum_(i in I0) s_i c_i H_i R(c_i)
         = t · leading_coefficient(R) != 0 .
```
The second equality is exactly the top coefficient
of degree-five interpolation on the six distinct
inactive clocks, by the barycentric normalization.
Thus `K^flat` is the extra pure outside
`span(d,H,CH,C^2H)), determined from the actual
matrix rather than an arbitrary complement. In the
monomial lift decomposition the coefficient of
`K^flat` in `Z` is consequently calibrated as
```
(Z_p-Z_19)/(t · leading_coefficient(R)).
```

These orthogonal mean tests give a unique tap
direction and the explicit endpoint correction,
not a determined scale `t` or a restriction forcing
`lambda` to be a terminal Jacobi root. The previously
proved Jacobi-root dichotomy concerns whether an
additional live inactive lambda site exists. No
higher-order square is used here.
