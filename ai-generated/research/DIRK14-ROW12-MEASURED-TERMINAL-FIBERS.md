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
