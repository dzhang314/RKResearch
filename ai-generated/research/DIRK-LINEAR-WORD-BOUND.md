# Stage lower bounds from time-dependent linear equations

The same local matrix estimate counts forward and backward defects.
Used from both ends, it gives stronger bounds than the one-sided
estimate below. The linear-word bounds are verified in Lean. The results need only the order conditions
for time-dependent linear systems, except for the stated one-stage
surplus for full rooted order.

The [later double-gain proof](DIRK14-PRIMITIVE-CORE.md#consequence-for-dirk-stage-counts) lowers the second DIRK threshold from ten to eight. Its stronger stage counts are written results; the table and Lean certificates below retain the earlier threshold.

The [shared-source proof](DIRK-GRADE-SEVEN-SHARED-SOURCE.md#the-new-balanced-count) now also pays the second DIRK threshold at grade seven cumulatively. The [native cumulative theorem](../lean/RKCert/ReviewedNative/Chronological/DIRKWordEarlyCount.lean) verifies that count over nonzero commutative unital rings for word order at least 14, giving 1,318 at order 256. It does not claim that grade seven alone always gains two or that the earlier rooted surplus is additive.

The [unified early-rank proof](DIRK-EARLY-GAINS.md#count) pays the second DIRK threshold at grade six cumulatively. The [native Lean proof](../lean/RKCert/ReviewedNative/Chronological/DIRKWordEarlyCount.lean) certifies this count over nonzero commutative unital rings for word order at least 12, giving 1,320 stages at order 256.

The [third-rank proof](DIRK-THIRD-GAIN.md) replaces 21 by 20 for the third
threshold in the written balanced count, starting at order 40. It retains
the table below as the earlier Lean-verified baseline.

The [shared higher-rank theorem](DIRK-HIGHER-GAIN.md#the-resulting-uniform-floors)
improves every written DIRK threshold from the third onward by two grades.
The [grade-eighteen proof](DIRK-THIRD-GAIN-18.md#consequence-for-the-stage-floor)
then lowers the third threshold from 19 to 18, giving 1,342 stages at order 256. The [fourth-rank improvement](DIRK-FOURTH-GAIN-33.md#stage-count)
raises it to 1,344. The [general first-deficient proof](DIRK-ALL-FIRST-DEFICIENT.md#consequence-for-the-uniform-stage-count)
raises it to **1,350**. The [general Lean theorem](../lean/RKCert/ReviewedNative/Chronological/DIRKWordThirdGainClosed.lean)
now certifies this strengthened count for every word order at least
twelve. The older calculation below is retained for comparison.

## Count the same residual layers from both ends

In the earlier calculation, at order 256, linear word conditions alone force **1312 DIRK stages**
and **1427 ERK stages**. Ordinary rooted order raises the explicit bound to **1428**. The
change is to stop near the middle and use the same matrix estimate on
both sides. There is no need to turn the backward rows into a tableau
or divide by individual weights.

For \(p\ge4\), set \(q=\lfloor p/2\rfloor\), \(v=p-1-q\), and take
the following sequence of first eligible grades:
\[
\begin{array}{c|ccc}
 &d_1&d_2&d_k\ (k\ge3)\\ \hline
 \mathrm{DIRK}&3&10&2k^2+k\\
 \mathrm{ERK}&2&6&2k^2-k+1 .
\end{array}
\]
Over **any nonzero commutative unital ring**, the denominator-cleared
word conditions through order \(p\) imply
\[
 s\ \ge\ \left\lceil p/2\right\rceil+1+
       \sum_{d_k\le q}(p+1-2d_k).
\]
The [Lean theorem](../lean/RKCert/ReviewedNative/Chronological/WordRankBudget.lean)
checks this bound over nonzero commutative unital rings for both forms
of triangularity and both parities. For ERK at \(p\ge10\), the
additional one-stage surplus under ordinary rooted order is also
[verified](anchored-chronological-rank/RKPaidTwoSidedStageBound.lean).
See the [typed replay](anchored-chronological-rank/REPLAY.md#ordinary-rooted-erk-surplus).

### Pairing the two filtrations

The tall word makes \(p!\) a unit. Pass to one maximal residue field
before computing dimensions or choosing nonzero coordinates. Let
\(C\coloneqq\operatorname{diag}(A\mathbf1)\). On either side
generate vector-polynomial pairs starting at \((g,1)\), with data
\[
 (T,Z,g)=(A,C,\mathbf1)\quad\text{or}\quad
 (A^{\mathsf T},I-C,\mathbf b).
\]
Each application of \((T,J)\) or \((Z,x\cdot)\) costs one grade,
where \(Jx^a=x^{a+1}/(a+1)\). Take linear spans through grade \(j\).
For the stronger explicit bound use all rooted tree profiles on the
forward side. The backward side is unchanged.
Write \(F_j^+,F_j^-\) for vectors paired with zero on the forward and
backward sides.

If \((u,f)\) is forward and \((w,h)\) backward, then
\[
 w^{\mathsf T}u=\int_0^1 f(x)h(1-x)\,dx
 \qquad(\text{sum of grades}\le p-1).
\]
The backward constant is precisely the assumed output condition.
Moving \(I-C\) across the pairing multiplies the forward model by
\(1-x\), and moving \(A^{\mathsf T}\) across uses
\(\int (Jf)(x)h(1-x)\,dx=\int f(x)(Jh)(1-x)\,dx\) on the unit
interval. The boundary product vanishes and has degree at most \(p\).
This proves the [backward pairing](erk-shared-residual-stage-lower/rk-erk-reverse-plus-one.md#backward-pairs)
by induction. In particular \(F_q^+\subseteq(F_v^-)^\perp\).

### One rank step, with no physical endpoint assumption

For either sign and \(d_k\le j+1\le q\), we claim
\[
 \dim F_{j+1}^{\pm}-\dim F_j^{\pm}\ \ge\ k .
\]
Put \(d=d_k\). In the backward case first reverse the physical
coordinate order, so \(T\) is lower triangular in both cases.
For the matrix lemma only, adjoin one isolated leading coordinate:
\[
 T'=0\oplus T,\quad Z'=0\oplus Z,\quad
 U=0\oplus F_j^\pm,\quad V=0\oplus F_{j+1}^\pm,\qquad
 H(P)=(P(0),P(Z)g).
\]
This does not change either defect dimension. We have
\(U+T'U+Z'U\subseteq V\). On polynomials of degree less than \(d\),
\[
 H(xP)=Z'H(P),\qquad H(JP)-T'H(P)\in V,
\]
since the latter two physical vectors represent the same polynomial
through grade \(d\). These identities include \(P=1\), even when
\(A^{\mathsf T}\mathbf b\ne (I-C)\mathbf b\).

If \(H(P)\in U\) for \(\deg P\le d\), then \(P=xQ\) and
\((0,P)\) is a physical pair through grade \(\max(j,d)\).
Pair it with the opposite clock polynomials \((1-x)^i\),
\(0\le i<d\), changing variables on the backward side. This gives
\(\int_0^1 x^{i+1}Q(x)\,dx=0\).
The grade used is at most \(\max(j,d)+d-1\le p-1\).
The shifted Cauchy matrix \((1/(i+l+2))_{i,l<d}\) is invertible
since all denominators and nonzero differences are units. Thus \(P=0\).

Let \(M\) be chronological normalization (subtract the unique
element of \(U\) matching the pivot entries) and let \(L\) restrict
to the retained rows. The [compression construction](../lean/RKCert/ReviewedNative/Chronological/Band.lean)
applied to the first \(d\) divided powers gives an invertible
\(d\)-column matrix with columns \(\mathbf h_i=LM E_i\), \(0\le i<d\),
where \(E_i=H(x^i/i!)\). The retained primitive \(B\) is lower
triangular, strictly so for ERK, and acts on each basis column as
\(B\mathbf h_i=LMT^\prime M E_i\). The virtual origin is the first retained
row: its constant entry is one and it has no predecessors.

For the sharper estimate, also set \(\mathbf h_d=LM E_d\), without any
independence requirement. Since \(d\le j+1\), both normalized
errors below belong to the same space \(W=LMV\), even for \(i=d-1\):
\[
 \mathbf h_{i+1}-B\mathbf h_i=
 LM\bigl(E_{i+1}-T'E_i+T'(E_i-ME_i)\bigr),\qquad
 (i+1)\mathbf h_{i+1}-X\mathbf h_i=LMZ'(E_i-ME_i).
\]
Here \(X\) is the clock diagonal on the retained rows, and the
formula for \(B\) uses the lifted primitive \(T'\). The two identities
are the usual residual calculations, carried one coefficient further.
Every vector of \(W\) has first entry zero, and
\(\dim W\le\dim V-\dim U\).
The [sharper triangular rank lemma](ANCHORED-CHRONOLOGICAL-RANK.md)
applies with width \(d\), giving \(2k^2+k\) for DIRK
and \(2k^2-k+1\) for ERK.
The only exception retained in the table is ERK at \(k=2\):
the [seven-row obstruction](../lean/RKCert/ReviewedNative/Chronological/JetReduction.lean)
gives \(d_2=6\) rather than seven, using the first \(d+1\)
columns without the extra coefficient. Here \(p\ge12\) pays the
integers through seven.

### Physical dimensions at the middle

At each step the applicable \(k\)'s form an initial segment. Counting
them through grades \(q\) and \(v\) gives, for each \(d_k\le q\),
\[
 (q-d_k+1)+(v-d_k+1)=p+1-2d_k
\]
dimensions in the sum of the two defect ranks. The second count can
be zero. For DIRK these counts start *after* grade two on both sides;
for ERK they start after grade one. Also, for ERK with ordinary rooted order and \(p\ge10\), the
[grade-five argument](../lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md)
gives \(\dim F_5^+\ge5\) in place of four. Subsequent steps preserve
this surplus.

We still need \(\lceil p/2\rceil+1\) dimensions. Use only the original
\(s\) coordinates now. The rows \(\mathbf b^{\mathsf T}\!(I-C)^a\),
\(0\le a\le v\), kill \(F_q^+\); the columns \(C^l\mathbf1\),
\(0\le l\le q\), are killed by \(F_v^-\). Their pairing factors through
\((F_v^-)^\perp/F_q^+\), of dimension
\(s-\dim F_q^+-\dim F_v^-\). Add the following endpoint tests when
available:

* If the first row of \(A\) is zero, add the row \(\mathbf e_1^{\mathsf T}\).
  It reads the forward constant term. Otherwise we are in DIRK and
  \(2A^2\mathbf1-C^2\mathbf1\in F_2^+\) has first entry \(a_{11}^2\ne0\),
  paying one dimension before any counted step.
* Only for odd \(p\), let \(t\) be the last nonzero weight. If
  \(a_{tt}=0,\ c_t=1\), add the column \(\mathbf e_t\). Backward
  vectors vanish after \(t\) and take value \(b_t h(0)\) at \(t\),
  so this column is killed by \(F_v^-\). If the test is unavailable,
  DIRK has \(F_2^-\ne0\): otherwise
  \(A^{\mathsf T}\mathbf b-(I-C)\mathbf b=0\) and
  \(2A^{\mathsf T}\!(I-C)\mathbf b-(I-C)^2\mathbf b=0\) give
  \(a_{tt}=1-c_t\) and \((1-c_t)^2=0\) at \(t\).
  In ERK the first identity alone would give \(c_t=1\), so a missing
  test gives \(F_1^-\ne0\). Either pays one uncounted dimension.

To count ranks when an endpoint test is missing, first consider the
numerical moment matrix with all prescribed borders (only the first for
even \(p\)). It has size \(\lceil p/2\rceil+1\). Its interior is
\(\int_0^1(1-x)^a x^l\,dx\); the first-row test has entries
\(\delta_{l0}\), the terminal column entries \(b_t\delta_{a0}\) (use any nonzero scalar for a missing terminal test),
and their corner is zero. When both tests exist this is the actual
corner, since the first and terminal clocks differ. Expand along the borders. After an invertible triangular
change of polynomial basis the remaining \(q\)-square matrix is
\[
 \left(\int_0^1 x^{1+i+l}(1-x)^{p\bmod 2}\,dx\right)_{0\le i,l<q}.
\]
It is invertible by the [Beta determinant](../lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md#the-two-polynomial-calculations-behind-the-count)
with parameters \(1,p\bmod 2,q\), costing exactly \(p!\).
If a border is missing, the actual pairing is obtained by deleting
that row or column from this numerical matrix, losing at most one
rank per deletion. The unused initial defect ranks pay exactly these
possible losses. This proves the bound.

### Values and leading term

These are the floors from this argument, **not** a table of minima
or the maximum of all known bounds. Below order four use the tall
condition for ERK and quadrature for DIRK.

| Order | DIRK words | ERK words | ERK rooted |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 1 | 2 | 2 |
| 3 | 2 | 3 | 3 |
| 4 | 3 | 4 | 4 |
| 5 | 4 | 6 | 6 |
| 6 | 5 | 7 | 7 |
| 7 | 7 | 9 | 9 |
| 8 | 8 | 10 | 10 |
| 9 | 10 | 12 | 12 |
| 10 | 11 | 13 | 14 |
| 11 | 13 | 15 | 16 |
| 12 | 14 | 17 | 18 |
| 13 | 16 | 20 | 21 |
| 14 | 17 | 22 | 23 |
| 15 | 19 | 25 | 26 |
| 16 | 20 | 27 | 28 |
| 17 | 22 | 30 | 31 |
| 18 | 23 | 32 | 33 |
| 19 | 25 | 35 | 36 |
| 20 | 27 | 37 | 38 |
| 28 | 47 | 57 | 58 |
| 30 | 52 | 62 | 63 |
| 70 | 181 | 214 | 215 |
| 256 | 1312 | 1427 | 1428 |

At \(p=256\), the DIRK layers total 1183 and the ERK layers
total 1298. The central count is 129 in both cases.

### Asymptotic and all-order coefficients

The [sharpened all-order bound](../lean/RKCert/ReviewedNative/Chronological/DIRKWordStageCoefficient.lean)
gives
\[
  s \ge \frac{3646}{498^{3/2}}\,p^{3/2}
     \quad \left(\frac{3646}{498^{3/2}}=0.3280746318\ldots\right)
\]
at every positive order over any nonzero commutative unital ring.
Time-dependent linear word conditions suffice. Lean states the
inequality as \(3646^2 p^3\le498^3 s^2\), so the coefficient
comparison requires no square roots in the coefficient ring.

For \(12\le p<2304\), the two charges for threshold \(d_k\)
sum to \(\max(0,p+1-2d_k)\); the exact count is the sum of
these charges plus \(\lceil p/2\rceil+1\). The finite check
uses this count and the earlier small-order bounds, with equality
only at \(p=498\) and count \(3646\). For \(p\ge2304\),
the earlier inequality \(s>p^{3/2}/3-p/4\) gives
\(s/p^{3/2}>21/64\). The comparison to the new coefficient is
exact: \(21^2 498^3-64^2 3646^2=16{,}720{,}136>0\).
The count itself satisfies the same strict tail inequality:
for \(m=\lfloor\sqrt p/2\rfloor\), the comparison sum \(H\)
below and the improved thresholds give
\(B(p)\ge H-m(m+1)+6m-4>p^{3/2}/3-p/4\) for \(p\ge2304\).
The coefficient is therefore sharp for the counting bound,
not for the actual minimum number of stages. The leading asymptotic
coefficient of the count is still \(1/3\).


The displayed word bounds in both classes have leading coefficient
\(1/3\), but opposite linear corrections:
\[
 L_{\mathrm{DIRK}}(p)=p^{3/2}/3-p/4+O(\sqrt p),\qquad
 L_{\mathrm{ERK}}(p)=p^{3/2}/3+p/4+O(\sqrt p).
\]
The ERK count strictly exceeds \(p^{3/2}/3\) at every positive
order. For DIRK, \(1/3\) is only asymptotic. The sharp shared
coefficient for the earlier count in this section at all positive orders is \(23/18^{3/2}\).

For \(p\ge4\) write \(t=\sqrt p/2=m+\delta\), with
\(m=\lfloor t\rfloor\) and \(0\le\delta<1\). Use the comparison sum
\[
 H=p/2+1+\sum_{i=1}^m(p+1-4i^2)
   =(m+1/2)p+1-4m^3/3-2m^2+m/3.
\]
Then
\[
 H-p^{3/2}/3=1+m/3+4m\delta(1-\delta)
        +\delta^2(2-8\delta/3)\ge (1+m)/3 .
\]
Retaining even a negative last term gives
\[
 L_{\mathrm{DIRK}}(p)\ge H-m(m+1),\qquad
 L_{\mathrm{ERK}}(p)\ge H+m(m-1).
\]
Indeed the DIRK thresholds subtract \(2i\) per layer from the
comparison sum, and ERK adds at least \(2i-2\). These estimates
are exact up to \(O(m)\): only \(O(1)\) layers near \(m\) might
need inserting or removing, each worth \(O(m)\), and the ceiling
and ERK grade-six exception change the sum by at most three.
This proves the expansions and the strict ERK inequality.

For DIRK the same bounds give \(L(p)\ge p^{3/2}/3-p/4-\sqrt p/3\).
For \(p\ge100\) the ratio \(L(p)/p^{3/2}\) is at least
\(1/3-1/40-1/300=61/200>23/18^{3/2}\). Up to 100 the DIRK
count on even orders is affine between successive jumps in the
active layer count. Its endpoint pairs \((p,L(p))\) are
\[
 (4,3),(6,5),(18,23),(20,27),(40,77),(42,83),
 (70,181),(72,189),(100,315).
\]
Each satisfies \(18^3L(p)^2\ge23^2p^3\), with equality at 18.
Convexity of \(p^{3/2}\) covers the intervening even orders.
Each intervening odd count is at least the average of its even neighbors:
the ceiling pays for at most one new layer at the next even
order. Orders one through three follow from the table.
The coefficient is sharp for this calculation, not necessarily
for the actual minimum number of stages.

### Few zero diagonals force quadratic growth

The [complementary kernel bound](DIRK-COMPLEMENTARY-ZERO-COUNT.md)
strengthens the bounds below when physical zero diagonals are limited.
It jointly charges the same sites to forward and backward increments.
For example, at order 256 with at most 78 zero diagonal entries over a
field, it raises the conditional floor from 1,585 to 3,808; the
unrestricted floor remains 1,312. It also shows that stage growth of
order at most \(p^{3/2}\) requires at least \\(2p/3-O(p^{3/4})\\)
zero diagonals. This additional proof is written, not a Lean certificate.

Let \\(z\\) be the number of zero diagonal entries of a DIRK tableau
over a field. Both bounds below use only the time-dependent linear
word conditions. Over a nonzero commutative unital ring they also
hold with \\(z\\) counted in any maximal residue field. In particular,
one may take the number of nonunit diagonal entries as a bound on
\\(z\\); counting only the zero entries in the ring need not suffice.

First use the [zero-diagonal plateau threshold](ANCHORED-CHRONOLOGICAL-RANK.md#vanishing-diagonal-entries-pay-for-the-weak-plateaus)
in the existing two-ended count, replacing \\(d_k\\) by
\\(\\min(2k^2+k,3k+z)\\). The normalized primitive retains its physical
diagonal at each selected row: a selected row cannot be a normalization
pivot because every normalized column vanishes at those pivots. Applying
the triangular primitive to the coordinate vector at a selected row
creates no earlier entries, so subtracting the earlier pivot
contribution does not change its diagonal read there. The weak
compressor then preserves this diagonal, for both \\(A\\) and the
reversed \\(A^\\mathsf T\\). The virtual leading zero is not counted.
For \\(p\\ge4\\) this gives
\\[
 s\\ge \\lceil p/2\\rceil+1+
 \\sum_{k\\ge1}\\bigl(p+1-2\\min(2k^2+k,3k+z)\\bigr)_+ .
\\]

A stronger bound for small \\(z\\) comes from the existing
[nonsingular parity proof](../lean/RKCert/ReviewedNative/NonsingularACWordStageFloor.lean).
Its Volterra operator \\(CA-AC-A^2\\) is lower triangular with
diagonal \\(-a_{ii}^2\\). The principal minor on the nonzero diagonal
positions bounds its kernel dimension by \\(z\\), so the image of
any stage subspace loses at most \\(z\\) dimensions. The separated
clock columns at grade \\(j\\) still contribute
\\(1+\\min(j,p-1-j)\\) dimensions. Thus each two-grade step ending
at \\(j\\) gains at least \\((1+\\min(j,p-1-j)-z)_+\\).

Put \\(M=p-2z\\) and suppose \\(M>0\\). Start the two parity sums
at grades \\(z\\) and \\(z+1\\) (the second is unnecessary when
\\(M=1\\)). Separated clock columns give the full initial rank at
each of those grades without invoking the Volterra operator.
At grade \\(j=z+t\\), the clock contribution is
\\(z+1+\\min(t,M-1-t)\\); after the initial grade the loss of at
most \\(z\\) leaves the usual parity sum at order \\(M\\). Taking
the larger parity gives
\\[
                  s\\ge z+\\left\\lfloor\\frac{(M+1)^2+4}{8}\\right\\rfloor .
\\]
Indeed the full triangular sum on \\(0\\le t<M\\) is
\\(\\lfloor(M+1)^2/4\\rfloor\\), and the two parity sums differ by
at most one. When \\(M\\le0\\), the middle clock columns alone
give \\(s\\ge\\lceil p/2\\rceil\\).

The [bounded-zero parity theorem](../lean/RKCert/ReviewedNative/NonsingularACWordStageFloor.lean)
is Lean-checked on 4.34.1 and 4.36.0. Both the nonsingular case and the
existing masked nullity argument reuse its rank and counting lemmas.
The field theorem charges zero diagonals; over a nonzero commutative
ring it charges the sites whose diagonals are not known to be units,
by passage to a maximal residue field. The
[typed audit](../lean/AuditNonsingularACWordStageFloor.lean) checks
6,344 at order 256 with at most sixteen exceptional sites.
The plateau and position-sensitive refinements below are written deductions.
At \\(p=256,z=16\\) parity gives 6,344 and plateaus give 4,300.
At \\(z=78\\) the plateau count gives 1,585, exceeding the parity
bound of 1,353 and the unconditional 1,312. These results do not
require a common diagonal.

In particular \\(s\\ge (p-2z)_+^2/8\\). An
\\(O(p^{3/2})\\)-stage family therefore needs at least
\\(p/2-O(p^{3/4})\\) zero diagonal entries over a field. This is a
restriction on the diagonal, not an improvement to the unrestricted
DIRK stage floor.

### The transition between the two zero-diagonal bounds

Suppose \\(z=p/2-\\beta p^{3/4}+o(p^{3/4})\\) for a fixed
\\(\\beta\\ge0\\). After division by \\(p^{3/2}\\), the shifted parity
bound tends to \\(\\beta^2/2\\) and the plateau bound tends to
\\((1+\\beta^2)/3\\). In particular the plateau bound is stronger to
leading order when \\(0<\\beta<\\sqrt{2}\\).

To see the second limit, write each plateau summand as the maximum
of \\((p+1-4k^2-2k)_+\\) and \\((p+1-6k-2z)_+\\).
The first sequence is supported on \\(O(\\sqrt p)\\) terms and its
sum is \\((1/3+o(1))p^{3/2}\\), by the Riemann sum for
\\(1-4x^2\\) on \\([0,1/2]\\). The second sequence is an arithmetic
progression cut off at zero. Its sum is
\\((p+1-2z)_+^2/12+O((p+1-2z)_++1)\\).
Replacing the sum of the two sequences by their pointwise maximum
loses only the sum of their pointwise minima. That loss is at most
\\(O(\\sqrt p)(p+1-2z)_+=O(p^{5/4})\\).

Consequently, if \\(s\\le(C+o(1))p^{3/2}\\), then \\(C\\ge1/3\\) and
\\[
 (p/2-z)_+
 \\le \\bigl(\\min\\{\\sqrt{2C},\\sqrt{3C-1}\\}+o(1)\\bigr)p^{3/4}.
\\]
Indeed parity first bounds the normalized left-hand side. Each of
its positive subsequential limits must satisfy both limiting
inequalities. The plateau term improves the parity-only constant
when \\(C<1\\).

### Bounds on a consecutive block of stages

The same rank argument can use zeros on a block rather than across the
whole tableau. The price is the degree of a polynomial that makes the
moment equations ignore the discarded stages. Every mask uses the
original physical abscissae, not row sums recomputed after cropping.

For a leading block \\(I\\), choose a nonzero polynomial \\(P\\) vanishing
at each abscissa \\(c_i\\) with \\(i\\notin I\\) and \\(b_i\\ne0\\). Write
\\(d=\\deg P\\). The row \\(\\mathbf b^{\\mathsf T}\\!P(C)Q(C)\\) is supported
on \\(I\\). Its pairing with a grade-\\(j\\) word column with scalar model
\\(f\\) is \\(\\int_0^1 P Q f\\) provided \\(j+d+\\deg Q\\le p-1\\).
Restriction to \\(I\\) commutes with word evaluation because \\(A\\) is
lower triangular. For a trailing block use the reverse words with
\\(A^{\\mathsf T}\\), reflected abscissae \\(1-c_i\\), and seed \\(\\mathbf b\\).
In this direction \\(P\\) must vanish at **all** omitted reflected
abscissae: the forward test starts from \\(\\mathbf1\\), not \\(\\mathbf b\\).

Over an ordered field, give each distinct omitted abscissa in
\\((0,1)\\) a double root, and use the single factors \\(x-u\\) for
\\(u\\le0\\) or \\(u-x\\) for \\(u\\ge1\\). Then \\(\\int_0^1 P f^2>0\\)
and \\(\\int_0^1 xP f^2>0\\) for every nonzero polynomial \\(f\\).
In fact the exterior factors expand the product into a nonnegative
combination of Beta weights times one square, and each corresponding
rational Gram matrix is positive definite over any ordered field.
Thus a scalar relation of degree \\(q\\) in grade \\(\\max(j,q)\\)
is separated by testing with \\(Q=f\\) if
\\(\\max(j,q)+q\\le\\mu-1\\), where \\(\\mu\\coloneqq p-d\\).
For the anchored relation \\(f=xg\\), test with \\(Q=g\\), saving one degree.
Over a field without an ordering, use the ordinary and shifted Hilbert
tests on \\(Pf\\) and \\(Pg\\) instead, with \\(\\mu\\coloneqq p-2d\\).
The moment budget guarantees that all denominators and the Cauchy
determinant factors are units.

**Rank on one block.** The two-grade parity argument applies at order
\\(\\mu\\), with the number \\(z_I\\) of zero diagonal entries of the
principal block. The local Volterra operator is triangular with
diagonal \\(-a_{ii}^2\\). For the plateau argument, a layer with threshold
\\(N_k\\coloneqq\\min(2k^2+k,3k+z_I)\\) can be counted at every ending
grade \\(\\ell\\in[N_k,\\mu+1-N_k]\\) if \\(2N_k\\le\\mu\\). The anchored test
costs \\(\\max(\\ell-1,N_k)+N_k-1\\) in effective degree, and chronological
compression retains the physical diagonal on each selected row.
All counted steps end by grade \\(\\mu-2\\), where the two clock columns
of degrees zero and one still separate. Hence, for \\(\\mu\\ge3\\),
\\[
 |I|\\ge 2+\\sum_{2N_k\\le\\mu}(\\mu+2-2N_k).
\\]
For disjoint leading and trailing blocks one may add their separately
certified ranks. The argument does not assert that a general
nonconstant density yields the usual two-ended estimate on one block.

Parity also works on an interior block. Multiply forward seeds by a
mask vanishing at all preceding abscissae and test with a mask
vanishing at subsequent abscissae carrying nonzero output weights.
The forward seed and every advance already vanish before the block;
the test vanishes after it. Use the restrictions of these
prefix-zero word spaces, shifted in grade by the degree of the
forward mask. Their pure subspaces are preserved under the paid
two-grade advance. The product of the two masks is the density
in the moment test, so the effective order is reduced by the sum
of their degrees in the ordered case, or by twice that sum in the
Hilbert test. The original masked seed need not be preserved by
integration, so this does not transport the plateau argument to a
general interior block.

**Two-ended bound for an endpoint mask.** Suppose the only omitted
abscissa carrying nonzero output weight after a leading block is \\(1\\).
For \\(P=(1-x)^d\\), \\(d\\ge1\\), put \\(\\mu=p-d\\ge4\\).
The masked output is a genuine reverse seed of grade \\(d\\), supported
in the leading block. After reflection and division of its scalar
model by \\(y^d\\), the numerical reverse advance has scalar model
\\(J_d(y^i)=y^{i+1}/(i+d+1)\\). This follows by integrating
\\(y^d y^i\\) from zero and dividing by \\(y^d\\); the forward primitive
is unchanged. In particular \\([X,J_d]=J_d^2\\) on monomials.

For the reverse plateau argument use shifted divided powers
\\(d!y^i/(d+i)!\\). In the
[local row identities](ANCHORED-CHRONOLOGICAL-RANK.md), this changes
\\((\\lambda X)T=(\\lambda T)X-\\lambda\\) by the extra term
\\(-d(\\lambda\\mathbf h_0)\\mathbf e_0^{\\mathsf T}\\).
Indeed the offset cancels at each basis index except zero. The extra
row belongs to every positive cut, so the plateau inclusions and the
squared-kernel charge are unchanged there. The anchor is still excluded
since its row equation at index zero would force \\(d+1=0\\).
At level zero, projecting the row equation onto its single abscissa
forces the row to vanish, except possibly a multiple of that same
excluded anchor row. Thus both orientations have the original
thresholds \\(N_k\\).

At the midpoint the central Gram pairing uses Beta density
\\(x(1-x)^{d+(\\mu\\bmod2)}\\) and size \\(\\lfloor\\mu/2\\rfloor\\).
Its factorial cutoff is \\(p\\). The forward boundary counts are unchanged;
for the possible extra reverse terminal coordinate the first two
defects cannot both vanish at the last nonzero masked output:
their vanishing gives \\(a_{tt}=y_t/(d+1)\\) and
\\(a_{tt}y_t=y_t^2/(d+2)\\), whereas \\(y_t=1-c_t\\ne0\\).
The two-ended formula therefore holds at \\((\\mu,z_I)\\).

For example, at \\(p=256\\), let a prefix have 76 zero diagonals
and the other 29 stages all have zero diagonals, with \\(1\\) the only
abscissa carrying nonzero output weight there. Taking \\(P=1-x\\)
gives local floors of 1,428 by parity, 1,501 by the one-ended
plateau count, and 1,611 by the two-ended count. The last gives
**1,640 stages** total, versus **1,312** from the unconditional
word bound. These are written, conditional bounds, not a new
unrestricted DIRK floor or a Lean certificate.

## A limitation of reusing the rational clock grid

The [localized upper construction](moenius-localized-upper/README.md)
uses the grid \\(i/p\\) to make site differences units. The same Cauchy
rank mechanism as in the stage bounds explains why this grid does
not permit a Gaussian-sized output rule.

Pool weights at equal rational abscissae and discard zero totals.
Write the \\(r\\) remaining abscissae in lowest terms as \\(n_i/d_i\\)
with \\(d_i>0\\). Exactness through degree \\(p-1\\) gives \\(2r\\ge p\\):
otherwise the squared nodal polynomial vanishes at all abscissae,
despite having a positive integral on \\([0,1]\\).

**Prime-power test.** Suppose \\(r<p\\). For a prime \\(\\ell\\le p\\),
let \\(q\\) be its largest power at most \\(p\\). At least
\\begin{equation}
                 \\max\\{0,p+1-(2\\lfloor r/q\\rfloor+1)q\\}
\\end{equation}
of the reduced denominators are divisible by \\(\\ell\\).

To prove this, set \\(L=p-r\\) and
\\(P(X)=\\prod_{i=1}^r(d_i X-n_i)\\). Its degree after reduction
modulo \\(\\ell\\) is the number \\(d\\) of denominators not divisible
by \\(\\ell\\); each reduced factor is nonzero. Write \\(d=Nq+b\\),
\\(0\\le b<q\\). The integral of \\(X^kP\\) vanishes for \\(0\\le k<L\\).
In each such equation multiply by \\(q\\) and reduce in the local
ring at \\(\\ell\\). The surviving coefficients have index
\\(j\\equiv -1-k\\pmod q\\): all integration denominators are at
most \\(p<\\ell q\\), so precisely those divisible by \\(q\\) survive.

Take the equations \\(k=q-1-b+tq\\). Their
\\(\\lfloor(L+b)/q\\rfloor\\) rows act on the \\(N+1\\) coefficients at
indices \\(b+nq\\), with entries \\(1/(t+n+1)\\).
If there were at least \\(N+1\\) rows, the first \\(N+1\\) would give
a nonsingular Cauchy matrix: its denominators are between 1
and \\(\\lfloor p/q\\rfloor<\\ell\\), and its row and column parameters
are distinct modulo \\(\\ell\\). This would kill the leading
coefficient at index \\(d\\). Therefore
\\[
                 \\lfloor(L+b)/q\\rfloor\\le N,
   \\qquad        d\\le(2N+1)q-L-1.
\\]
Use \\(N\\le\\lfloor r/q\\rfloor\\) to get the stated count.
Here sharpness of the degree test for a linear moment kernel
does not imply that its polynomials split or lift to quadrature rules.

**Finite consequences.** At \\(p=40,r=21\\), the test additionally
forces at least 9 denominators divisible by 2, 14 by 3, 16 by 5,
8 by 11 and 2 by 13. Summing the forced prime contributions
gives \\(\\sum_i\\log d_i\\ge217.31\\), compared with 145.63 using only
primes above \\(r\\). At \\(p=8\\) the grid \\(i/8\\) needs at least
seven live abscissae (take \\(\\ell=7\\)); \\(i=1,\\ldots,7\\) attains
this for quadrature with weights
\\((460,-954,2196,-2459,2196,-954,460)/945\\).

**Asymptotics.** On any grid \\(i/D\\), a prime
\\(p/2<\\ell\\le p\\) not dividing \\(D\\) forces \\(r\\ge\\ell\\).
For \\(D=p\\) the prime number theorem gives \\(r\\ge(1-o(1))p\\).
More generally, if \\(r\\le\\eta p\\) with \\(1/2\\le\\eta<1\\), each
nonempty band \\(\\eta/(j+1)<\\ell/p\\le1/(2j+1)\\), for fixed
\\(j\\ge0\\), forces at least \\(p+1-(2j+1)\\ell\\) denominators
divisible by \\(\\ell\\) for large \\(p\\). The bands are disjoint.
Summing \\(\\log\\ell\\) over primes in the bands gives, for each finite
collection of them, a contribution to \\(\\sum_i\\log d_i\\) of
\\[
 p^2\\sum_j\\frac{(1-(2j+1)\\eta/(j+1))^2}{2(2j+1)}+o(p^2).
\\]
This uses the prime number theorem on each fixed band. The
\\(j=0\\) term alone is \\((1-\\eta)^2/2\\). In the limit
\\(r/p\\to1/2\\), finite collections then give a lower limiting
coefficient at least \\((\\log 2-\\pi^2/24)/2\\), by summing the
positive series after taking the limit.

**Real versus rational quadrature.** At even order \\(p=2r\\ge4\\),
\\(r\\) real abscissae suffice by
[Gauss–Legendre quadrature](https://dlmf.nist.gov/3.5#v), but
\\(r\\) rational abscissae cannot work, even with signed weights.
The primitive integer nodal polynomial would have to equal
the shifted Legendre polynomial up to sign: the degree-\\(r\\)
orthogonal polynomial is unique up to scale, its shifted Legendre
normalization has constant term \\(\\pm1\\), and the product of the
primitive factors is primitive. The leading coefficient
\\(\\binom{2r}{r}\\) has valuation 1 at a Bertrand prime
\\(r<\\ell<2r\\). The test forces at least two factors of \\(\\ell\\)
in the product of the nodal denominators, a contradiction.

These are output moment restrictions, not new stage lower bounds.
The output forcing uses only \\(O(p)\\) stages in the upper construction.
The argument and exact modular checks are not a Lean certificate.

### A sharp bound on a prime-power grid

Let \\(m=\\ell^a\\), where \\(\\ell\\) is prime and \\(a\\ge1\\). On the grid
\\(i/(2m)\\), \\(0\\le i\\le2m\\), exact quadrature through degree
\\(p-1\\) over a characteristic-zero field needs at least \\(p-1\\)
live abscissae. For even \\(2\\le p\\le2m+2\\) this is sharp:
interpolate on \\(p-1\\) symmetric sites. Interpolation pays degree
\\(p-2\\), and symmetry pays the remaining odd degree. At
\\(p=2m\\), the unique rule on the half-open grid \\(0\\le i<2m\\)
therefore has exactly the \\(2m-1\\) interior abscissae.

Set \\(y=2t-1\\). The nodal polynomial for \\(r\\) selected sites
is proportional to \\(G(y)=\\prod_j(my-j)\\), over selected
\\(0<|j|<m\\), times one factor \\(y\\) for the centre if selected
and factors \\(y\\pm1\\) for selected endpoints. If
\\(G=\\sum_k g_k y^k\\), each replacement of \\(-j\\) by \\(my\\)
gains at least one power of \\(\\ell\\), so
\\(v_\\ell(g_k)\\ge v_\\ell(g_0)+k\\).

The uniform average of \\(y^{2u}(1-y^2)^vG\\) on \\([-1,1]\\) is
nonzero for \\(u,v\\in\\{0,1\\}\\). Its \\(g_0\\) term has uniquely
least valuation: even moments have denominator \\(2k+2u+1\\)
for \\(v=0\\), and \\((2k+2u+1)(2k+2u+3)\\) for \\(v=1\\)
with numerator 2. These are odd; for odd \\(\\ell\\) at most one
of the two factors is divisible by \\(\\ell\\), and
\\(2k+5<\\ell^{2k}\\) for \\(k\\ge1\\).
The same test makes the average of \\(y(y\\pm1)G\\) nonzero:
the terms from \\(g_{2k}\\) and \\(\\pm g_{2k+1}\\) have the same
denominator \\(2k+3\\), and \\(g_0/3\\) has uniquely least valuation.

If zero or two endpoints are selected, multiply the nodal polynomial
by \\(y\\) only if it contains the centre. If exactly one endpoint
but no centre is selected, multiply by the missing endpoint factor.
Otherwise use the nodal polynomial itself. In each case one of the
nonzero averages above results, giving a nodal multiple of degree
at most \\(r+1\\). Exactness therefore requires \\(r+1>p-1\\).

For example, at order 16 the half-open grid needs 15 live abscissae,
where the general prime-power test gives only 13. The
characteristic-zero restriction matters: the rational order-six
weights \\((11/20,-7/10,13/10,-7/10,11/20)\\) at
\\(1/6,\\ldots,5/6\\) reduce to four live sites over
\\(\\mathbb F_{13}\\). This concerns output quadrature only.

## Earlier one-sided bound, verified in Lean

The [zero-stage bound](DIRK-ZERO-STAGE-ANCHOR.md) needs only the order
conditions for the bushy, tall, palm, and caterpillar trees. In
particular, a lower triangular Runge–Kutta tableau of order at least
256 on the time-dependent homogeneous linear systems described below
requires at least 874 stages. The same conditions also recover the
exact real minimum of 13 stages at order 11. Neither lower bound
uses a nonlinear order condition.

More generally, let $p\ge28$, and suppose that the tableau satisfies
the denominator-cleared conditions through order $p$ for those four
classes. Over any nonzero commutative unital ring,
$$
 s\ge W_0(p)+14,\qquad
 W_0(p)\coloneqq\sum_{\substack{k\ge1\\8k^2-2\le p}}(p+4-8k^2).
 \tag{1}
$$
The [Lean theorem](../lean/RKCert/ReviewedNative/DIRKAnchoredWindowStageBound.lean)
certifies this inequality under word order alone. The existing
full-order declarations are direct specializations of that theorem.
The [replay](AC-WORD-DIRK-874-REPLAY.json) records the word-only typed
bounds at orders 28, 30, and 256, with the earlier 871 and 874 audits
unchanged on Lean 4.34.1 and 4.36.0.

## Proof

The tall condition makes $p!$ a unit. Reduce modulo a maximal
ideal and work over the resulting field, where every integer from
1 to $p$ is invertible. We count independent columns from the stage
equations and independent rows annihilating those columns.

**Forward count.** Put $C\coloneqq\operatorname{diag}(A\mathbf1)$.
Generate pairs from $(\mathbf1,1)$ by applying either $A$ to
the vector and formal integration $J$ from zero to the polynomial,
or $C$ to the vector and multiplication by $x$ to the polynomial.
The grade of a word is its length. Let $V_j$ be the vector
projection of the span of pairs of grade at most $j$, and $D_j$
the vectors paired with the zero polynomial in that span. The word
conditions say that on every such pair $(\mathbf v,f)$ through
grade $p-1$, $\mathbf b^{\mathsf T}\!\mathbf v=\int_0^1 f(x)\,dx$.

If $A$ has a zero row, the corresponding coordinate of every
vector in a pair is $f(0)$. If a polynomial $f$ of degree at most
$d$ has $f(C)\mathbf1\in D_j$, then $f(0)=0$ and $(\mathbf0,f)$
belongs to the span at grade $max(j,d)$. For $d>0$, write
$f(x)=xg(x)$. Multiplying by $x^i$ for $0\le i<d$ gives a
square shifted Cauchy system for the coefficients of $g$, with
entries $1/(i+\ell+2)$. The conditions $j+d\le p$ and $2d\le p$
pay for those moments and make the system invertible. For $d=0$,
$f(0)=0$ already suffices.

Apply the
[chronological rank argument](moenius-asymptotic-lower-refinement/README.md#proof)
to these word profiles. Its matrix estimate on $d+1$ independent
evaluation columns is
$d+1\le(2g+3)(2g+1)$, where $g\coloneqq\dim D_{j+1}-\dim D_j$.
The multiplication and integration errors lie in the next defect
space, because the paired words extend by one letter; this argument
only needs $d\le j+1$. With $d_k\coloneqq4k^2-1$, we get
$g\ge k$ whenever $d_k-1\le j\le p-d_k$ and $2d_k\le p$.

Stop at grade $H\coloneqq p-14$. As in the
[zero-stage layer count](DIRK-ZERO-STAGE-ANCHOR.md#2-count-the-forward-and-backward-directions),
the first layer loses 12 steps, the higher layers lose none, and
all contributing steps start at $j\ge2$. Thus
$\dim D_H\ge\dim D_2+W_0(p)-12$. Degree-14 polynomials supply
another 15 independent columns modulo $D_H$, within $V_H$.

**Backward count.** For $k\ge0$, use the column vectors
$$
 \mathbf r_k\coloneqq(k+1)A^{\mathsf T}(I-C)^k\mathbf b
                       -(I-C)^{k+1}\mathbf b.
 \tag{2}
$$
A paired word of grade at most $j$ satisfies
$$
 \mathbf r_k^{\mathsf T}\!\mathbf v
 = (k+1)\int_0^1(1-x)^k Jf(x)\,dx
   -\int_0^1(1-x)^{k+1} f(x)\,dx
 =0\qquad (j+k+2\le p).
 \tag{3}
$$
The last equality is formal integration by parts; $Jf(0)=0$
and the factor $(1-x)^{k+1}$ vanishes at 1. Define the increasing
sequence of subspaces by
$$
 \begin{aligned}
 R_0&\coloneqq\operatorname{span}\{\mathbf r_0\},\\
 R_{n+1}&\coloneqq R_n+A^{\mathsf T}R_n+(I-C)R_n
             +\operatorname{span}\{\mathbf r_0,\ldots,\mathbf r_{n+1}\}.
 \end{aligned}
 \tag{4}
$$
Since $A$ and $I-C$ send $V_j$ into $V_{j+1}$, $3$ gives
$R_n\subseteq V_j^\perp$ whenever $j+n+2\le p$.

For $n\ge1$, if $R_n=R_{n+1}$, then $R_n$ is invariant under
both operations in $4$ and contains $\mathbf r_1,\mathbf r_2$.
The [two-seed matrix lemma](../lean/RKCert/ReviewedNative/DIRKSeedReduction.lean)
uses only lower triangularity and this invariance to put
$(I-C)\mathbf b$ in $R_n$. But the first two bush conditions
give $\mathbf b^{\mathsf T}\!(I-C)\mathbf1=1/2$, so this is impossible
whenever $n+2\le p$. Hence $R_{12}$ has dimension at least
$11+\dim R_1$ and annihilates $V_H$. Adding the two counts gives
$$
 s\ge W_0(p)+14+\dim D_2+\dim R_1
 \tag{5}
$$
for a tableau with a zero row.

**Remove the zero-row assumption.** The vector
$2A^2\mathbf1-C^2\mathbf1$ is in $D_2$, since its paired
polynomial is zero. If it vanishes, its first component
$a_{11}^2$ vanishes, so the first row is zero. Otherwise append
an isolated zero stage with zero weight. The word conditions
are unchanged, and the existing nonzero defect direction pays
for the added stage in $5$. Each $\mathbf r_k$ is extended by
zero and its generated space keeps the same dimension. This
proves $1$, including $p=28$, for which the three counts are
$12+15+11=38$.

In either case, equality in $1$ over a field forces $R_1=0$.
Let $t$ be the last index with $b_t\ne0$, and write $c_t$
for the corresponding diagonal entry of $C$. The $t$-th
entries of $\mathbf r_0=\mathbf r_1=0$ give
$a_{tt}=1-c_t$ and $(1-c_t)^2=0$, hence $c_t=1$ and
$a_{tt}=0$. Over rings this terminal conclusion applies to
each residue-field image, with its own last nonzero weight.

## Fewer conditions at the top order

The same stage inequality (1) holds if all conditions through order
$p-1$ hold and only the order-$p$ words starting with two clock
letters are checked. This keeps five eighths of the conditions.
The argument below proves a smaller sufficient family by combining
pairs of equations instead of checking them separately.

For the reverse count, replace $R_n$ by the sequence
$$
 S_0\coloneqq\{0\},\qquad
 S_{n+1}\coloneqq S_n+A^{\mathsf T}S_n+(I-C)S_n
                        +\operatorname{span}\{\mathbf r_1,\mathbf r_2\}.
 \tag{5a}
$$

**Product-rule lemma.** Suppose $p!$ is invertible and $(\mathbf v,f)$ is
the stage vector and polynomial for a word of grade $j$, with
$j+k+2\le p$. If the word conditions through order $j+k+1$ hold, then
$$
 \mathbf r_k^{\mathsf T}\!\mathbf v
 =(-1)^k\mathbf b^{\mathsf T}\!
       \bigl((k+1)C^kA+C^{k+1}-I\bigr)\mathbf v.
 \tag{5b}
$$
Indeed, the highest-degree terms on the two sides agree by expanding
$(I-C)^k$ and $(I-C)^{k+1}$ in (2). Every term of their difference
therefore has order at most $j+k+1$ and can be replaced by its exact
integral. The exact left side vanishes by (3). The exact right side
vanishes because $(k+1)x^kJf+x^{k+1}f=(x^{k+1}Jf)'$ and the integral
of this derivative is $Jf(1)=\int_0^1 f$. This argument uses only
formal polynomial integration.

Choose a cutoff
$$
 H\coloneqq p-q,\qquad 14\le q\le\min\bigl(34,\lfloor p/2\rfloor\bigr).
 \tag{5c}
$$
It suffices to assume all word conditions through order $p-1$, the
individual order-$p$ conditions starting with $C^{q-1}$, and, for each
canonical word $u$ of length $p-4$, the single relation
$$
 \mathbf b^{\mathsf T}\!(3C^2A+C^3-I)u(A,C)\mathbf1=0.
 \tag{5d}
$$
These are conditions over any nonzero commutative unital ring. The
order-$(p-1)$ tall condition makes $(p-1)!$ a unit, and the retained
order-$p$ bushy condition makes $p$ a unit. Both the cleared equations
and (5d) survive a maximal residue-field map, so the dimension count
can take place over that field.

**Forward count.** At a window $j<H$, a defect probe reaching order
$p$ must attach at least $p-1-j\ge q$ leading clock factors. At
$H$, the degree-$q$ separation uses at most $q-1$ clock factors and
can reach order $p$ only with $q-1$ of them. The pure clock moments
are all retained. Thus the [weak window bound](../lean/RKCert/ReviewedNative/Chronological/DIRKWindowStep.lean)
and the $q+1$ midpoint columns need no other top-order equations.

A layer with degree $d_k$ counts steps $d_k-1\le j\le p-d_k$
when $2d_k\le p$. At the new cutoff, layer one ($d_1=3$) loses
$q-2$ steps. Layer two ($d_2=15$) loses $q-14$ steps: this is zero
at $q=14$, even if the layer is inactive, and $q>14$ implies
$p\ge30$, so the layer is active. Every higher layer ends by
$j=p-35\le H-1$. At any $j$ the active layers form an initial
segment, so their number is a lower bound for the defect increment.
The forward loss is therefore $2q-16$.

**Reverse count.** Use $S_{q-3}$ from (5a). A generating row acts
on a word column in $V_H$ by first applying at most $q-4$
operators $A$ or $I-C$ to the column, then pairing with
$\mathbf r_1$ or $\mathbf r_2$. After expanding $I-C$, the resulting
words have grade at most $H+q-4=p-4$. The $\mathbf r_1$ pairing
is paid below order $p$. For $\mathbf r_2$, only grade $p-4$
needs anything further, and (5b) turns that pairing into (5d).
Hence $S_{q-3}\subseteq V_H^\perp$. The same
[two-seed argument](../lean/RKCert/ReviewedNative/DIRKSeedReduction.lean)
excludes each plateau and gives $\dim S_{q-3}\ge q-3$.

The clock and reverse dimensions replace the lost forward steps
with a net gain of $(q+1)+(q-3)-(2q-16)=14$. A tableau with a zero
row therefore has $s\ge W_0(p)+14+\dim D_2$. The
[isolated-stage padding](../lean/RKCert/ReviewedNative/StagePadding.lean)
preserves (5d) as well as every word condition: the old rows are
unchanged and the new output weight is zero. Thus the quadratic-defect
refund gives (1) also when the original tableau has no zero row.
At $p=28$, $q=14$ gives the direct count $12+15+11=38$.

There are $2^{p-5}$ relations (5d) and $2^{p-q-1}$ individual top
conditions. Each relation has its own unit coefficient $3$ at the word
$C^2Au$, which is never an individual top condition. Exactly
$2^{p-q-1}$ of the other words $C^3u$ also occur as individual
conditions. This overlap does not reduce the rank of the constraints
on formal elementary-weight coordinates. Including the lower orders,
the retained fraction is $9/16+2^{-q}$. At $p=256$, choosing $q=34$
gives $2^{254}+2^{251}+2^{221}$ equations and still forces 874 stages.
This is a sufficient family, not a minimality claim. In particular,
the argument does not assert the terminal-stage conclusion from
equality in the complete-word bound. The Lean certificate still
assumes all word conditions through order $p$.

## The same word conditions suffice at order 11

The [Lean theorem for word order](../lean/RKCert/ReviewedNative/ACWordDIRKUniform.lean)
proves $s\ge p+\lfloor(p-1)/2\rfloor-3$ for every $p\ge5$ over
any nonzero commutative unital ring. At order 11 this is 13 stages,
and the [full-order 13-stage real construction](../lean/RKCert/ReviewedNative/DIRK11RealMinimum.lean)
also attains the minimum on the linear tests. The new theorem shares
the moment-separation and rank arguments with the
[full-order version](../lean/RKCert/ReviewedNative/DIRKUniform.lean).
See the [replay receipt](AC-WORD-DIRK-UNIFORM-REPLAY.json) for the
exact source and Lean versions checked.

For this proof, work over the same residue field and take
$$
 q\coloneqq\left\lfloor\frac{p-1}{2}\right\rfloor,\qquad
 n\coloneqq p-q-2,\qquad
 \mathbf c\coloneqq A\mathbf1 .
 \tag{6}
$$
The same moment separation, now with the ordinary Hilbert matrix
and no zero row assumption, splits $V_q$ into $D_q$ and the
$q+1$ clock polynomial directions. The moments are paid by
$2q+1\le p$.

The forward defect dimension grows by at least one at every
step $2\le j<q$. Indeed a plateau would make $D_j$ invariant
under both $A$ and $C$ and put both $2A\mathbf c-C\mathbf c$
and $3AC\mathbf c-C^2\mathbf c$ in $D_j$: the first belongs to
$D_2$, the second to $D_3\subseteq D_{j+1}$. The forward
[two-seed lemma](../lean/RKCert/ReviewedNative/DIRKSeedReduction.lean)
would then put $\mathbf c$ in $D_j$, contradicting
$\mathbf b^{\mathsf T}\!\mathbf c=1/2$. This supplies
$\dim D_q\ge q-2+\dim D_2$. The reverse argument above gives
$\dim R_n\ge n-1+\dim R_1$, and $R_n$ annihilates $V_q$.
We need one more dimension than the resulting $2q+n-2$;
either of the initial defect spaces supplies it if nonzero.

If both are zero, the first row is zero, and at the last index
$t$ with $b_t\ne0$ we have $c_t=1$, $a_{tt}=0$ by the
same two terminal equations as above. Every seed in (2) vanishes
at and after $t$; both reverse operations preserve this
support restriction. Thus $R_n$ also annihilates $\mathbf e_t$.
It remains to show that $\mathbf e_t\notin V_q$.

Otherwise choose a paired profile $(\mathbf e_t,f)$ of grade
at most $q$. The first coordinate gives $f(0)=0$, since $c_1=0$
and $t\ne1$. Write $f(x)=xg(x)$. Applying $C^i$ to the vector
and multiplying the polynomial by $x^i$ gives
$\int_0^1x^{i+1}g(x)\,dx=b_t$ for $0\le i\le q$, by
$c_t=1$ and $2q+1\le p$. Subtract the moment at $i+1$ from
the moment at zero, and divide by $i+1$. For $0\le i<q$
this gives
$$
 \sum_{\ell=0}^{q-1}\frac{g_\ell/(\ell+2)}{i+\ell+3}=0,
 \tag{7}
$$
where $g_\ell$ are the coefficients of $g$.
This is the [shifted constant-moment argument](../lean/RKCert/ReviewedNative/EndpointCauchy.lean)
used in the full-order proof. The matrix is invertible with the
same moment budget, so $g=0$, contradicting the nonzero $b_t$.
Adding $\mathbf e_t$ supplies the missing direction and
gives $s\ge2q+n-1=p+q-3$.

## Strict triangularity gives the ERK bound

The same word conditions imply $s\ge\lceil3p/2\rceil-2$ for
an explicit tableau when $p\ge5$, over any nonzero commutative
unital ring. The [five-stage argument](../lower-bounds/erk-weighted-five-stage-barrier.md#linear-test-problems-suffice)
is a more elementary way to get $p+1$ under the same assumptions.

As above, work over a residue field. Strict triangularity gives
a zero first row, so for $q\coloneqq\lfloor p/2\rfloor$, the
anchored separation gives $q+1$ clock directions in $V_q$
modulo $D_q$. Unlike the DIRK proof, a forward plateau
$D_j=D_{j+1}$ at $1\le j<q$ needs only the quadratic
defect in $D_{j+1}$ to force $\mathbf c\in D_j$:
the [one-seed matrix lemma](../lean/RKCert/ReviewedNative/CausalStage.lean)
uses strict triangularity. Thus $\dim D_q\ge q-1$.

For the reverse count, let $S_0\coloneqq\operatorname{span}\{\mathbf r_0\}$
and set
$$
 S_{n+1}\coloneqq S_n+A^{\mathsf T}S_n+(I-C)S_n
                   +\operatorname{span}\{\mathbf r_1\}.
 \tag{8}
$$
The integration-by-parts budget in (3) shows that $S_n$
annihilates $V_j$ when $j+n+2\le p$. A plateau now traps
$\mathbf r_1$ even from level zero. Applying the same one-seed
lemma in reverse stage order forces $(I-C)\mathbf b$ into
$S_n$, impossible on $\mathbf1$. Consequently
$\dim S_n\ge n+\dim S_0$ for $n\le p-2$.

Take $n\coloneqq p-q-2$, so the forward and reverse counts add:
$s\ge2q+n+\dim S_0$. At even order this is $3q-2$, plus
any initial reverse rank. At odd order we need $3q$, so if
$S_0=0$ we need one more direction. The last nonzero weight
again has $c_t=1$, this time immediately from
$\mathbf r_0=0$ and strict triangularity. The reverse
subspace vanishes at and after $t$; the same shifted
constant-moment calculation (7) shows that
$\mathbf e_t\notin V_q$, paying for the final direction.

This uses the same rank argument as the
[full-order Lean theorem](../lean/RKCert/ReviewedNative/ERKUniform.lean),
without assuming the nonlinear order conditions.

## Invertible diagonals give the sharp order-nine SDIRK bound

A lower triangular tableau with every diagonal entry nonzero
over a field needs at least 13 stages from the order-nine word
conditions alone. In particular, the
[existing real 13-stage strict SDIRK tableau](../lean/RKCert/ReviewedNative/SDIRKNineSharp.lean)
attains the minimum even when only these linear tests are imposed.

The lower bound uses the same pairing, but now a single
matrix supplies the independent directions. Set
$$
 K\coloneqq CA-AC-A^2 .
 \tag{9}
$$
It is lower triangular with diagonal entries $-a_{ii}^2$, so
it is invertible. In the scalar model, $xJf-J(xf)-J^2f=0$
by formal integration by parts. Thus $KV_j$ consists of
defects in $D_{j+2}$ and is annihilated by
$\mathbf b^{\mathsf T}\!C^i$ when $i+j+3\le9$.

For $d\le j+2$ and $d+j+3\le9$, the same $d+1$ probes
for $0\le i\le d$ separate the clock columns
$\mathbf1,C\mathbf1,\ldots,C^d\mathbf1$ from $KV_j$:
the matrix is the invertible Hilbert matrix with entries
$1/(i+\ell+1)$. Thus $\dim V_{j+2}\ge\dim V_j+d+1$.
Starting with $\dim V_0=1$, use $d=2,4,2,0$ at
$j=0,2,4,6$, respectively. The total is $1+3+5+3+1=13$.
Over a nonzero commutative unital ring this argument requires
a unit in each diagonal position, so nonzero diagonals survive
the passage to a residue field. The
[Lean word-only lower-bound theorem](../lean/RKCert/ReviewedNative/NonsingularACWordStageFloor.lean)
shares the commutator identity with the full-order proof. It also
gives ten stages at word order eight. The [typed replay](NONSINGULAR-AC-WORD-STAGE-FLOOR-REPLAY.json)
checks these two bounds under unit diagonal entries over nonzero
commutative unital rings; no real upper construction is needed for
the lower-bound theorem.

Linear tests do not always recover the full-order minimum. At
order six, an [exact strict SDIRK tableau](sdirk6-linear-order-witness/README.md)
achieves linear order six in six stages but fails the nonlinear
order-five condition. The linear-test minimum is six; the full
rooted-order minimum is seven.

Adding one degree of nonlinearity gives a different simplification:
[quadratic tests already force eleven ERK stages at order eight](ERK8-QUADRATIC-TEST-BOUND.md).
At ten stages, the shared moment ranks leave no room for quadratic
defects outside the word span, which makes the cubic tests redundant.

## Weighted word conditions and the last contributing stage

The same stage count applies when the output weights are chosen
to reproduce a reflected weighted integral. Fix \(m\ge0\) and
\(r\ge28\). For a word \(W\) of length \(j\), let \(d_W\) be the
product of the positions of its \(A\)'s counted from right to left.
The polynomial model is \(x^j/d_W\). Let
\[
 \ell_m(f)\coloneqq\frac1{m!}\int_0^1(1-x)^m f(x)\,dx .
 \tag{10}
\]
Over a nonzero commutative unital ring, impose the cleared conditions
\[
 (m+j+1)!\,\mathbf w^{\mathsf T}\!W(A,C)\mathbf1=j!/d_W
 \qquad(0\le j<r).
 \tag{11}
\]
The right side is an integer, not division in the ring. The tall
word at \(j=r-1\) makes \((m+r)!\) a unit. In any residue field (11)
therefore gives exactly the moments for \(\ell_m\), since
\(\ell_m(x^j)=j!/(m+j+1)!\).

**Forward count.** The stage-vector spaces and their polynomial
models are unchanged. With a zero row, separation of degree-\(d\)
clock columns at defect grade \(j\) uses the same budget,
\(j+d\le r\) and \(2d\le r\). After the zero row detects the
constant coefficient, the remaining moment matrix has entries
\((i+a+1)!/(m+i+a+2)!\) for \(0\le i,a<d\). Its determinant is
\[
 \prod_{a=0}^{d-1}\frac{a!(a+1)!(m+a)!}{m!\,(m+d+a+1)!}.
 \tag{12}
\]
Indeed, multiplying row \(i\) by \((m+i+d+1)!/(i+1)!\)
gives evaluations at \(x=i+2\) of the polynomials
\(\prod_{t=0}^{a-1}(x+t)\prod_{t=a}^{d-2}(x+m+1+t)\).
Evaluating instead at \(x=-i\) gives a triangular matrix with diagonal
\((-1)^i i!(m+d-1-i)!/m!\). The two Vandermonde determinants differ
only by sign. Undoing the row scales gives (12). All its factorials
are paid by \(m+2d\le m+r\). Thus the same weak windows apply.

**Reverse count.** Put
\[
 \begin{aligned}
 Y&\coloneqq I-C,\qquad N\coloneqq A^{\mathsf T},\\
 \mathbf h_k&\coloneqq (m+k+1)NY^k\mathbf w-Y^{k+1}\mathbf w,
 \qquad k=1,2.
 \end{aligned}
 \tag{13}
\]
Integration by parts shows these rows annihilate \(V_j\) when
\(j+k+2\le r\). Use them in place of the seeds in (5a).
At the cutoff \(r-14\) the eleventh reverse space annihilates
the forward columns. If two consecutive reverse spaces coincide,
the common space is invariant under \(N,Y\) and contains
\[
 (m+3)Y\mathbf h_1-(m+2)\mathbf h_2
  =(m+2)(m+3)(YN-NY)Y\mathbf w-Y^3\mathbf w .
 \tag{14}
\]
The commutator is strictly causal in reverse stage order.
Use the [one-seed lemma](../lean/RKCert/ReviewedNative/CausalStage.lean)
with this commutator scaled by \((m+2)(m+3)/2\), with diagonal
\(Y^2\), and with input obtained by dividing \(\mathbf w\) by the
nonzero entries of \(Y\) and using zero elsewhere. The lemma puts
\(Y\mathbf w\) in the common space. Its pairing with \(\mathbf1\)
is \(\ell_m(1-x)=1/(m!(m+2))\ne0\), a contradiction. The
reverse count is therefore at least eleven.

As before, the cutoff loses twelve forward steps and adds fifteen
clock columns. The isolated zero-stage argument preserves (11)
and pays for the added stage with the quadratic defect. This gives
\(s\ge W_0(r)+14\), including \(12+15+11=38\) at \(r=28\).

**Ordinary tableaux.** Ordinary word order \(p=m+r\) supplies (11)
with either \(\mathbf w^{\mathsf T}=\mathbf b^{\mathsf T}\!A^m\)
or \(\mathbf w^{\mathsf T}=\mathbf b^{\mathsf T}\!Y^m/m!\).
The first uses \(\int_0^1 J^m f=\ell_m(f)\); the second uses the
binomial expansion of the reflected clock powers. If \(t\) is the
last nonzero position of either row, its first \(t\) stages already
satisfy (11) by lower triangularity. Thus \(t\ge W_0(p-m)+14\).
This constrains where the weighted output can end, not the
unrestricted stage floor, and is a written transfer rather than
an additional Lean certificate.

### Order 14: count the actual kernel before the last weighted stage

Take a real lower triangular tableau satisfying the word conditions through
order 14. Let \(\mathbf w\coloneqq(I-C)\mathbf b\), and let \(u,t\) be the last
nonzero positions of \(\mathbf b,\mathbf w\), respectively. The quadrature
conditions give \(\mathbf w^{\mathsf T}\!\mathbf1=1/2\), so \(t\) exists.
If \(t<u\), the following constraint holds for the **original** tableau:
\begin{equation}
 K\coloneqq CA-AC-A^2,\qquad
 \kappa\coloneqq\dim\ker K_{<t},\qquad
 t+3\kappa\ge24 ,
\end{equation}
where \(K_{<t}\) is the leading \(t-1\) block. In particular, if \(t\le19\),
there must be two independent kernel directions before \(t\), not just
two zero diagonal slots.

First [normalize the two adjoint rows](dirk14-width-twenty-terminal-one-cubic-normalization/README.md)
without changing any clocks or row before \(t\). In the notation of (2), use
\begin{equation}
 \begin{aligned}
 A'&\coloneqq A-\mathbf e_u\mathbf r_0(A)^{\mathsf T}/b_u,\\
 \mathbf v&\coloneqq-\mathbf e_t/w_t+\mathbf e_u/[b_u(1-c_t)],\\
 \widehat A&\coloneqq A'+\tfrac12\mathbf v\mathbf r_1(A')^{\mathsf T}.
 \end{aligned}
\end{equation}
The first correction preserves word columns through grade 13 by (3).
For the second, \(\mathbf r_1(A')\) is supported through \(t\);
(3) preserves columns through grade 12, and any change to a grade-13
column is a multiple of \(\mathbf v\), which the ordinary output kills.
Thus word order 14 survives both corrections. Since
\(\mathbf b^{\mathsf T}\!\mathbf v=0\) and
\(\mathbf w^{\mathsf T}\!\mathbf v=-1\), the normalized rows
\(\mathbf r_0,\mathbf r_1\) vanish. The last weighted stage now has
\(\widehat a_{tt}=(1-c_t)/2\ne0\), by the \(t\)-th entry of
\(2\widehat A^{\mathsf T}\mathbf w=(I-C)\mathbf w\).
For the prefix of \(\widehat A\) through \(t\), write \(L\) for its
commutator defect. The last diagonal of \(L\) is nonzero; solving the last
equation in \(L\mathbf x=0\) identifies \(\ker L\) with \(\ker K_{<t}\).

On that prefix, \(\mathbf w\) supplies the moments against \(1-x\)
through word grade 12. Write \(\nu_j\coloneqq\dim(\ker L\cap V_j)\)
using prefix column spaces. The commutator sends \(V_j\) into \(D_{j+2}\).
Separate the degree-\(d\) clock columns modulo \(D_{j+2}\) using the
weighted moments through degree \(d\): if the evaluation of \(f\) is
a defect, they give \(\int_0^1(1-x)f(x)^2\,dx=0\).
The two order budgets are \(j+d+3\le13\) and \(2d+1\le13\).
It follows that \(\dim V_{j+2}\ge d+1+\dim V_j-\nu_j\).
Use \((j,d)=(0,2),(2,4),(4,6),(6,4)\).
If \(L\mathbf1\ne0\), there is no loss at \(j=0\).
Otherwise its first entry forces the first row to vanish. This gives
\(f(0)=0\) in the separation argument, so for \(f=xg\) the weighted
tests on \(g\) need just degrees through \(d-1\).
The budgets become \(j+d+2\le13,\ 2d\le13\), allowing \(d=5\) at \(j=6\)
and restoring the one lost direction. Either way
\(\dim V_8\ge21-\nu_2-\nu_4-\nu_6\).

Finally use the ordinary output of the full normalized tableau to form
\(R_4\) in (4). Its seed \(\mathbf r_0\) vanishes and the higher seeds
are supported through \(t\), as are their reverse iterates. The same
two-seed argument gives \(\dim R_4\ge3\). The exact budget \(8+4+2=14\)
makes \(R_4\) annihilate the grade-eight columns. Lower triangularity
identifies their restrictions with the prefix columns, giving
\(\dim V_8+3\le t\). Combining the counts proves the stronger inequality
\(t+\nu_2+\nu_4+\nu_6\ge24\); each \(\nu_j\le\kappa\).

This is a written prefix restriction, not an exclusion of all real
twenty-stage DIRK tableaux. For instance, if \(t\le19\) and there are
exactly two zero diagonals before \(t\), eliminating the other rows
must leave zero coupling between those two sites in \(K_{<t}\).
That elimination preserves strict lower triangularity on the two
sites: a correction from the earlier site to the later one must pass
through an intermediate row. Thus for consecutive sites \(i,i+1\),
the single coupling is \((c_{i+1}-c_i)a_{i+1,i}\), which must vanish.

### Full rooted order: the saturated two-dimensional kernel

Now assume an actual 20-stage tableau of full rooted order 14, with
\(t<u=20\) and \(\kappa=2\). The conclusion is sharper:
\[
 t=19,\qquad (e_7,e_8,e_9,e_{10},e_{11})=(15,17,18,19,20).
\]
Here \(E_j\) is the span of rooted stage profiles through grade \(j\),
\(F_j\) is its pure defect space, and \(e_j,f_j\) are their dimensions.
A superscript \(P\) means restriction to the first \(t\) stages.
We use the [terminal normalization and terminal coordinate mark](dirk14-width-twenty-terminal-one-cubic-normalization/README.md)
and the [ordinary rank bounds](dirk14-width-twenty-original-terminal-rank-ingress/README.md).
The prefix count just proved applies to rooted profiles: \(LE_j^P\)
lies in \(F_{j+2}^P\), and the reverse \(R_4\) kills \(E_8^P\) at
\(8+4+2=14\). In particular \(\dim E_8^P\le t-3\).
Any \(E_6\) vector supported after \(t\) is pure: test its degree-six
scalar profile against \((1-x)\mathcal P_6\) at \(6+6+1+1=14\).
So \(\mathbf e_{20}\notin E_6\), because \(b_{20}\ne0\).

If \(t=18\), all three kernel losses in the even count equal two.
Equality in each step gives \(\dim E_6^P=11\) with a zero prefix
quadratic defect, or 12 otherwise. The respective full ranks
\(e_6\ge12\) and \(e_6\ge13\) require a nonzero suffix vector in \(E_6\).
When \(e_7=15\), the terminal mark \(\mathbf e_{20}\in E_7\) then gives
\(\mathbf e_{19}\in E_7\) as well. Both weights are nonzero: if \(b_{19}=0\),
the normalized first adjoint condition gives \(a_{20,19}=0\) and row
19 can be deleted, contrary to the width-19 lower bound. Thus the
order-\(14\) pairing at grades \(6+7\) kills both suffix coordinates
of a pure grade-six vector, a contradiction. When \(e_7=14\) and the
prefix quadratic defect is nonzero, \(e_6=13\) is the
[already excluded rank pair](dirk14-width-twenty-original-ranks-thirteen-fifteen-nineteen-exclusion/README.md#3-what-remains-of-the-width-twenty-rank-problem).
If that defect vanishes, use the anchored odd steps
\((j,d)=(1,3),(3,5),(5,6)\). They give
\(\dim E_7^P\ge19-1-2-2=14\), also impossible with the suffix vector.
Here the initial kernel loss is one: \(L\mathbf1=0\), and at the
first nonzero clock \(c_i\), the row-sum and quadratic conditions
give \((L\mathbf c)_i=-c_i^3/4\).
Smaller \(t\) already fails \(t+3\kappa\ge24\).

For \(t=19\), projection is injective on \(E_6\), so the prefix and
full quadratic defects vanish together. The last even step and
\(\dim E_8^P\le16\) force equality: \(e_6=12\) when the quadratic
defect vanishes, and \(e_6=13\) otherwise. In the former case the odd
steps give \(\dim E_5^P\ge9\), so \(\dim F_7^P\ge\dim LE_5^P\ge7\),
incompatible with \(e_7=14\). The latter case again uses the excluded
rank pair. Hence \(e_7=15\). The terminal mark yields \(e_8=17\), and
three strict later gains give the displayed ranks.

The saturation also determines an actual scalar profile. If the
quadratic defect is nonzero, ordinary clock separation gives
\(f_8\le17-6=11\), while \(LE_6^P\) has dimension 11. The six
degree-five clock directions in \(E_8^P\) therefore meet \(F_8^P\).
That intersection is exactly one-dimensional: the weighted tests
through degree four put its profile in the unique line of polynomials
orthogonal to \(\mathcal P_4\) for \((1-x)\,dx\).
Write \(L_j\) for the shifted Legendre polynomial normalized at 1.
The profile on that line with value 1 at the terminal clock is
\[
 Q_5(x)=\frac1{36}\sum_{j=0}^5(2j+1)L_j(x).
\]
The numerator reproduces evaluation at 1 on degree-five polynomials;
applying it to \((1-x)q(x)\), \(\deg q\le4\), proves the stated
orthogonality. Its ordinary integral is \(1/36\).
If the quadratic defect vanishes, the anchored dimension bound is
\(f_8\le17-7=10\), exactly the rank of \(LE_6^P\). The seven clock
directions instead give one profile of degree at most six, vanishing
at 0 and orthogonal to \(\mathcal P_4\) for the same weight. It is
\(xL_6'(x)/42\): integrate by parts against \(x(1-x)q(x)\).
Its ordinary integral is \(1/42\).

In either case the lifted pure defect differs from the full clock
evaluation only at stage 20. It is obtained by subtracting
\(\mathbf e_{20}/(36b_{20})\), respectively
\(\mathbf e_{20}/(42b_{20})\), because the ordinary output kills pure
defects and integrates the corresponding polynomial exactly.
Thus, for example, a clean grade-eight prefix row in the nonzero
quadratic-defect case must lie at a root of \(Q_5\), not at clock zero.
These restrictions do not settle the width-20 problem.

### Where the first zero diagonal can occur

Keep the saturated full-order hypotheses, including \(t=19\),
\(\kappa=2\), and a **nonzero** quadratic defect. If \(i\) is the first
zero diagonal, then \(i\ge6\). If its prefix has distinct clocks, then
\(i\ge9\). Through row seven the argument uses the first kernel
vector and the scalar profile \(Q_5\); row eight uses the full weighted
pairing.

First, a chronological observation: if the first \(k\) clocks are
distinct and all prior diagonals are nonzero, a row \(k\) on which
\(F_{k+1}\) vanishes must be a zero row. Induction gives, for each
\(j<k\), a defect \(\mathbf f\in F_{j+1}\) with \(f_j\ne0\), since row
\(j\) has a nonzero diagonal. After clearing the taps before \(j\),
evaluate \(AC^r\mathbf f\) at row \(k\) for \(0\le r\le k-1-j\).
These are all grade at most \(k+1\); their own-stage term vanishes
since \(f_k=0\). Vandermonde on the remaining earlier clocks gives
\(a_{kj}f_j=0\). All earlier taps then vanish. The quadratic defect
reduces to \(a_{kk}^2/2\), which forces the diagonal to vanish too.

Because \(i\) is the first zero diagonal, the prefix commutator \(L\)
has a left-kernel vector \(\boldsymbol\ell\) supported through \(i\)
with \(\ell_i=1\). It kills \(F_8^P=LE_6^P\).
For distinct clocks and \(i\le7\), suppose the first \(j-1\)
entries of \(\boldsymbol\ell\) are zero. The tests \(C^r\mathbf f\)
for \(\mathbf f\in F_{j+1}^P\) and \(0\le r\le i-j\) are paid through
grade \(i+1\le8\). They give \(\ell_j f_j=0\) by Vandermonde.
If \(j<i\) and \(\ell_j\ne0\), the observation would make row \(j\)
zero, contradicting its nonzero diagonal. At the end
\(\boldsymbol\ell=\mathbf e_i\), making row \(i\) a zero row as well.
That contradicts \(Q_5(0)=-1/6\), since the corresponding pure
profile \(Q_5(C)\mathbf1\) on the prefix must vanish there.

If \(i\le5\) and clocks repeat, there are at most four distinct
clocks through \(i\). With \(\boldsymbol\mu\coloneqq B^{\mathsf T}\boldsymbol\ell\)
for the normalized prefix matrix \(B\), the primitive defects give
\[
 \sum_{j\le i}\mu_j g'(c_j)=\sum_{j\le i}\ell_jg(c_j)
 \qquad(\deg g\le8,\ g(0)=0).
\]
Hermite interpolation makes every \(\mu\)-pool and every nonzero-clock
\(\ell\)-pool vanish: prescribe one derivative and one value at each
clock, plus the value at zero if needed. The \(Q_5\) read removes any
remaining clock-zero pool. Thus \(\boldsymbol\ell\) also kills the
scalar clock columns, hence all rooted profiles through grade eight
on the leading \(i\) rows.
The [rooted detection horizon](canonical-rk-realization/SHARP-EQUIVALENCE-HORIZON.md#upper-bound-refine-the-partition-of-stages)
gives \(G_{i-1}\le6\). Consequently \(\boldsymbol\ell\) kills every
indicator of a class of identical full rooted profiles on those rows.
Since \(\ell_i=1\), row \(i\) has the same profiles as an earlier row.
Redirecting later taps and adding its weight to that earlier row
preserves rooted order and contradicts the
[width-19 exclusion](dirk14-width-nineteen-original-complete-audit/README.md).

The repeated-clock argument really can stop at six rows. Take the
first two rows diagonal with entries 1 and 2 and the next four rows
\[
 (2,0,1,0,0,0),\quad (3,-2,1,1,0,0),\quad
 (4,-4,2,0,1,0),\quad (5,-6,4,-3,3,0).
\]
The clocks on the last four rows all equal 3.
The row functional \((0,0,-1,3,-3,1)\) kills \(A\) and the commutator
on the left. Exact rooted evaluation shows it kills every grade-eight
profile, but its read of \((AC^2\mathbf1)^{\odot3}\) in grade nine is 48.
In particular the last row need not duplicate an earlier profile.
This is a local counterexample to the profile-merging inference,
not an order-14 tableau.

### The eighth distinct clock

The key step is to show that a left-kernel vector supported on eight
distinct clocks cannot have the weighted scalar moments forced by the
order conditions. Suppose the first zero diagonal is row eight, and
take the same \(\boldsymbol\ell\) with \(\ell_8=1\). Saturation gives
\(\dim E_8^P=16\) (the full dimension is 17 and the terminal coordinate
vector belongs to \(E_8\)), so \(R_4\) is three-dimensional. The five rows
\(\mathbf w^{\mathsf T}\!p(C)\), \(\deg p\le4\), annihilate \(F_8^P\)
at order \(8+4+1+1=14\). They are independent modulo \(R_4\): pairing
with \(p(C)\mathbf1\) gives \(\int_0^1(1-x)p(x)^2\,dx\), strictly positive
for nonzero \(p\). Since \(\dim F_8^P=11\) in a 19-dimensional space,
these rows together with \(R_4\) span its annihilator. Thus for some
\(p\) of degree at most four,
\[
 \boldsymbol\ell^{\mathsf T}\!f(C)\mathbf1
   =\int_0^1(1-x)p(x)f(x)\,dx\qquad(\deg f\le8).
\]
If \(p=0\), interpolation on the eight clocks would give
\(\boldsymbol\ell=0\), contrary to \(\ell_8=1\).

Let \(m\) be the number of nonzero entries of \(\boldsymbol\ell\) and
\(a\) the first such position. If \(m\le2\), test on \(p\) times the
square of the polynomial vanishing on its \(m\) support clocks. That
test has degree at most eight and forces \(p=0\). Hence \(m\ge3\).
The \(m\) clock moments on \(F_{9-m}\) show by Vandermonde that each
support row is clean through grade \(9-m\). The chronological lemma
and the nonzero diagonal at \(a<8\) give \(9-m\le a\); support counting
gives the reverse inequality. Thus the support is exactly the suffix
\(a,\ldots,8\), clean through grade \(a\). Work on the first eight
rows from here on; lower triangularity preserves the grade operations.

**If \(a\ge4\), two clean consecutive rows are incompatible.** Their
taps into positions before \(a\) annihilate \(F_{a-1}\), which contains
\(a-2\) independent columns there from \(L\mathcal P_{a-3}(C)\mathbf1\).
Thus the taps are proportional; row \(a\) has nonzero taps, since
otherwise its quadratic defect would be \(a_{aa}^2/2\). Also \(c_a\ne0\):
exact scalar integration of degrees through \(a-1\) at clock zero
would make row \(a\) zero, by interpolation on its \(a\) distinct clocks.
Writing \(Jf(x)=\int_0^x f(u)\,du\), the two scalar integration identities
and proportional taps give
\[
 Jf(c_{a+1})=\lambda Jf(c_a)+\mu f(c_a)+\delta f(c_{a+1})
   \qquad(\deg f\le a-1).
\]
If \(c_{a+1}\ne0\), choose \(f=(x-c_a)(x-c_{a+1})q\), \(\deg q\le1\).
The two primitive evaluations are independent: a primitive killed by
both would have a zero at zero and double zeros at the two distinct
nonzero clocks, impossible in degree at most four unless it vanishes.
If \(c_{a+1}=0\), then \(f=x(x-c_a)\) gives \(\lambda=0\), and \(f=1,x\)
give \(\mu=\delta=0\). This would make row \(a+1\le7\) zero.

**If \(a\le3\), the defect trace is a monomial.** Put \(g=a+1\) and choose
\(\mathbf h\in F_g\) with \(h_a\ne0\) by the chronological lemma.
The moments through degree \(8-g=m-2\) make
\(\boldsymbol\ell\odot\mathbf h\) a nonzero multiple of the barycentric
weight vector on the support clocks. A vector in \(F_{g+1}\), divided
entrywise by \(\mathbf h\) on that support, consequently has affine
trace: its barycentric moments vanish through degree \(m-3\).
Applying the same argument to \(\mathbf h^{\odot2}\in F_{2g}\) gives
\(h_j=Q(c_j)\) on the support for a polynomial \(Q\) of degree at
most \(g\). In both statements, the asserted polynomial traces are
exactly the subspaces satisfying the indicated moments, by
Vandermonde and dimension.

On this eight-row crop, \(F_a\) is the space supported before \(a\):
it vanishes on the suffix and \(L\mathcal P_{a-2}(C)\mathbf1\)
spans the earlier coordinates (none when \(a=1\)). Therefore
\(\mathbf h-Q(C)\mathbf1\in F_a\) and \(Q(C)\mathbf1\in F_g\).
Both \(AQ(C)\mathbf1\) and the scalar primitive discrepancy
\(AQ(C)\mathbf1-JQ(C)\mathbf1\) belong to \(F_{g+1}\).
It follows that \(JQ\) agrees with \(Q\) times an affine polynomial
on the support. Since \(g+1<m\), this is a polynomial identity.
Writing \(JQ=(\alpha x+\beta)Q\) and differentiating shows that \(Q\)
is a power of the linear factor up to scale; \(JQ(0)=0\) forces its
root to be zero. The constant case is immediate.

Finally \(p(C)\mathbf h\in F_{g+4}\subseteq F_8\), so its read is zero.
On the support it agrees with \((pQ)(C)\mathbf1\). The weighted pairing
makes this read \(\int_0^1(1-x)Q(x)p(x)^2\,dx\). The monomial \(Q\)
has fixed nonzero sign on \((0,1)\), which forces \(p=0\). This finishes
the distinct-clock case. The proof uses only the positive definiteness
of rational moment matrices and works over ordered fields given the
same saturated premises. It does not alter the repeated-clock bound
or settle whether 20 real stages suffice.

### A clock-count bound for zero diagonals and their predecessors

Still assume the saturated **real, non-\(C(2)\)** case
\(t=19,\ \kappa=2\). For any set of prefix stages \(S\), write \(T\) for
its distinct clock values. Suppose \(S\) contains every predecessor
of each of its stages: if \(i\in S\) and \(a_{ij}\ne0\), then \(j\in S\).
Let \(\mathcal K_S\) be the vectors in \(\ker L^{\mathsf T}\) supported
in \(S\). Let \(D\subseteq T\) be the clocks at which
\(A^{\mathsf T}\boldsymbol\ell\) has a nonzero sum of coordinates for
some \(\boldsymbol\ell\in\mathcal K_S\), using the prefix matrix. Then
\[
 \dim\mathcal K_S\le
 \max\bigl(0,\ |T\cup\{0\}|+|D|-9\bigr).
\]
In particular, a zero-diagonal stage needs at least five distinct
clocks among itself and all stages on which it depends.

**Why summing by clock is injective on the left kernel.**
The original rank tuple is \((13,15,17,18,19,20)\). The
[reverse flags](dirk14-width-twenty-marked-full-eleven-m5-m6-reverse-ingress/README.md#3-exact-remaining-lower-flags)
give vanishing first and second reflected defects and
\(M_5=\operatorname{Ann}E_8\) of dimension three. The
[zero-core case](dirk14-width-twenty-marked-full-eleven-m6-corefree-complete/README.md)
and the two-core cases with
[zero](dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-zero-complete/README.md)
or [nonzero](dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-live-nonc2-moving-third-missing-fourth-complete/README.md)
clock sums are excluded. Thus \(M_6=U+q\mathcal P_3\), where \(U\) is the
one-dimensional clock-invariant subspace and \(q\) has a
[nonzero clock sum](dirk14-width-twenty-marked-full-eleven-m5-m6-one-reverse-core-zero-pools-complete/README.md).
Here \(q\mathcal P_3\) denotes coordinatewise multiplication by
polynomials in the reflected clocks, equivalently the original clocks.

Let \(\boldsymbol\ell\in\ker L^{\mathsf T}\) sum to zero at every clock.
It annihilates \(LE_6^P=F_8^P\), so the weighted decomposition in the
previous proof writes it as \(\mathbf r+p(C)\mathbf w\), where
\(\mathbf r\in R_4\) and \(\deg p\le4\). Pairing with \(p(C)\mathbf1\)
gives zero by the clock sums and \(\int_0^1(1-x)p(x)^2\,dx\) by the
order conditions. Thus \(p=0\). After extending by zero past the
prefix, \(R_4=M_5\) because both have dimension three and \(R_4\)
annihilates \(E_8\).

Every vector in \(U\) sums to zero at each clock: interpolation in
the clock operator puts its restriction to one clock back in \(U\),
where it annihilates \(\mathbf1\). Also \(q\mathcal P_3\subset
M_6=\operatorname{Ann}E_7\), so the clock sums of \(q\) have zero
moments through degree ten. By Vandermonde they are nonzero at
at least twelve distinct clocks. A polynomial of degree at most three
cannot cancel all those sums, so \(\boldsymbol\ell\in M_5\cap U\).
The reverse flags give \(M_5\cap U=0\) or
\(M_5\cap U=\mathbb R\mathbf d\), where \(\mathbf d\) is the cubic
reflected defect in ordinary chronology. At \(t\),
\(a_{tt}=(1-c_t)/2\) and \(d_t=b_t(1-c_t)^3/6\ne0\).
But \(L_{tt}=-a_{tt}^2\ne0\) forces \(\ell_t=0\).
Thus \(\boldsymbol\ell=0\) in both cases.

**Count the independent value and derivative conditions.**
The prefix \(A^{\mathsf T}\) and \(L^{\mathsf T}\) preserve support in
\(S\): transposing nonzero taps sends an index only to its predecessors,
and the same holds for the commutator. For
\(\boldsymbol\ell\in\mathcal K_S\) put
\(\boldsymbol\mu=A^{\mathsf T}\boldsymbol\ell\).
The primitive discrepancy for \(g'\) belongs to \(F_8^P\) when
\(\deg g\le8\) and \(g(0)=0\), and gives
\[
 \sum_{i\in S}\ell_i g(c_i)-\sum_{i\in S}\mu_i g'(c_i)=0.
\]
Let \(N=|T\cup\{0\}|+|D|\). Apart from the prescribed value at zero,
these are \(N-1\) data: values at the nonzero clocks and derivatives
at \(D\). The evaluation map from polynomials of degree at most eight
with zero constant term to these data has rank \(\min(8,N-1)\).
Its kernel consists exactly of polynomials divisible by the product
of \(x-z\) for \(z\in T\cup\{0\}\), with one extra factor at each
\(z\in D\). Thus the possible coefficient vectors form a space
of dimension \(\max(0,N-9)\). The map from \(\mathcal K_S\) to these
coefficient vectors is injective: if the recorded coefficients vanish,
all the nonzero-clock sums of \(\boldsymbol\ell\) vanish, and the pure
profile \(Q_5(C)\mathbf1\), with \(Q_5(0)=-1/6\), clears the zero-clock
sum. The preceding argument then forces \(\boldsymbol\ell=0\).

For a zero diagonal take \(S\) to be that stage and all its
predecessors. The restriction of the triangular \(L^{\mathsf T}\)
to \(S\) is singular, giving \(\dim\mathcal K_S\ge1\). Four clocks
would give \(N\le9\). If there are exactly two zero diagonals in the
prefix, take the union of their predecessor sets, including both
stages. The complementary triangular block is nonsingular, so all
of the two-dimensional left kernel lies in \(\mathcal K_S\) and
\(N\ge11\). If the union has only five clocks, they are all nonzero
and all five must contribute a derivative coefficient. A zero
diagonal with no successor in \(S\) and a unique clock there has
\(\mu_i=0\) for every left-kernel vector. Such a stage forces
the union to have at least six clocks. In particular this applies
to the later zero if its clock does not repeat. These constraints
do not settle the unrestricted real 20–21 stage interval.

### When two zero diagonals use exactly eleven Hermite conditions

Keep the previous hypotheses and suppose the two zero diagonals are
at \(i<j\), with no others in the prefix. Use the union of their
predecessor sets for \(S\). When \(|T\cup\{0\}|+|D|=11\), if \(c_i\in D\)
and row \(i\) is unique at its clock **in its own predecessor set**,
then \(c_i=c_j\). In particular \(c_i\in D\) is automatic if the
union has five clocks. This puts a constraint on which actual rows
can realize equality in the abstract count.

Write \(N=A^{\mathsf T}\) on the prefix, and let \(\lambda_a,\mu_a\)
be the sums of \(\boldsymbol\ell,N\boldsymbol\ell\) at clock \(a\).
Set
\[
 V(x)=\prod_{a\in T\cup\{0\}}(x-a)\prod_{a\in D}(x-a).
\]
For affine \(K\), sum the finite residues of \(gK/V\). This linear
functional on the Hermite data vanishes on every \(g\) of degree
at most eight, since \(gK/V\) has no \(x^{-1}\) coefficient at infinity.
The functions \(K=1,x\) give independent data rows. At each nonzero
simple node, the value coefficient is \(K(a)/V'(a)\); at each double
node the derivative coefficient is \(\gamma_a K(a)\), where
\(\gamma_a=1/(V/(x-a)^2)(a)\ne0\). Thus a zero data row forces the
affine \(K\) to vanish at every nonzero node. There are at least five
such nodes since \(\deg V=11\) and each multiplicity is at most two.

By the tight count and injectivity of the pooled Hermite read, these
data rows lift to a basis \(\boldsymbol\ell_1,\boldsymbol\ell_x\)
of the actual kernel. Multiplication of the test polynomial by \(x\)
gives \(\mu_{x,a}=a\mu_{1,a}\) at every node, and
\(\lambda_{x,a}=a\lambda_{1,a}-\mu_{1,a}\) at every nonzero node.
Consequently
\(\boldsymbol\delta=\boldsymbol\ell_x-(C-N)\boldsymbol\ell_1\)
can have a nonzero sum only at zero. Also \(N\boldsymbol\delta\)
has zero sums by \(L^{\mathsf T}=N(C-N)-CN\).

Let \(p_1,p_x\) be the weighted scalar signatures from the previous
proof, of degree at most four. The primitive discrepancy for a
polynomial \(f\) of degree at most seven belongs to \(F_8^P\).
Using it and integrating the polynomial primitive by parts gives
\[
 \boldsymbol\delta^{\mathsf T}f(C)\mathbf1=\int_0^1G(x)f(x)\,dx,
 \qquad G(x)=(1-x)(p_x(x)-xp_1(x))+\int_x^1(1-y)p_1(y)\,dy.
\]
Since \(\deg G\le6\), the test \(f=xG\) is paid. Its read vanishes
at zero, so \(\int_0^1 xG^2\,dx=0\). Thus \(G=0\) and \(f=1\)
clears the remaining sum.

Now \(\boldsymbol\delta\) annihilates \(F_7^P\) because \(C-A\)
advances it into \(F_8^P\); zero clock sums kill the scalar columns.
Extending by zero gives \(\boldsymbol\delta\in M_6\) and
\(N\boldsymbol\delta\in M_7^0\). The actual reverse flags give
\(M_6=U+q\mathcal P_3\), \(M_7^0=U+q\mathcal P_4\). The at least
twelve nonzero clock sums of \(q\) force each zero-pooled vector
in either space into \(U\). If \(\boldsymbol\delta\ne0\), then
\(N\boldsymbol\delta=\eta\boldsymbol\delta\) because \(U\) is a line.
The line is clock-local, so \(L^{\mathsf T}\boldsymbol\delta
=-\eta^2\boldsymbol\delta\), and \(\eta\ne0\) by injectivity of
clock sums on the kernel. But the \(j\)-th coordinate of
\(N\boldsymbol\delta\) is zero by support and \(a_{jj}=0\). In
either case \(\delta_j=0\), so \((\ell_x)_j=c_j(\ell_1)_j\).

The earlier supported kernel has dimension one. This forces
\((\ell_1)_j\ne0\), since otherwise both basis vectors would lie in
it. Hence \(\boldsymbol\ell_x-c_j\boldsymbol\ell_1\) spans that
line, which is already supplied by the predecessor set of \(i\).
Its derivative coefficient at \(a\in D\) is \(\gamma_a(a-c_j)\).
At \(c_i\) this coefficient is zero by uniqueness in the earlier
predecessor set and \(a_{ii}=0\). Thus \(c_i=c_j\).

The scalar count alone cannot exclude five clocks. On the five
Gaussian nodes \(a\) for \((1-x)\,dx\), with weights \(G_a\) exact
through degree nine, the two pooled pairs
\[
 (\lambda_a,\mu_a)=(G_a,(1-a)G_a/2),\qquad
 (\lambda_a,\mu_a)=((3a-1)G_a/2,a(1-a)G_a/2)
\]
satisfy the paid scalar and primitive identities. The two scalar
signatures are \(1,(3x-1)/2\). Gaussian exactness and integration
by parts give the derivative pairings with densities
\((1-x)^2/2,x(1-x)^2/2\), respectively. This example realizes
the abstract two-dimensional pooled space, not a physical tableau.
The equality of clocks above uses actual stage coordinates.

## Which ODEs detect the conditions?

For nonnegative integers $a_0,\ldots,a_k$, use the chain
$y_i'=t^{a_i}y_{i+1}$ for $0\le i\le k$, with
$y_{k+1}'=0$, starting at $t=0$ with only $y_{k+1}=1$.
Successive integration gives a single monomial in the first exact
component. The RK stage equations can also be evaluated component
by component, even for an implicit tableau. In the first component,
the coefficient of $h^{k+1+\sum_i a_i}$ is
$\mathbf b^{\mathsf T}\!C^{a_0}A C^{a_1}\cdots A C^{a_k}\mathbf1$.
The exact coefficient is its paired iterated integral. Every word
appears this way, so one-step order at $t=0$ on these systems
gives all the required conditions over the reals.

The [fixed-dimension refinement](RK-LINEAR-TEST-DIMENSION.md)
uses matrix polynomial identities to reduce the test dimension.
Two affine variables suffice through order eight and 79 suffice
through order 256 (80 for homogeneous tests after adjoining a
constant state). This is a written implication between test
classes, not a proof these dimensions are necessary for the
stage bounds.

## A reusable pivot argument for a cropped reverse core

In the tight-pair argument above, restrict attention to the stages
through the later zero-diagonal pivot \(j\). For \(N=A^{\mathsf T}\)
and a \(C\)-invariant subspace \(U\) meeting
\(\ker(NC-CN-N^2)\) trivially, define the crop
\begin{equation}
 W\coloneqq\{\mathbf v\in U:v_i=0\text{ for }i>j\}.
\end{equation}
Suppose \(\boldsymbol\delta,N\boldsymbol\delta\in W\) and
\(a_{jj}=0\). It is enough that \(W\), rather than all of \(U\),
have dimension at most one, or more generally that \(NW\subseteq W\).

Indeed, in the one-dimensional case any nonzero
\(\boldsymbol\delta\) spans \(W\), so \(NW\subseteq W\) follows.
Let \(W_{<j}\) be the kernel of the \(j\)-th coordinate on \(W\).
If \(W/W_{<j}\) is nonzero, \(N\) acts there by zero, because
\(N\) is upper triangular and \(a_{jj}=0\). The diagonal matrix
\(C\) preserves both spaces. Thus \(NC-CN-N^2\) acts by zero on
this one-dimensional quotient, contrary to being injective,
hence surjective, on the finite-dimensional \(W\).
Therefore \(\delta_j=0\). In particular a rank-two core
qualifies if it contains a vector nonzero after \(j\).

The invariance or dimension hypothesis cannot simply be dropped.
For instance take the lower triangular rows
\((2),(0,1),(1,-2,2),(0,-2,0,3),(0,-1,1,1,0)\) and
\(\boldsymbol\delta=(0,-1,0,0,1)^{\mathsf T}\). Its two-dimensional
core spanned by \(\boldsymbol\delta,N\boldsymbol\delta\) is
\(C\)-invariant with zero clock sums, and pooling is injective
on the commutator kernel (whose generator is
\((9,-16,-12,-8,24)^{\mathsf T}\), with clock sums \(9,-12\)).
But \(N^2\boldsymbol\delta\) leaves the core and \(\delta_5=1\)
at a zero-diagonal pivot. This is a linear-algebra example, not
an order-fourteen tableau.

### A dimension test for a later nonzero coordinate

Let \(U\) be the largest \(Y\)-invariant subspace of \(M\), with
\(r=\dim(M/U)\). If \(\mathbf v,Y\mathbf v,\ldots,Y^r\mathbf v\)
belong to \(M\), then \(\mathbf v\in U\). Otherwise, the first
dependence of these vectors modulo \(U\) would give a nonzero
invariant subspace within \(M/U\). Its inverse image in \(M\)
would contradict maximality of \(U\).

For a real width-20 order-fourteen tableau, take
\begin{equation}
 Y\coloneqq I-C,\qquad M_j\coloneqq \operatorname{Ann}E_{13-j},
 \qquad
 \mathbf d\coloneqq A^{\mathsf T}\!Y^2\mathbf b-Y^3\mathbf b/3 .
\end{equation}
The [reflected row theorem](../lean/RKCert/ReviewedNative/ReflectedMoments.lean)
puts \(\mathbf d\) in \(M_3\) at order \(10+2+2=14\). Since \(Y\)
is symmetric and \(YE_j\subseteq E_{j+1}\), the first four vectors
of its orbit lie in \(M_6\). If \(e_7=15\) and the invariant core
of \(M_6\) has dimension two, then \(r=3\) and
\(\mathbf d\in U\).

Let \(t\) be the last coordinate with \(b_t(1-c_t)\ne0\), writing
\(y_t=1-c_t\). If \(c_s\ne1\), then \(t=s\); the
[full twelfth-grade result](dirk14-width-twenty-deficient-twelfth-complete/README.md)
gives \(A^{\mathsf T}\!\mathbf b=Y\mathbf b\) and hence
\(a_{ss}=y_s\). Thus \(d_s=2b_sy_s^3/3\ne0\).
If \(c_s=1\), use the [terminal-one normalization](dirk14-width-twenty-terminal-one-cubic-normalization/README.md#1-the-terminal-one-tableau-admits-two-corrections-preserving-original-low-data).
It preserves \(Y\), \(E_7\), and therefore \(U\), and gives
\(A^{\mathsf T}\!Y\mathbf b=Y^2\mathbf b/2\). At coordinate \(t\)
this says \(a_{tt}=y_t/2\), giving \(d_t=b_ty_t^3/6\ne0\).
Either way the crop strictly before \(t\) has dimension at most one.
This includes the saturated \(C(2)\) rank tuple. It provides the
needed later coordinate, but does not place the Hermite
discrepancies in \(U\) or prove pooling injective in that case.

### Six clocks before the later zero in the saturated \(C(2)\) case

Keep the hypotheses of the [saturated two-dimensional kernel](#full-rooted-order-the-saturated-two-dimensional-kernel), with \(C(2)\) and exactly two zero diagonals in the leading 19 stages. The first row is literally zero by \(C(2)\); denote the second zero pivot by \(j\). The predecessor cone including \(j\) and the origin must contain at least **six distinct clocks**. At equality, the clock of \(j\) must already occur in that cone before \(j\).

The anchored odd cuts \((1,3),(3,5),(5,6)\) give
\(14=\dim E_7^P\ge19-\nu_1-\nu_3-\nu_5\), where
\(\nu_i=\dim(\ker L\cap E_i^P)\). The first nonzero clock
\(v\) gives \((L\mathbf c)_i=-v^3/4\) at its debut, so
\(\nu_1=1\). Since \(\dim\ker L=2\), both remaining losses
are two. In particular \(\ker L\subseteq E_3^P\).

The actual commutator images give
\[
 F_9^P=LE_7^P,\qquad F_{10}^P=LE_8^P .
\]
For the upper dimensions on the left, work first on the full
tableau. A clock polynomial of degree at most five (at grade
nine) or four (at grade ten) that evaluates into the pure
defect space must vanish at zero. Write it as \(xq(x)\).
Pairing its evaluation with the ordinary weights times \(q\) is
paid through grade thirteen and gives \(\int_0^1xq(x)^2\,dx=0\).
Thus the dimensions are at most \(18-6=12\) and \(19-5=14\).
The two images on the right attain these bounds, since the
projected dimensions are \(14,16\) and the kernel has dimension
two in both.

The triangular \(L\) has exactly two zero diagonal entries and
nullity two. Its zero eigenvalue is semisimple, so
\(\ker L^{\mathsf T}\) and \(\ker L\) pair nondegenerately.
If a left-kernel vector has zero sum on each clock, it annihilates
the clock columns; it also annihilates \(F_3^P\subseteq LE_8^P\).
It therefore annihilates \(E_3^P\), hence \(\ker L\), and must
be zero. This proves injectivity of clock sums without a hypothesis
on the reverse core.

Let \(T\) be the clocks in the predecessor cone of \(j\), including
\(j\) and the origin. The full left kernel is supported there,
because the complementary triangular block has no zero diagonal.
Let \(D\subseteq T\) be the clocks at which some
\(A^{\mathsf T}\boldsymbol\ell\), for
\(\boldsymbol\ell\in\ker L^{\mathsf T}\), has nonzero clock sum.
The primitive defects in \(F_{10}^P\) imply that the value and
derivative coefficients supplied by \(\boldsymbol\ell\)
annihilate all polynomials \(g\) with \(g(0)=0\) and
\(\deg g\le10\). These coefficients determine the left-kernel
vector modulo \(\mathbf e_1\): subtract the remaining zero-clock
sum times \(\mathbf e_1\) and use the clock injectivity just proved.
With \(m=|T|+|D|\), the polynomial evaluation on the \(m-1\)
recorded coefficients has rank \(\min(10,m-1)\) by divisibility
by the prescribed simple and double roots. A nonzero coefficient
vector annihilating it therefore requires \(m\ge12\).
Consequently \(|T|\ge6\). At equality every clock in \(T\) is
derivative-live. The coordinate
\((A^{\mathsf T}\boldsymbol\ell)_j\) vanishes by support and
the zero diagonal, so the clock of \(j\) must have an earlier
occurrence. This remains a restriction on a saturated chart,
not an unrestricted width-20 exclusion.



### Triangular support bounds paid pairings in the terminal-one C(2) chart

Let \(B\) be a lower triangular matrix over a field with nullity \(k\). Take \(V\subseteq\ker B\) and \(W\subseteq\ker B^{\mathsf T}\). Suppose a family of lower triangular matrices has zero diagonal at every zero diagonal of \(B\), and for every nonzero \(\mathbf v\in V,\boldsymbol\ell\in W\) at least one member \(M\) has \(\boldsymbol\ell^{\mathsf T}M\mathbf v\ne0\). Then
\[
                         \dim V+\dim W\le k.
\]
If \(W=0\), this follows from \(V\le\ker B\), including the empty index set. Otherwise choose \(0\ne w\in W\) whose last nonzero index \(j\) is as early as possible, and let \(P=\{i:i<j\}\) and \(B_P=B[P,P]\). Lower triangularity and \(w_i=0\) for \(i>j\) give
\((B^{\mathsf T}w)_j=B_{jj}w_j=0\), so \(B_{jj}=0\).

Restriction to \(P\) maps \(V\) into \(\ker B_P\): rows \(i\in P\) of \(B\) have no input from the complement of \(P\). It is injective. Indeed, if \(v\) vanishes on \(P\), then \((Mv)_i=0\) for \(i<j\) by triangularity, and \((Mv)_j=M_{jj}v_j=0\) by the diagonal condition. As \(w_i=0\) for \(i>j\), every \(w^{\mathsf T}Mv\) is zero, forcing \(v=0\). Thus \(\dim V\le\dim\ker B_P\).

Extending by zero maps \(\ker B_P^{\mathsf T}\) injectively into \(\ker B^{\mathsf T}\): on \(P\) the restricted equation is unchanged, and outside \(P\) each entry is zero since \(B_{ik}=0\) for \(i\in P,\ k\notin P\). Its image is disjoint from \(W\), since any nonzero vector supported in \(P\) ends before \(j\). Consequently
\[
\dim V+\dim W\ \le\ \dim\ker B_P^{\mathsf T}+\dim W
\ \le\ \dim\ker B^{\mathsf T}\ =\ \dim\ker B,
\]
using equality of the nullities of a square matrix and its transpose, also for \(B_P\).

**Apply the lemma to real terminal-one \(C(2)\) DIRK14.** Use an ordinary real lower triangular width-20 tableau of full rooted order fourteen with \(C(2)\), \(u=20\), and \(t<u\), where \(u,t\) are the last supports of \(\mathbf b,(I-C)\mathbf b\), respectively. Use the [terminal-one corrections](dirk14-width-twenty-terminal-one-cubic-normalization/README.md#1-the-terminal-one-tableau-admits-two-corrections-preserving-original-low-data): they preserve full order, the needed rooted grades, and the leading commutator block strictly before \(t\). For the resulting prefix through \(t\), let \(L=CA-AC-A^2\) and use \(E_h^P,F_h^P\) for its genuine rooted and pure spaces. Write
\begin{equation}
 r_h\coloneqq \dim E_h^P,\qquad
 \nu_h\coloneqq \dim(\ker L\cap E_h^P),\qquad
 \kappa\coloneqq\dim\ker L.
\end{equation}
Here \(\kappa\) is also the original leading nullity before \(t\) by the nonzero normalized last diagonal. Since \(C(2)\) gives a literal zero first row and \(L\mathbf1=0\), the trailing block \(B\) after removing the origin has nullity \(\kappa-1\). For any polynomial \(q\), the trailing operator \(Aq(C)\) is lower triangular and has zero diagonal wherever \(B\) does.

The paid right subspace has dimension \(\nu_3-1\): take \(\mathbf v\in\ker L\cap E_3^P\) with \(v_1=0\). Write \(\mathbf v=g(C)\mathbf1+\mathbf f\), with \(\mathbf f\in F_3^P\), \(g=xg_0\), and \(\deg g_0\le2\). As in the [grade-three debut](https://github.com/dzhang314/RKResearch/blob/a3d761a99/ai-generated/research/DIRK-LINEAR-WORD-BOUND.md#the-saturated-c2-chart-forces-three-zero-diagonals), \(F_3^P\) meets \(\ker L\) trivially: the cubic defect \(AC^2\mathbf1-C^3\mathbf1/3\) spans it, and the first nonzero clock \(a\) gives entry \(a^3/6\) and commutator entry \(-a^5/24\). Thus \(g_0\ne0\) whenever \(\mathbf v\ne0\); its choice is unique by polynomial separation at grade three.

#### Counting a paid left density

The same dimension count works with any positive Beta output. Suppose the \(n\)-row leading prefix has a literal zero first row and an output \(\mathbf w\) that evaluates every rooted profile through grade \(h\) against \((1-x)^B\,dx\), with \(B\) a nonnegative integer. Let \(r_j,\nu_j,\kappa\) denote the rooted ranks, the right-kernel ranks in those grades, and the nullity of \(L\) on this prefix. For \(a\ge2\), \(d+1\le a\) and \(a+d\le h\), set
\begin{equation}
 Z\coloneqq\operatorname{Ann}E_a\ \oplus\
     \{p(C)\mathbf w:p\in\mathcal P_d\}\ \oplus\ \mathbb R\mathbf e_1 .
\end{equation}
Here \(\mathcal P_d\) consists of polynomials of degree at most \(d\). The sum is direct: test a putative dependence against \(xp(x)\) at grade \(2d+1\le h\) to force \(p=0\), then against the constant. It annihilates \(F_a\) at \(a+d\le h\), so \(Z\) and the left kernel both lie in \(\operatorname{Ann}LE_{a-2}\). Their intersection has dimension at least \(\kappa+d+2+r_{a-2}-r_a-\nu_{a-2}\). If \(L_{nn}\ne0\) and some element of \(\operatorname{Ann}E_a\) is nonzero at row \(n\), the portion with \(p=0\) has dimension at most \(n-r_a\): all left-kernel rows vanish at \(n\), and that is an effective condition on \(\operatorname{Ann}E_a\oplus\mathbb R\mathbf e_1\). Thus the dimension of the available polynomial densities is at least
\begin{equation}
                   \kappa+d+2+r_{a-2}-\nu_{a-2}-n.                 \tag{15}
\end{equation}
Each selected row acts on scalar profiles through grade \(a\) by \((1-x)^B p(x)\,dx\) plus a possible evaluation at zero. Its transpose advance pays degree \(a-1\), with density
\begin{equation}
 T(x)\coloneqq\int_x^1(1-y)^B p(y)\,dy=(1-x)^{B+1}R(x),
             \qquad \deg R\le d .                                  \tag{16}
\end{equation}
Indeed the primitive vanishes at zero, and \(R\ne0\) if \(p\ne0\). We use this same count again on a shorter prefix below.

In the normalized prefix through \(t\), use \(B=1,h=12\), \(a=9\) or \(10\), and \(d=12-a\). The last diagonal of \(L\) is nonzero, and the [reflected cubic](../lean/RKCert/ReviewedNative/ReflectedMoments.lean#L176-L183) belongs to \(\operatorname{Ann}E_a^P\) with entry \(b_t(1-c_t)^3/6\ne0\) at \(t\). Thus (15) gives \(\kappa+14-a+r_{a-2}-\nu_{a-2}-t\) independent densities. Choose a complement to the zero-polynomial kernel and remove the origin coordinate using \(\mathbf e_1^{\mathsf T}L=0\), so that these left vectors pair on the trailing block. For the anchored grade-three right vector above, (16) gives
\[
             \boldsymbol\ell^{\mathsf T}\!Aq(C)\mathbf v
                =\int_0^1 x(1-x)^2 R(x)g_0(x)q(x)\,dx .
\]
Here \(\deg q\le a-4\), so \(q=Rg_0\) is paid, and positivity gives a nonzero pairing for every nonzero selected right and left vector.

**What the ranks force.** Applying the support lemma gives
\[
 \nu_{a-2}-\nu_3\ge r_{a-2}+14-a-t .
\]
For \(a=9\), the [anchored odd cuts](#six-clocks-before-the-later-zero-in-the-saturated-c2-case) give \(r_7\ge18-\nu_3-\nu_5\) using only the literal origin and the true weighted order budget. Hence
\[
                      t+\nu_5+\nu_7\ge23,\qquad t+2\kappa\ge23 .
\]
In particular \(\kappa=3\) requires \(t\ge17\), and \(t=17\) requires \(\nu_5=\nu_7=3\) and \(r_7+\nu_3=15\). These intermediate constraints do not require a terminal coordinate mark or full \(E_{11}\); the equality case is ruled out below.

For \(a=10\), one gets \(\nu_8-\nu_3\ge r_8+4-t\). Since the reverse rank budget gives \(r_8\le t-3\), this forces a new kernel direction between grades three and eight exactly when \(r_8=t-3\). In the saturated case \(\kappa=2\), the [saturation argument](#full-rooted-order-the-saturated-two-dimensional-kernel)
gives \(t=19,e_7=15,e_8=17\). The terminal coordinate mark then gives
\(r_7=14,r_8=16\). The odd bound forces \(\nu_3=\nu_5=2\), while this
new inequality gives \(\nu_8\ge3\). Thus the entire saturated
terminal-one \(C(2)\) case is impossible. The earlier
[direct proof](https://github.com/dzhang314/RKResearch/blob/fb8724f92ff3405008b6ec2ca4eb1388957c86af/ai-generated/research/DIRK-LINEAR-WORD-BOUND.md#the-saturated-c2-chart-is-impossible)
is retained at its original revision.

At \(\kappa=3,\nu_3=2,\nu_8=3\), these estimates can guarantee just one
direction per side, not a second pair. The endpoint dimension credit
is earned for \(a\le10\); applying it at \(a=11\) would need a separate
argument on \(\operatorname{Ann}E_{11}^P\).

These are real full-order restrictions on the terminal-one \(C(2)\) chart. The rank proof neither excludes all \(\kappa\ge3\) nor changes the unrestricted width interval.

### An extremal pure direction rules out equality in the terminal-one \(C(2)\) budget

Keep the normalized real terminal-one \(C(2)\) hypotheses of the [paid support argument](#triangular-support-bounds-paid-pairings-in-the-terminal-one-c2-chart). For \(\kappa\ge3\), the stronger bound is \(t+2\kappa\ge24\). We first isolate the triangular restriction and the rooted support test that will be reused.

#### The last-zero restriction

Let \(B\) be lower triangular over a field \(\mathbb F\) with last zero diagonal at row \(z\). Let \(Q\) consist of the rows strictly before \(z\) and let \(\beta\) be row \(z\) restricted to \(Q\). The restriction and the pivot coordinate give the linear equivalence
\begin{equation}
 \ker B\simeq(\ker B_Q\cap\ker\beta)\times\mathbb F,
                   \qquad \mathbf v\longmapsto(\mathbf v|_Q,v_z).
                                                                    \tag{17}
\end{equation}
Indeed a prefix kernel vector must pass just the row-\(z\) test \(\beta=0\); then its coordinate at \(z\) is free and every later row is solved by its nonzero diagonal. The inverse image of \((0,1)\) is the canonical suffix vector. Every left-kernel row stops at or before \(z\), by the last nonzero entry in its triangular equation.

Two consequences distinguish the cases below. If the suffix vector is \(B\mathbf u\), then \(\mathbf u|_Q\in\ker B_Q\) but \(\beta(\mathbf u|_Q)\ne0\). The prefix has the same nullity as \(B\), and every left-kernel row stops strictly before \(z\), since it pairs to zero with \(B\mathbf u\). Conversely, if a left-kernel row is nonzero at \(z\), pair it with \(B\mathbf x\) for an arbitrary extension of a vector in \(\ker B_Q\). This forces \(\beta\) to vanish on that kernel, so the prefix nullity is one smaller. In both cases the kernel of restriction on \(\ker B\) is the canonical suffix line. For the RK commutator, leading blocks preserve its defining formula, and genuine rooted and pure spaces restrict to the same spaces of the cropped tableau.

#### The cubic and the fourth pure space

Under \(C(2)\), the only pure grade-three line is generated by
\begin{equation}
                   \mathbf h\coloneqq AC^2\mathbf1-C^3\mathbf1/3.
\end{equation}
At the first nonzero clock \(c_i=a\), the diagonal is \(a/2\), \(h_i=a^3/6\) and \((L\mathbf h)_i=-a^5/24\). Thus the cubic line does not meet the right kernel on any prefix with a nonzero clock. If all clocks on a leading prefix are zero, every positive-grade rooted profile there is zero by causality.

On any leading crop, an \(A,C\)-invariant space \(W\) containing \(\mathbf h\) contains \(\mathbf c=C\mathbf1\). Otherwise choose \(\mathbf u=\mathbf c-\boldsymbol\eta\) with \(\boldsymbol\eta\in W\) supported on nonzero clocks so that the first nonzero coordinate \(j\) of \(\mathbf u\) is as late as possible. The spectral projection onto nonzero clocks is a polynomial in \(C\) and preserves \(W\). Hence no element of \(W\) vanishing before \(j\) can have nonzero entry there: its projection could be used to postpone \(j\). Both \(A\mathbf u-C\mathbf u/2\) and \(AC\mathbf u-C^2\mathbf u/3\) are in \(W\), by the two primitive identities modulo \(W\). They vanish before \(j\), so their entries at \(j\) give \(a_{jj}=c_j/2=c_j/3\), impossible as \(c_j\ne0\). It follows that a pure space containing \(\mathbf h\) cannot plateau while a positive Beta output pays its scalar action: a plateau would be \(A,C\)-invariant and contain \(\mathbf c\), whose weighted moment is positive. In particular \(F_4\) has dimension at least two and the five anchored clock columns imply \(r_4\ge7\).

Now suppose the canonical last-zero vector \(\mathbf v\) is in grade four, \(\dim F_4\le2\), and a left-kernel row has nonzero paid grade-ten density \((1-x)p(x)\), \(\deg p\le2\). Its transpose advance is supported strictly before \(z\) because \(a_{zz}=0\). For the anchored profile \(xg_0(x)\) of \(\mathbf v\), \(\deg g_0\le3\), test this advance on \((Rg_0)(C)\mathbf v\), where the clock multiplier is the polynomial \(Rg_0\) from (16). Its degree is at most five and the column is in grade nine. The supports give zero; the scalar value is \(\int_0^1 x(1-x)^2(Rg_0)^2\). Thus \(\mathbf v\) is pure. Then \(F_4\) is spanned by \(\mathbf h,\mathbf v\), and before \(z\) restricts to the \(A,C\)-invariant cubic line. The observation above puts \(\mathbf c\) on that line, so the crop has only zero clocks and at most one nonzero clock. By \(C(2)\) the span of \(\mathbf1,\mathbf c\) there is closed under \(A\) and entrywise products; it contains every cropped rooted profile. Any anchored reachable right-kernel vector must restrict to a multiple of \(\mathbf c\), which vanishes by the entry \(-a^3/4\) of \(L\mathbf c\) at the first nonzero clock, or directly if all clocks are zero. Hence at most one anchored reachable kernel direction can exist, by (17). This test does not require all of those directions to be in grade four.

**Pay the test at equality.** If \(t+2\kappa=23\), the earlier \(t+\nu_5+\nu_7\ge23\) forces \(\nu_5=\nu_6=\nu_7=\kappa\), and
\[
 t-3\ge r_8\ge r_4+13-\nu_4-\nu_6\ge20-2\kappa=t-3 .
\]
Thus \(r_4=7,\nu_4=\kappa,r_8=t-3\). The last-zero vector is in grade four, and (15) pays a nonzero grade-ten left row because \(\kappa+4+r_8-\nu_8-t=1\). The test contradicts the \(\kappa-1\ge2\) anchored directions. This proves \(t+2\kappa\ge24\), without a terminal coordinate mark or full \(E_{11}\).

At the next equality \(t+2\kappa=24\), the same inequalities force \(\nu_6=\kappa\) and, after applying the same grade-four test to \((7,\kappa,t-3)\), leave only
\[
 (r_4,\nu_4,r_8)\in\{(7,\kappa,t-4),\ (7,\kappa-1,t-3),\ (8,\kappa,t-3)\}.
\]

### A rooted square rules out a grade-five last-zero direction

The rooted square removes the shared boundary coordinate. Suppose an anchored right vector \(\mathbf v\) of grade at most \(d\ge2\), with scalar profile \(g(0)=0\), starts at a zero diagonal \(z\) of \(A\) with \(v_z\ne0\). A left row supported through \(z\) pays scalar profiles through grade \(a\ge2d\) by \((1-x)^B p(x)\,dx\) plus an origin evaluation, where \(0\ne p\in\mathcal P_2\). The pure relation
\begin{equation}
      \mathbf v\odot\mathbf v-2A\bigl(g'(C)\mathbf v\bigr)\in F_{2d}
                                                                    \tag{18}
\end{equation}
has equal scalar profiles because \(g^2=2\int_0^x g'(y)g(y)\,dy\). The primitive term vanishes through \(z\), so (18) forces \(\ell_z v_z^2=0\). The direct and primitive readings are now disjoint in support. With \(T\) from (16), the primitive tests give \(\int_0^1 Tgq=0\) for \(\deg q\le a-d-1\). Integration by parts on the direct tests, subtracting the already paid \(gq'\) term, gives
\begin{equation}
                    \int_0^1 T g'q=0 \qquad(\deg q\le a-d).          \tag{19}
\end{equation}
The endpoint terms vanish since \(g(0)=0=T(1)\). If \(a\ge2d+1\), choose \(q=Rg'\) in (19); positivity forces \(g=0\).

Even at \(a=2d\) the conclusion holds. If \(g\ne0\), \(Rg'\) is a nonzero degree-\((d+1)\) orthogonal polynomial for \((1-x)^{B+1}\,dx\), by (19) and the bound on its degree. Its roots are all simple and interior, by the sign-change test. In particular \(R\) is quadratic and \(g'\) has \(d-1\) distinct roots disjoint from those of \(R\). Gaussian quadrature at the roots of \(Rg'\) is exact through degree \(2d+1\), by dividing by this orthogonal polynomial and interpolating the remainder; its weights are positive by integrating the squared cardinals. In the primitive tests choose degree-\((d-2)\) cardinals on the \(g'\)-roots. The \(R\)-nodes drop out, forcing \(g\) to vanish at each root of \(g'\). Together with \(g(0)=0\), the double roots would give \(\deg g\ge2d-1>d\). This proves the support test.

**A crop consequence.** Suppose a leading crop carries such a grade-ten
left row with \(B=1\), and its last zero diagonal lies after the origin.
If its fifth pure space has dimension at most three, the canonical
last-zero vector cannot belong to \(E_5\). Otherwise (18)–(19) make it
pure and show \(\ell_z=0\); restriction before \(z\) loses one pure
direction but retains the left row and its scalar action. In that
smaller crop the test \(xp(x)\) requires a nonzero clock. The cubic
defect then spans a nonzero line by \(C(2)\). A pure plateau from grade
three to five would give an \(A,C\)-invariant pure space containing the
cubic, hence containing \(\mathbf c\) by the cubic observation.
Testing \(p(C)\mathbf c\) would give zero instead of the positive
integral of \(x(1-x)p^2\). The smaller crop therefore has at least
three pure directions through grade five, a contradiction.

In particular, when \(r_5=9\) and \(r_8=t-3\), (15) pays the required
grade-ten density and the anchored split gives \(f_5=3\).
Since \(LE_3^P\subseteq F_5^P\), \(\nu_3\ge2\), so the last zero is
after the origin. Thus \(\nu_5<\kappa\).

### A pure grade-six direction would pull the kernel back to grade four

At \(t+2\kappa=24\), \(\kappa\ge3\), consider either \((r_4,\nu_4,r_8)=(7,\kappa-1,t-3)\) or \((8,\kappa,t-3)\). In both, \(r_4-\nu_4=8-\kappa\). The even cuts \((4,6),(6,5)\) give \(r_6\ge15-\kappa\) and \(r_8\ge r_6+6-\nu_6\), so \(r_6=15-\kappa,\nu_6=\nu_8=\kappa\). The anchored degree-six clock split gives \(\dim F_6^P=r_6-7=8-\kappa=\dim LE_4^P\), hence \(F_6^P=LE_4^P\). Formula (15), at \(a=10,d=2,h=12\), pays a nonzero grade-ten left density in both tuples: \(\kappa+4+r_8-\nu_8-t=1\).

In the first tuple the canonical last-zero vector cannot belong to \(E_4^P\), by the [fourth pure space test](#the-cubic-and-the-fourth-pure-space), since \(\dim F_4^P=2\) and at least two anchored kernel directions are reachable by grade six. In the second it does belong to \(E_4^P\), and the grade-nine primitive square in that test forces it pure. This purity step does not require the bound on \(\dim F_4^P\).

In either tuple a pure canonical vector in \(E_6^P\) is \(L\mathbf u\) for some \(\mathbf u\in E_4^P\). By (17), the strict predecessor has nullity \(\kappa\). There are \(\kappa-1\) independent restrictions of grade-four full-kernel vectors: in the first tuple restriction is injective on those vectors, and in the second its only kernel is the canonical line. The restriction of \(\mathbf u\) lies in the cropped kernel and fails the row-\(z\) extension test, so the entire cropped kernel belongs to grade four. The fourth pure dimension on this crop is at most two: it was already two in the first tuple, and at least the pure canonical line is lost in the second, where it was three. The same paid left row and scalar density transfer unchanged because (17) puts its support strictly before \(z\). Applying the fourth pure space test on the crop contradicts \(\kappa-1\ge2\).

Thus the tuple \((8,\kappa,t-3)\) is impossible. In the other tuple the canonical vector is nonpure in \(E_6^P\), and (18)–(19) keep it outside \(E_5^P\). In particular \(\nu_5=\kappa-1\). The odd cut \((5,6)\) and nonplateau give \(r_5+8-\kappa\le r_7\le r_8-1=20-2\kappa\). Since \(r_5\ge9\) by the anchored degree-five split and pure growth, this requires \(\kappa=3,t=18\). The reverse-plateau argument below excludes this remaining instance of the first tuple.

### A reverse plateau excludes a full eighth commutator image

In the same normalized chart, a full eighth commutator image gives
the following rank inequality:
\begin{equation}
  r_8-r_6+\nu_6=6,\quad \nu_3\ge2
  \qquad\Longrightarrow\qquad r_8+\nu_3\le t-2.
\end{equation}
The argument needs no terminal coordinate mark or count of later clocks.

#### Scalar advance span

If an anchored scalar profile \(g\) has lowest exponent \(a\) and
degree \(b_*\le3\), its descendants under at most four advances
\(x,J\) span \(x^a,\ldots,x^{b_*+4}\), where \(J\) integrates from zero.
The two-step models \(x^2g,xJg,J(xg)\) multiply the coefficient at
exponent \(i\) by \(1,1/(i+1),1/(i+2)\) and shift it to \(i+2\).
These columns are independent on up to three distinct exponents by
clearing denominators and using the quadratic Vandermonde. In
particular they isolate \(x^{a+2},x^{b_*+2}\). Up to two clock
advances cover the intervening powers and those through \(b_*+4\),
since \(b_*-a\le2\); back-substitution in \(xg,g\) gives \(x^{a+1},x^a\).

#### Moving the left row before the right pivot

Because \(\nu_3\ge2\) and \(\mathbf1\in\ker L\), choose a nonzero
\(\mathbf u\in E_3^P\cap\ker L\) with \(u_1=0\) whose first nonzero
position \(k\) is as late as possible. Its scalar profile \(g\) is
nonzero by the cubic debut, and anchored. At position \(k\),
\((L\mathbf u)_k=0\) gives \(a_{kk}=0\). The whole grade-three
kernel restricts injectively through \(k\): a nonzero vector in
the restriction kernel would be anchored and start later.
Thus the left kernel of this crop has at least \(\nu_3\)
independent rows. Extend them by zero to the full prefix.
Whenever that prefix's left kernel kills \(F_6^P\), the rooted
square from (18) forces the \(k\)-entry of each row to vanish,
since \(A(g'(C)\mathbf u)\) vanishes through \(k\). Excluding the
origin line gives \(\nu_3-1\) independent rows modulo
\(\mathbb R\mathbf e_1\), all ending strictly before \(k\).

#### Annihilators through grade eight

Let \(Y=I-C,\ N=A^{\mathsf T}\), and \(\mathbf w=Y\mathbf b\).
Write \(M_i\coloneqq\operatorname{Ann}E_{13-i}^P\).
The dimensions give
\[
 M_5\oplus\{p(C)\mathbf w:\deg p\le4\}\oplus\mathbb R\mathbf e_1
             =\operatorname{Ann}F_8^P=\operatorname{Ann}LE_6^P .
\]
The rows on the left annihilate \(F_8^P\) by \(8+4=12\) and the zero
origin. The \(xp\) test and then the constant test prove directness.
Their dimension \(t-r_8+6\) equals the codimension of \(LE_6^P\),
which lies in \(F_8^P\), by the assumed rank equality.

Here the left kernel kills \(F_8^P=LE_6^P\), hence also \(F_6^P\).
Use the preceding vector \(\mathbf u\) and any of its left rows.
Decompose \(\boldsymbol\lambda=p(C)\mathbf w+\sigma\mathbf e_1+
\boldsymbol\zeta\) by the displayed direct sum. It vanishes on
all actual descendants of \(\mathbf u\) supported from \(k\) on.
The [scalar advance span](#scalar-advance-span) realizes \(x^a p(x)\)
with at most four advances. These descendants have grade at most
seven, so \(\boldsymbol\zeta\) kills them; the origin term vanishes.
The \(\mathbf w\) term gives \(\int_0^1 x^a(1-x)p^2=0\), paid through
grade eleven. Thus \(p=0\). The map
\(\boldsymbol\lambda\mapsto\boldsymbol\zeta\) has only the origin
line as its kernel; this puts at least \(\nu_3-1\) independent rows
of \(M_5\) strictly before \(k\).

#### Use the reverse flag on the remaining rows

Restrict \(M_3\subseteq M_4\subseteq M_5\) to rows \(k,\ldots,t\).
The first space has a nonzero restriction since
\(\mathbf d=D_3\in M_3\) has \(d_t\ne0\). If \(r_8+\nu_3\ge t-1\), the last has restricted dimension at most
\(t-r_8-(\nu_3-1)\le2\). Two consecutive spaces therefore coincide. Restricted \(Y,N\) preserve this common space
because they commute with suffix restriction and advance each
reverse grade by one. The space contains the restriction of
\(\mathbf d\).

Use the
[two-seed forcing lemma](../lean/RKCert/ReviewedNative/DIRKSeedReduction.lean#L25-L32)
with the actual suffix \(N,Y,b\) and the diagonal of the normalized transpose.
Its seeds \(2D_2=0,\ 3D_3=3d\) restrict unchanged since
\(Yb,Y^2b\) vanish after \(t\). The lemma puts \(w=Yb\), hence
\(g(C)w\), in this invariant space. The supported \(u\in E_3^P\)
must annihilate that row, but their paid pairing is
\(\int_0^1(1-x)g^2>0\) (grade \(3+\deg g+1\le7\)).
Here the [two-seed rank step](../lean/RKCert/ReviewedNative/TwoSeedRank.lean#L18-L27)
excludes \(g(C)w\); the
[word-order reverse proof](../lean/RKCert/ReviewedNative/ACWordReverseRank.lean#L18-L29)
excludes \(w\) itself by the constant read.

### Excluding the second 18-stage prefix rank tuple

In the normalized real terminal-one \(C(2)\) width-20 full rooted order-14 chart, the tuple
\[
                         t=18,\quad \kappa=3,\quad (r_4,\nu_4,r_8)=(7,2,15)
\]
is impossible by the reverse plateau, as follows.

The preceding pullback gives a nonpure canonical last-zero vector \(\mathbf v\in E_6^P\setminus E_5^P\), so \(\nu_5=2\). The anchored cut \((5,6)\) gives \(r_7\ge r_5+5\). The prefix ranks cannot plateau through grade ten: an invariant annihilator at such a plateau would contain both normalized reverse seeds \(D_2=0,D_3\) and hence \(\mathbf w\), by the [two-seed lemma](../lean/RKCert/ReviewedNative/DIRKSeedReduction.lean#L125-L154), contrary to the constant pairing. Here \(Y=I-C,\ N=A^{\mathsf T}\), and \(D_k=NY^{k-1}\mathbf b-Y^k\mathbf b/k\). Hence \(r_7\le14\), while the six anchored clock columns and strict pure growth give \(r_5\ge9\). It follows that \(r_5=9,\ r_7=14\); also \(\nu_3=2\) since \(LE_3^P\subseteq F_5^P\) has ambient dimension three. The even cuts already gave \(r_6=12,\nu_6=3\), so
\(r_6-\nu_6=9=t-9\). Thus \(r_8-r_6+\nu_6=6\) but \(r_8+\nu_3=17>t-2\).

### The boundary moments

Choose the grade-ten row \(\boldsymbol\ell\) from (15), with scalar density \((1-x)p(x)\) after removing the origin evaluation. Let \(z\) be the canonical pivot, \(a=c_z\), \(K=\ell_z v_z\), \(g=xG\ne0\) its scalar profile, \(\deg G\le5\), and let \(T=(1-x)^2R\) be as in (16). Put
\begin{equation}
 M(Q)\coloneqq\int_0^1x(1-x)G(x)Q(x)\,dx,\qquad
 U\coloneqq(1-x)R,\qquad
 U_i\coloneqq(J^*)^{i-1}T/(1-x)\quad (i=2,3),
\end{equation}
where \(J^*\) integrates from \(x\) to 1, and put \(U_1=U\).
For \(i=1,2,3\) the true profile \(A^i(f(C)\mathbf v)\) vanishes
through \(z\). Its grade is at most \(6+i+\deg f\), so
\begin{equation}
   M(U_i f)=0\quad(\deg f\le4-i),\qquad
   M(pq)=Kq(a)\quad(\deg q\le4).                                    \tag{20}
\end{equation}
The pooled weights \(w_jv_j\) realize \(M\) through degree six by
the order-fourteen budget \(6+1+6=13\). They are nonzero by
\(M(G)>0\), with no mass at clock \(1\).

If there were at most four distinct live labels, interpolation in
the \(i=1\) tests would make every live label a root of \(R\), so
there would be at most two. The \(i=2,3\) tests would then force
\(U_2(\xi)=U_3(\xi)=0\) at any such label \(\xi\).
Write \(R(x)=(x-\xi)H(x)\), with \(\deg H\le1\). These two
primitives make the integrals of \((1-x)^2(x-\xi)H(x)\) from
\(\xi\) to \(1\) vanish against \(1,x-\xi\). Testing against
\(H\) instead gives a strictly positive integral, also when
\(\xi>1\) since both the orientation and \(x-\xi\) change sign.
This is a contradiction.

Hence there are at least five live labels from \(z\) onward.
If there are exactly five and \(a\) is one of them, interpolation
in the \(pq\) test makes \(p\) vanish at the other four,
impossible. Thus at least five distinct weighted-live labels
occur strictly after \(z\). This argument replaces the earlier
[case split on the boundary moments](https://github.com/dzhang314/RKResearch/blob/7ef15ac54fa280942880bd7dec58fa63ff01f500/ai-generated/research/DIRK-LINEAR-WORD-BOUND.md#the-boundary-moments).

<a id="five-tail-evaluations-and-two-supported-annihilators"></a>

#### Five tail clocks determine the adjoint

Suppose the codimensions of \(E_9^P,E_{10}^P\) on the prefix are
\(2,1\), respectively. Use the five weighted-live clocks from
(20) to determine the left row's first adjoint.

Put \(P(y)=p(1-y)\) and \(\mathbf d=D_3\). As \(d_t\ne0\) and \(D_3\)
annihilates \(E_{10}^P\), write
\(\boldsymbol\ell=P(Y)\mathbf w-\gamma\mathbf d\).
On the tail, \(\gamma d_i=P(y_i)w_i\). Thus \(\gamma\ne0\) and
\(\mathbf d\) is nonzero at at least three distinct clocks. In particular
\(\mathbf d,Y\mathbf d\) span \(\operatorname{Ann}E_9^P\);
\(D_4,N\mathbf d\) are both affine multiples of \(\mathbf d\) because
they also annihilate \(E_9^P\). From \(D_2=0\) and the two higher
reverse rows we have
\[
 N\boldsymbol\ell=Y\widetilde P(Y)\mathbf w-\gamma V(Y)\mathbf d,
 \qquad
 \widetilde P(y)=\sum_{i=0}^2 P_i y^i/(i+2),\qquad \deg V\le1 ,
\]
where \(P_i\) are the coefficients of \(P\). Since \(N\boldsymbol\ell\)
vanishes on the tail, \(y\widetilde P(y)=V(y)P(y)\) at five distinct
weighted-live clocks. Both sides have degree at most three, so this
is an identity. Comparing vanishing orders at zero and then
coefficients makes \(V\) a multiple of \(y\) and \(P\) a monomial.
Scale \(P(y)=y^m\). We obtain \(N\boldsymbol\ell=Y\boldsymbol\ell/(m+2)\)
on the whole prefix. Also \(d_i\ne0\) at all five live clocks because
\(w_i\ne0\) implies \(y_i\ne0\).

Set \(\boldsymbol\mu=Y\boldsymbol\ell\), supported through \(z\).
It pays the density \((1-x)^B\) through grade nine, \(B=m+2\).
The adjoint and \(L^{\mathsf T}\boldsymbol\ell=0\) give
\(N\boldsymbol\mu=Y\boldsymbol\mu/(B+1)\).

The [earlier 12-row crop proof](https://github.com/dzhang314/RKResearch/blob/94236861b3dd405b0383abc7cf68480ca787261d/ai-generated/research/DIRK-LINEAR-WORD-BOUND.md#repeat-the-support-test-on-the-12-row-crop)
used these adjoints for the 18-row tuple. The reverse plateau above
now handles that tuple without them.

<a id="the-remaining-equality-tuple-requires-a-zero-jordan-chain"></a>

### Two terminal rows exclude the remaining equality tuple

Keep the normalized real terminal-one \(C(2)\) width-20 hypotheses. The
only remaining tuple at \(t+2\kappa=24\) has
\((t,\kappa,r_4,\nu_4,r_8)=(18,3,7,3,14)\). Use \(E_j,F_j\) for
the full rooted and pure spaces, with grades equal to tree order minus
one, and superscript \(P\) for their restrictions to the leading
prefix. A pure vector has a zero scalar profile in some formal
representative. The ordinary order conditions pair products through
total stage grade thirteen.

**Two-row tail test.** More generally, at rooted order \(2d+2\), suppose the first row is zero and the last two clocks are both \(1\), with both ordinary weights nonzero. If restriction to the preceding prefix loses a direction of \(E_d\), then
\[
                    \dim E_{d+1}^P=\dim F_{d+1}^P+d+2.             \tag{*}
\]
Indeed, let \(0\ne f=p(C)\mathbf1+f_0\in E_d\) be supported on those two rows. Testing with \((I-C)p(C)\mathbf b\) gives \(0=\int_0^1(1-x)p(x)^2\,dx\), at grade \(d+d+1=2d+1\). Thus \(f\in F_d\). The scalar read gives \(b_{s-1}f_{s-1}+b_s f_s=0\); both products are nonzero. For every \(v\in E_{d+1}\) the pure product \(f\odot v\) is paid at grade \(d+(d+1)=2d+1\), so the same equality with the two multipliers \(v_{s-1},v_s\) forces \(v_{s-1}=v_s\). In both \(E_{d+1}\) and \(F_{d+1}\), the kernel of restriction is therefore exactly \(\mathbb R f\). On the full tableau, the clock polynomials of degree at most \(d+1\) are independent modulo \(F_{d+1}\): if \(q(C)\mathbf1\in F_{d+1}\), the zero origin gives \(q=xQ\), and testing by \(Q(C)\mathbf b\), \(\deg Q\le d\), gives \(\int_0^1 xQ^2\,dx=0\). Hence \(\dim E_{d+1}-\dim F_{d+1}=d+2\), and subtracting one from both ranks proves (*). The equal profiles are only through grade \(d+1\); this argument does not identify or remove the two stages.

**Apply the test with \(d=6\).** The order-preserving normalization leaves all weights and clocks fixed and keeps the genuine rooted order conditions. If \(b_{19}=0\), the nineteenth coordinate of \(A^{\mathsf T}\mathbf b=(I-C)\mathbf b\) gives \(b_{20}a_{20,19}=0\). No other retained row uses row 19 by lower triangularity. Deleting row and column 19 leaves the other entries of every rooted stage vector unchanged, by induction on the tree, and preserves \(C(2)\) and the elementary weights, since \(b_{19}=0\). This would be an ordinary real lower-triangular order-fourteen method of width 19, contrary to the [independent width-19 exclusion](dirk14-width-nineteen-original-complete-audit/README.md). Thus \(b_{19}\ne0\). By \(t=18\), both \(c_{19}\) and \(c_{20}\) equal 1.

The [full grade-six ingress](dirk14-width-twenty-original-terminal-rank-ingress/README.md#2-uniform-width-20-caps-and-terminal-alternatives) gives \(e_6=f_6+7\) and \(f_6\ge f_3+4\). Here \(f_3=1\) by \(C(2)\), so \(e_6\ge12\). The existing prefix equality computation gives \(r_5=9,\nu_5=3,r_6=11,r_7=13\): the odd cut gives \(r_7\ge r_5+4\) against \(r_7\le r_8-1=13\), and the even cuts give \(r_6\ge 7+r_4-\nu_4=11\) and \(r_8\ge6+r_6-\nu_6=r_6+3\). Thus a nonzero direction of \(E_6\) is supported on those last two rows. Applying (*) gives \(\dim F_7^P=r_7-8=5\). But \(L E_5^P\subseteq F_7^P\) has dimension \(r_5-\nu_5=6\): the two-grade identity is \(xJ-Jx-J^2=0\) on scalar profiles. This is the contradiction.

This uses the full ordinary grade-\((6,7)\) product and full anchored grade-seven separation, not just low ranks or the zero-chain identities. Together with the already excluded other two equality tuples, it gives \(t+2\kappa\ge25\) in the normalized real terminal-one \(C(2)\), width-20 branch with \(\kappa\ge3\); if \(\kappa=3\) then \(t=19\). It does not claim that every width-20 tableau is in that branch.

The [earlier degree-eight and zero-chain analysis](https://github.com/dzhang314/RKResearch/blob/65c55a9785c912eb0b2645a9da6dcf1170784036/ai-generated/research/DIRK-LINEAR-WORD-BOUND.md#the-remaining-equality-tuple-requires-a-zero-jordan-chain) is preserved at its original revision; this exit does not need it.

<a id="the-high-grade-six-rank-is-impossible-at-t19-kappa3"></a>

### A second support cut at \(t=19,\ \kappa=3\)

Keep the normalized real terminal-one \(C(2)\) width-20 hypotheses
with \(t=19,\kappa=3\). We prove
\[
                 r_8=15,\qquad r_6=12,\qquad \nu_6=3,\qquad \nu_3\le2.
\]
The terminal coordinate vector is not in \(E_6\): if its degree-six scalar profile is \(p\), the
\((1-x)p(x)\) test gives \(\int_0^1(1-x)p(x)^2\,dx=0\) through
grade thirteen, making the vector pure, contrary to \(b_{20}\ne0\).
Thus \(r_6=e_6\ge12\) and \(r_5=6+f_5\).
Suppose first that \(r_8=16\).

Formula (15) pays the grade-ten left density since \(\nu_8\le3\).
The crop consequence of (18)–(19) gives \(f_5\ge3\), and if
\(f_5=3\) it forces \(\nu_5\le2\). If \(f_5\ge4\) we have
\(\nu_5\le3\) in any event. Thus \(LE_5^P\subseteq F_7^P\) has
dimension \(r_5-\nu_5\ge7\), so \(f_7\ge7\). Ordinary anchored
separation gives \(e_7=f_7+8\ge15\). The
[terminal rank cap and mark](dirk14-width-twenty-terminal-one-cubic-normalization/README.md#2-the-minimal-cubic-obstruction-pays-one-more-terminal-rank)
give \(e_7=15\) and put the terminal axis in \(E_7\). Therefore
\(r_7=14\) and \(\dim F_7^P=7\) (the terminal axis is not pure).
The mark gives \(e_8=17\), and three strict gains force
\(e_9=18,e_{10}=19,e_{11}=20\). In particular \(r_9=17,r_{10}=18\).
The same inclusion now gives the upper bound \(f_5\le1+\nu_5\le4\).

If \(\nu_6\le2\), the even cut \(r_8\ge r_6+6-\nu_6\) and
\(r_6\ge12\) force \(\nu_6=2,r_6=12\). Then \(f_5=3\) by
the bound above. Since \(LE_3^P\subseteq F_5^P\) and \(r_3=5\),
we have \(\nu_3\ge2\), so the reverse plateau with
\(r_6-\nu_6=10\) gives \(18\le r_8+\nu_3\le t-2=17\).
Thus \(\nu_6=3\).

Let \(\mathbf v\) be the canonical last-zero vector, in \(E_6^P\)
since \(\nu_6=3\). If \(f_5=3\), the crop consequence of
(18)–(19) keeps \(\mathbf v\) out of \(E_5^P\), so \(\nu_5=2\).
If \(f_5=4\), then \(\nu_5=3\) and that same test makes \(\mathbf v\)
pure in \(F_5^P\). In both cases \(LE_5^P=F_7^P\).
If \(\mathbf v\) were pure, write \(\mathbf v=L\mathbf u\) for
\(\mathbf u\in E_5^P\). Formula (17) transfers the left row to the
strict predecessor of \(z\), whose nullity stays three.
Two independent grade-five kernel directions restrict from the
prefix; the restriction of \(\mathbf u\) supplies a third because it
fails the row-\(z\) extension test. The predecessor fifth pure rank
is at most three, losing \(\mathbf v\) if it was four. The whole
cropped kernel would now lie in \(E_5\), contradicting the crop
consequence.

Thus \(\mathbf v\) is nonpure and \(f_5=3,\ \nu_5=2\). Since
\(LE_3^P\subseteq F_5^P\) and \(r_3=5\), also \(\nu_3=2\).
The even cut leaves \(r_6=12\) or \(13\). In the latter case
\(r_6-\nu_6=10\), and the same plateau inequality is impossible.
It remains to rule out \(r_6=12,\nu_6=3\).

The [boundary moments](#the-boundary-moments) supply five distinct
weighted-live clocks strictly after \(z\). The [same adjoint
argument](#five-tail-clocks-determine-the-adjoint) then
gives \(N\boldsymbol\ell=Y\boldsymbol\ell/(m+2)\) and
\(N\boldsymbol\mu=Y\boldsymbol\mu/(B+1)\), \(B=m+2\),
with \(d\ne0\) at those five clocks. The contradiction now uses
\(\operatorname{Ann}E_7^P\).

#### Second cut: a left-kernel row would annihilate every scalar power through seven

The row \(\boldsymbol\mu\) is supported through \(z\).
At its last live index \(j\le z\), \(y_j\ne0\) and \(a_{jj}=y_j/(B+1)\ne0\).
Hence \(j<z\), since \(a_{zz}=0\). The first weighted seed
\[
          h_1=(B+2)NY\mu-Y^2\mu
\]
kills \(E_7^P\) by the grade-nine payment and has last nonzero entry \(y_j^2\mu_j/(B+1)\) at \(j\). Since \(d,Yd,Y^2d,Y^3d\) kill \(E_7^P\) and are independent even strictly after \(z\), the true codimension five gives
\[
              \operatorname{Ann}E_7^P=d\,\mathcal P_3(Y)\oplus\mathbb R h_1 .
\]

The full left kernel kills \(F_7^P=LE_5^P\), hence also \(F_6^P\).
The [supported pair argument](#moving-the-left-row-before-the-right-pivot)
gives a grade-three \(\mathbf u\) with nonzero scalar profile \(g\)
starting at \(k\), and a left row \(\boldsymbol\lambda\) independent
of \(\mathbf e_1\) ending strictly before \(k\). Testing
\(g(C)\mathbf u\) with \(\boldsymbol\mu\) gives
\(\int_0^1(1-x)^Bg^2>0\) at grade at most six, hence \(k\le j\).

With \(J\) denoting integration from zero, define
\begin{equation}
             M(f)\coloneqq\boldsymbol\lambda^{\mathsf T}\!f(C)\mathbf1 .
\end{equation}
By support, \(M\) kills all scalar descendants of \(g\) obtained using at most four advances \(x,J\): the true advances of \(u\) vanish before \(k\) and the pure errors are killed through grade seven. If \(a\) and \(b_*\) are the lowest and highest exponents of \(g\), then \(1\le a\le b_*\le3\). The [scalar advance span](#scalar-advance-span) gives
\(M(x^a)=\cdots=M(x^{a+4})=0\).

Two further genuine scalar readings fill the missing powers:

* Let \(\chi\) be the nonzero scalar model of \(v\in E_6^P\). Since \(\mathbf v\) starts at \(z>j\ge k\), it vanishes on the
  supports of \(\boldsymbol\lambda\) and \(\boldsymbol\mu\).
  Thus \(M(\chi)=M(x\chi)=0\) by purity through grade seven. Also \(\int_0^1(1-x)^B\chi(x)q(x)\,dx=0\) for \(\deg q\le3\) by the grade-nine \(\mu\)-payment and support. The exponent spread of \(\chi\) is at least four: otherwise remove its lowest power of \(x\) and test with the remaining polynomial to obtain a positive integral. As it is anchored and has degree at most six, the only endpoint exponent pairs are \((1,5),(1,6),(2,6)\).
* Let \(H\) be a scalar model of the actual terminal axis \(\mathbf e_{20}\in E_7\). Then \(M(H)=0\) by restriction and purity. Its ordinary integral is \(b_{20}\ne0\), and \(H(0)=0\) by the zero origin. Testing the terminal axis with \(b(1-c)q(c)\) gives \(\int_0^1(1-x)H(x)q(x)\,dx=0\) for \(\deg q\le5\) at grade \(7+1+5=13\). The same spread argument forces its lowest and highest exponents to be precisely 1 and 7. No value of its pure part at the terminal is presumed.

If \(a=1\), use \(\chi\) or \(x\chi\) to obtain the sixth moment, then \(H\) for the seventh. If \(a=3\), use \(\chi\) or \(x\chi\) to obtain the second, then \(H\) for the first. If \(a=2\), use \(\chi\) for the first when its lowest exponent is one, otherwise \(x\chi\) for the seventh; \(H\) gives the other one. Hence all seven positive moments vanish.

Consequently \(\lambda-M(1)\mathbf e_1\) is a nonzero member of \(\operatorname{Ann}E_7^P\), since \(\lambda\) also kills \(F_7^P\) and the literal zero origin reads just the constant term. It stops strictly before \(k\le j\). Independence after \(z\) removes its entire \(d\,\mathcal P_3(Y)\) part, while the nonzero \(j\)-entry removes its \(h_1\) part. This excludes the final case at \(r_8=16\). The reverse upper bound
\(r_8\le t-3=16\), the even cut and \(r_6\ge12,\nu_6\le3\)
now force \(r_8=15,r_6=12,\nu_6=3\). The plateau inequality
then gives \(\nu_3\le2\) since \(r_8-r_6+\nu_6=6\). This is a written
restriction on the normalized real terminal-one \(C(2)\) chart,
not an unrestricted width-20 exclusion.

### The remaining nullity-three profile

The [localized reverse cubic proof](DIRK14-TERMINAL-ONE-NULLITY.md)
excludes the remaining tuple. The earlier support cut places an
annihilator strictly before a grade-four onset; the same supported
polynomial pairing pays for at least five reverse directions after
that onset without a suffix quadrature assumption. The resulting
forward equality makes the early annihilator stay on a single clock.
This closes \(\kappa=3\) in the real terminal-one \(C(2)\) chart,
not the unrestricted DIRK14 stage gap.
