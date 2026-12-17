# Exclusion of the aligned proper nonlocal length-two case of ERK12

**Result.** There is no real strict 19-stage explicit RK tableau of ordinary
order twelve in the following case: \(b^{\mathsf T}A=b^{\mathsf T}(I-C)\);
the actual row spaces have ranks five and seven,
\(W=hP_3(C)+\mathbb R\sigma=\operatorname{Ann}(E_6)\) and
\(L_6=W+WC=\operatorname{Ann}(E_5+\mathbb RT)\) with no nonzero clock-local
row (\(T=e_{19}\)); the proper mixed inlet is the original physical
15/16 pair with \(h_{16}\ne0\), \(hv_0=0\), and \(\beta v_0\ne0\); and the
whole raw length-two space is \(F_5=U+wP_1(C)\), where \(U\) is a
three-dimensional clock-invariant core and the true spread
\(V=U+wP_2(C)\) has dimension six. The sixth terminal spill is the one
in the existing proper nonlocal reduction. Other branches of the
19-stage problem are not excluded by this theorem.

## Exhaust the possible counts

Let \(\ell\) count physical stages with nonzero output weight and put
\(\varepsilon=\mathbf1_{\{b_1=0\}}\). The last weight is nonzero by
deletion and the width-eighteen floor; alignment gives \(c_{19}=1\).
The [quadrature square argument](ERK12-SEVEN-HEAD-SHADOW.md#the-full-zero-first-weight-case-a-one-polynomial-lower-cutoff)
gives \(\ell\ge7\), and the
[upper census bound](ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#proper-nonlocal-length-two-maximal-anchored-census)
gives \(\ell+\varepsilon\le9\).

- **Nine anchored sites.** The
  [maximal census analysis](ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#proper-nonlocal-maximum-anchored-census-raw-literal-origin-transfer)
  excludes both values of \(\varepsilon\).
- **Eight anchored sites.** The [eight-site resolution](ERK12-SEVEN-HEAD-SHADOW.md#the-full-eight-site-census)
  excludes eight effective heads and both possible fourth reads with
  seven effective heads.
- **Seven anchored sites.** Here \(\ell=7\) and \(\varepsilon=0\).
  The [seven-live calculation](ERK12-SEVEN-LIVE-RELATIVE-FOURTH.md)
  gives the Lobatto grid, a wholly raw sixth space, and seven to nine
  effective head clocks. Eight and nine are already excluded by the
  genuine living-fourth argument and its two continuations. The
  raw-fourth veto and the last living-fourth continuation below
  handle seven effective heads.

The proof combines the chronological rank arguments with the linked
exact replays. It is not a Lean verification of this entire case and
does not change the unrestricted real interval of 19–20 stages.

## Seven weighted stages: the fourth retained read cannot be raw

**Scope.** Exact real strict aligned width-19 ordinary ERK12, proper
nonlocal length-two mixed inlet and seven physical living sites
including literal origin; their genuine grid is Lobatto, with the
live terminal at one. The whole \(F_5=U+wP_1(C)\) is raw, the true
rank-six spread is \(V=U+wP_2(C)\), and
\(F_6=V+\mathbb R\tau\) with \(\tau=F_0(C)\mathbf1-e_{19}\) and
\(F_0=XD_5\). Keep the actual relative first-four fits of the
nonlocal length-two bank. This is an arithmetic-free exclusion of
the **raw fourth** at seven lives. It does not invoke the
pointwise \(h\)-quiet sixth kernel bound or assume a living fourth.

### A raw fourth would detect the whole sixth space

The shared actual first-four scalar fits (before the old relative
proof invokes any sixth product or census) give the first three
seeded normalized raw head ratios \(x,-y,5(y-x)\) at \(x,y,1\)
in \(X=C/z\), \(x+y=1,\ xy=1/5,\ z\ne0\).
The proposed next raw shares the third clock \(z\). The two
clock-local retained read pairs \((\epsilon,\omega)\) are independent
by the genuine absence of a local \(L_6\) contrast. As in the
existing shadow construction, replace the fourth read by the
normalized causal combination of those two, with seed one and
head zero. Its diagonal coefficient at the fourth read is
nonzero (the third head is nonzero). Use exactly the audited
linear-only removal of the invariant \(U\) part after the
second head, so all remaining literal \(U\) axes in the
comparison precede that head. These operations transport true
profile spaces and \(A,C\) words, not rooted multiplication in a
new tableau. In particular they preserve the genuine
\(D=AC-CA+A^2:E_4\to F_6\), with \(D\) strictly lower triangular.

The shadow fibre has two distinct raw quotient directions.
At a true preterminal living clock its raw quotient would have
dimension at most one by no local \(L_6\) and the actual
\(E_5+\mathbb RT\) restriction. Thus this clock is neither zero
nor any proper \(D_5\)-root: each such clock is actually living
on the seven-node grid. A raw unit is allowed here and has
\(F_0(1)=1\). Therefore \(F_0(z)\ne0\). The scalar-only shadow
reads precisely \(F_0(z)\) on \(\tau\) because its support is
raw and precedes the terminal; it kills \(V\). The first three
distinct nonzero raw heads and the remaining early core detect
\(V\). Consequently the actual sixth space in the linear
comparison is detected through the relative fourth:
a kernel vector first loses its \(\tau\)-coefficient at the
shadow, and all its other coefficients at those earlier reads.
The next retained nonterminal read exists (in particular the
later original mixed proper inlet is retained). Its clock
cannot be \(z\): two actual raw quotient reads there already
use both directions, and a preterminal live is impossible.

### The same next tap is forced to vanish and to be nonzero

Use the two original true fourth probes used in the established
raw9 comparison, with \(\delta=y-x\ne0\):
\[
 q_f=X(X-1)(5X^2-5X+1)/5,\qquad
 q_g=X(10X^2-12X+3)/\delta,\qquad
 v_f=q_f+u_f,\quad v_g=q_g-w+u_g .
\]
Here scalar polynomials denote actual seeded scalar inputs, \(w\)
has the three normalized head ratios above, and true \(U\)
corrections clear all remaining earlier pivots. Both probes are
zero through the first three retained heads; \(v_f\) is also zero
at the shadow, while \(v_g\) reads \(1/\delta\) there (its seed
and head are one and zero). Thus both \(Dv_f\) and \(Dv_g\) vanish
through the shadow by strictness. They are genuine pure sixth
columns, hence both are zero in the comparison by the preceding
detection, without any assumption on the next head.

Let the next retained read have normalized numerical clock
\(d\ne1\) and actual pair \((\epsilon,\omega)\). The true fifth
fit of \(Av_f\) has head coefficient \(\delta(X-1)/50\).
It vanishes through the next read by strictness, and therefore
\[
                  \omega=\epsilon W_*(d),\qquad
                  W_*(X)=(10/\delta)X^2(X-1)(X-\tfrac12).
\]
The seed cannot be zero, since the head would then be zero and
this nonterminal read would give a nonzero local \(L_6\) row.
At \(0,x,y\) the pair would be proportional to the actual
earlier same-clock pair by this fit, also a nonzero local
\(L_6\) contrast. Both arguments pull back the actual comparison
rows (clock-local, annihilate \(U\), see scalar and head only);
the two rows in a claimed contrast are independent retained
coordinates of the invertible read change. Thus
\(\epsilon d q_f(d)\ne0\), including at a possible headless
half read. No receiving weight, distinct late heads, or
polynomial for the later head values was presumed.

The other true fifth fit, fixed at the earlier three heads,
has head coefficient \((1-X)/2\); hence at the same next read
\[
   (Av_g)_5/z
    =\epsilon Jq_g(d)-\omega(1-d)/2
    =\epsilon\,5d\,q_f(d)/\delta\ne0 .
\]
As \(v_g\) cleared through the retained third, its only donor is
the shadow. Since the chain after late-core omission is strict
and these two reads are adjacent, its genuine commutator read
is \((z-zd)A_{5,4}/\delta\), with no \(A^2\) contribution.
Vanishing of \(Dv_g\) forces that sole tap zero, a contradiction.
This argument is the same calibrated two-probe algebra as the
old real raw9 cut, but the nonzero shadow sixth marker here
makes the **second** commutator vanish instead of detecting a
new sixth kernel. No arithmetic was added.

In the exact seven-live chart the fourth relative read must
therefore be real living. Combine the independently reviewed
eight/nine-effective real-fourth exclusion and the separately
audited seven-effective real-fourth successor to close the
seven-living proper nonlocal length-two census, and only that
census.

## Seven weighted stages and seven effective heads: the living fourth read

**Scope.** Original real strict aligned width-19 ordinary ERK12 proper
nonlocal length-two chart, wholly raw \(F_5\), the actual 15/16 mixed
inlet, and seven physical living sites including literal origin.
There are exactly seven effective \(h w\) head pools. Assume the
fourth nonorigin retained read in the chronological \(U\)-projection
is a **real living read**. This note excludes that entire case; it
does not cover a raw fourth repeat or an arbitrary forward flag.
It is a scope transfer of the checked seven-live eighth/ninth-head
receivers, not a second full replay.

Use the ordinary seven-Lobatto grid, all \(F_6\) genuinely raw, the
linear-only removal of \(U\) axes after relative head two, the actual
three-head calibration at the genuine fourth living read \(z\), and
the retained census and true original 15–19 tail, exactly as in the
audited [repeated](ERK12-SEVEN-LIVE-RELATIVE-REPEAT.md) and [distinct](ERK12-SEVEN-LIVE-DISTINCT-ARM.md) seven-live arguments. At each clock the raw
quotient has dimension at most two, and at each preterminal living
clock at most one; these follow from no local \(L_6\) and the true
\(E_5+\mathbb RT\) restrictor. There are now two spare quotient
directions. The actual \(E_8\) relation still has nonzero scalar
\(A_2 F_0\), by dimension and seven effective pools, and so is
\[
                   A_2(X)\tau+B_4(X)w^\ast+u=0 .
\]
The normalization is \(X=C/z,\ F=F_0(zX)\). At any new raw
rank-two clock \(\ell\), the two raw read pairs modulo \(U\)
are independent, so the relation forces both factors \(X-\ell\)
in \(A_2,B_4\): the scalar there is \(F(\ell)\epsilon\),
and \(F(\ell)\ne0\) because such a fibre cannot be a genuine
preterminal Lobatto fibre. The same holds at numerical unit
(\(F=1\)); no weight is assigned to a raw shadow.

### A distinct fifth and sixth need only one additional deflation

All initial steps of the [distinct receiver](ERK12-SEVEN-LIVE-DISTINCT-ARM.md)
require no bound on the remaining spares: from the actual
compensated fourth and \(Dv_f\) one gets distinct seeded raw
reads with head values \(W_0\), including possibly one headless
half-clock \(h_*=\tfrac12\). The true seventh detector treats
every later read via its actual scalar/head pair. A raw zero
uses the prior numerical-zero comparison, or the checked
half-case \(T^\ast(0)\ne0\); at a nonzero raw the line detector
is proportional to \(X(X-1)^2(\epsilon W_0-\omega)\), which
cannot vanish without a prohibited proportional raw repeat.
At a real living seventh/eighth the true living scalar primitive
and the literal equal-case sole-donor cubic apply just as before.
Thus the seventh/eighth are raw. Their distinct case already
proves the same five-pool contradiction.

If they repeat, their rank-two label \(\ell\) is new relative to
the earlier raw labels: three such quotient directions on one
clock are impossible. When neither early raw is half, the
[arithmetic-free regular-front deflation](ERK12-SEVEN-LIVE-DISTINCT-ARM.md#deflation-at-a-new-rank-two-raw-clock) applies
without an effective-head count. With one earlier half ghost,
its nonzero seed, zero head and \(F(h_*)\ne0\) give
\(A_2(h_*)=0\) in the true relation. Together with \(X-\ell\)
this forces \(A_2=c(X-\ell)(X-h_*)\), \(c\ne0\);
\(\ell\ne h_*\) because that would require three raw reads.
Divide the true two coefficients by \(X-\ell\). The remaining
cubic \(B_3\) matches
\[
 \frac c\kappa\left[(X-h_*)T^\ast-X(X-1)^2/6\right]
\]
at the three old nonzero \(W_0\) reads by \(H=W_0T^\ast\), and
at the genuine raw head at \(1\), where both are zero. Four
distinct values make the cubics identical; no \(W_0\) value
or inverse is assumed at the half ghost. The true proper
inlet raw at \(a_f=(1-a)/z\) is not the repeat fibre and
gives \(B_3(a_f)=0\) since \(F(a_f)=0\) and its head is nonzero.
Thus \(H(a_f)-W_0(a_f)T^\ast(a_f)=0\), impossible at that
seventh distinct root. This eliminates the equal late pair,
even with the second spare available.

### A repeated early pair and one additional possible repeat

If the fifth and sixth are both raw at the same \(d\), use
the [checked repeated-pair proof](ERK12-SEVEN-LIVE-RELATIVE-REPEAT.md) through its actual \(H(d)=T^\ast(d)=0\)
pair. Half is impossible by the same five nonzero \(b_*\)
values, so one can use its true lower-triangular scalar-only
sixth combination with \(F(d)\ne0\). All old exact guards
for \(d\), the two front quadratics and the four remaining
proper roles are unchanged.

In the proof of the seventh detector, the sentence that a new
raw is automatically regular can now be replaced as follows.
At the next raw both true advances still vanish. If its seed
were zero, its head would be nonzero by no local \(L_6\), and
the true sixth zero would force \(T^\ast(X)=0\). But
\(T^\ast=(X-1)(X-d)K\) with \(K\ne0\): \(1\) has its sole raw
quotient direction at the old third raw, and \(d\) has already
spent both local raw directions. Thus the new seed is nonzero.
A raw zero is likewise impossible: the living-origin contrast
makes its head nonzero while \(H(0)=0,T^\ast(0)=dK\ne0\).
If it were at either earlier \(x,y\), the zero-advance ratio
\(H/T^\ast\) (with \(T^\ast\ne0\) there) would give the old
proportional head. Hence \(G_0=X(X-1)(X-d)Q\ne0\) and the
same actual kernel calculation after multiplying by the
nonzero seed uses the exact \(U_2,W_2\) coprimality.
This earns the real seventh detector and the nonzero \(r\)
read without assuming nonzero head. A living seventh is
excluded by the exact fixed proper \(Jp\) gate; the distinct
or equal living eighth is excluded by the same two earlier
fixed proper tests. Thus both late reads are raw. If distinct,
the old five-pool terminal comparison is unchanged.

If these two late raws repeat at \(\ell\), they provide the
second distinct rank-two raw fibre, necessarily away from
\(d,x,y,1\). The true coefficient factors at \(d,\ell\)
give \(A_2=c(X-d)(X-\ell)\), \(c\ne0\), and
\(B_4=(X-d)(X-\ell)B_2\), \(\deg B_2\le2\).
At the real earlier raws \(x,y,1\), the three actual equations
identify
\[
 B_2=-c(X-1)S_\ell(X),\qquad
 S_\ell(X)=25b_*+500\bar F(X-h_*),\quad
 \bar F+b_*(X-h_*)=F\bmod Q .
\]
Indeed at \(x,y\), the standard equal-front cardinal identity
\(W_0(X)(X-1)S_\ell(X)=F(X)\bmod Q\) is exactly the old
\(S_\ell\) fit with \(X-d\) canceled. At \(1\), \(F(1)=0\)
and the old raw head is nonzero. The actual proper raw inlet
now gives \(S_\ell(a_f)=0\), contradicting the following tiny
fixed-label guard. For the five actual proper roots of \(D_5\)
at the split prime 113, the four non-\(z\) values of
\(25b_*+500\bar F(c_{\rm pole}/z-h_*)\) are:
\[
\begin{array}{c|rrrr|r}
 z&\multicolumn{4}{c|}{c_{\rm pole}\text{ increasing, excluding }z}
     &\text{product}\\
7&50&57&64&73&71\\
21&77&1&109&38&48\\
57&1&62&69&17&67\\
93&57&30&9&74&46\\
107&53&52&1&63&60
\end{array}
\]
These are direct evaluations of the same old \(S_\ell\)
coefficients and the distinct proper grid; no algebraic \(d\)
or early/late retap has to be reduced for the new guard. All
other replay and arithmetic receipts are those of the checked
seven-live packet.

Thus both early dispositions are impossible for a genuine
relative fourth when \(n=7\). The numerical and causal chart
with a raw fourth shadow is expressly not touched.
### A different length-three case

For the full-fourth length-three case, the [stationary transpose argument](ERK12-LENGTH-THREE-STATIONARY-TRANSPOSE.md)
forces two literal core axes when both members of the mixed inlet are
active for the dual row. It does not exclude that different family.

For the full-spread-seven sibling, [exact linear countermodels](ERK12-FULL-SPREAD-MARKER-COUNTERMODELS.md)
show why terminal-marker division alone cannot replace the length-two
argument. The countermodels are not tableaux and do not satisfy the
actual stage-matrix conditions.

The [causal restrictions for the remaining cases](ERK12-PROPER-NONLOCAL-CAUSAL-FLOORS.md) describe the
first weighted rows in two narrower full-spread and length-three
configurations. They are not full case exclusions.
