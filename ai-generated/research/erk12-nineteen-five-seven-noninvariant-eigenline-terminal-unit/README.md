# An actual inert unit moves every terminal-in-support ERK12 first eigenline outside its support

**Result.** In a strict real width-nineteen ordinary rooted
order-twelve tableau with \(f_5=5,\ f_6=7\), suppose
\(\ell=bA-b(I-C)\ne0\) is supported at one numerical clock,
true \(L_2\) is clock-noninvariant, and the original terminal
belongs to \(D=\operatorname{supp}\ell\). Then there is a
**literal original living unit stage** whose whole original
outgoing column is zero. Moving this physical row to the end
gives the same order and ranks but with terminal outside \(D\).
Together with the
[outside-terminal proof](../erk12-nineteen-five-seven-noninvariant-eigenline-outside-terminal/README.md),
this reduces *all* nonaligned single-label noninvariant
\((5,7)\) cases to the four-coordinate one-spill \(f_4=3\)
mixed grade-\((5,6)\) phase. That phase is not ruled out,
including when reached by this stage move. The unrestricted
real interval remains **19–21**.

The proof uses genuine ordinary and density \(1-X\) outputs
on a strict rank-one comparison, not ordinary weighted
reversal or an invariant true \(L_2\). A second genuine
two-measure test removes the only nonliteral unit option.

## 1. One omitted terminal, and exact grades on the strict comparison

Use true grade rooted size minus one, original numerical,
pure and backward spaces \(E_j,F_j,L_j\), \(C=\mathrm{diag}(c)\),
\(Y=I-C\), and ordinary row \(b\). Since ordinary order twelve
is impossible at real width eighteen, \(b_{19}\ne0\).
Thus \(\ell_{19}=-b_{19}Y_{19}\ne0\); the common \(D\)-clock
is nonunit. Write
\[
                 \lambda=b_{19}/\ell_{19},\qquad
                 \pi=(\hbox{retained physical indices }1,\ldots,18).
\]
Let \(S\) be the earlier same-clock reconstruction of \(\ker\ell\)
from §1 of the outside-terminal proof, now omitting just 19.
It preserves the constant and commutes with the actual clocks.
In particular for every row \(R\),
\(RS\pi=R-(R_{19}/\ell_{19})\ell\).
The strict width-eighteen tableau and its two outputs are
\[
                  \bar A=\pi AS,\qquad \bar b=bS,\qquad
                  \bar\beta=bAS=bYS=\bar b\,\bar Y.
\]
Its actual rooted vectors through grade ten (in fact through
grade eleven) are precisely the original retained profiles:
the child in every advance through those grades has grade
at most ten and is reconstructed exactly. Hence on this strict
tableau \(\bar b\) is exact through grade ten for density 1,
and \(\bar\beta\) through grade ten for density \(1-X\).
The latter payment is one actual outer extension in original
order twelve. We do not assert \(\bar b\bar A=\bar\beta\).
All original scalar moments \(\bar b\bar C^j\mathbf1=b C^j\mathbf1\)
through degree eleven also hold because \(S\) copies the constant
and commutes with \(C\).

Each \(\pi E_j\) through grade ten retains its exact original
rank (the inverse there is \(S\)). By the outside-terminal
adjoint ingress the true \(L_2,\ldots,L_5\) are noninvariant
of ranks \(2,\ldots,5\), with
\(L_j=\mathbb R\ell+\rho P_{j-2}(Y)\) for any genuine
\(\rho\in L_2\setminus\mathbb R\ell\).
Starting with \(E_6=\operatorname{Ann}(L_5)\), each noninvariant
annihilator makes the exact next \(C\)-spread grow by at least
one, filling the next genuine rank cap. Thus
\[
           E_j=\operatorname{Ann}(L_{11-j})\quad(6\le j\le10).
\]
The corresponding exact four projected annihilators through
grades \(6,7,8,9\) are \((\rho S)P_3,(\rho S)P_2,
(\rho S)P_1,\mathbb R(\rho S)\), respectively, with grade ten full.

If \(\ell A=0\), the insertion formula gives
\(\bar b\bar A=\bar\beta\). In particular \(\bar\beta_{18}=0\).
Since \((bA)_{19}=0\), the aggregation gives
\(\bar\beta_{18}=(bA)_{18}=b_{19}A_{19,18}\); so the
whole original column 18 is zero. If \(\bar b_{18}=0\),
truncating this strict comparison to the first seventeen
retains its genuinely weighted output through grade ten
and the equality \(\bar b\bar A=\bar\beta\).
Strictness would then make its literal last weight zero,
contradicting the
[weighted effective-order-eleven floor of seventeen](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md).
If \(\bar b_{18}\ne0\), the identity
\(\bar\beta=\bar b\bar Y\) makes physical 18 unit. Its
reconstruction is literal since \(D\) is nonunit, so
\(b_{18}=\bar b_{18}\ne0\), proving the result directly in
the zero-advance branch.

In the rest of the proof \(\rho=\ell A\ne0\). Strict
nilpotence prevents \(\ell A\) from being a nonzero multiple
of \(\ell\) (also the support of \(\ell A\) is strictly
before original 19), so this is a valid choice of \(\rho\).
Set \(d=-\lambda\rho S\ne0\). In reversed physical order use
\(N\) for the strict transpose of \(\bar A\), \(y=1-\bar c\);
in the displays a row is written as a column. Genuine
insertion and the actual \(L_j\)-grades give
\[
 \begin{array}{ll}
 N\bar b=\bar b y+d,&N(\bar b y)=\bar b y^2/2+p d,\\
 Nd=d L_1(y),&N(dy)=d L_2(y),
 \end{array}                                                     \tag{1}
\]
where \(p\) is constant and \(\deg L_i\le i\).
For the first identity insert \(b\), whose insertion change
is \(-\lambda\ell\); its advance corrects by
\(-\lambda\ell A\), and \(bA-bY\) aggregates to zero.
For the second identity insert \(bY\), whose genuine seed
is in \(L_2\), and whose insertion advance again is a
multiple of \(\rho\). For the two last identities insert
\(-\lambda\rho Y^k,\ k=0,1\). Its original advance is in
\(L_{k+3}\), and the insertion advance changes by a
multiple of \(\rho\), giving the displayed degree bounds.
All \(Y\)-insertions commute by same-clock reconstruction.
In particular the exact projected annihilators just described
are \(dP_3,dP_2,dP_1,d\), in order.

When \(\bar\beta_{18}\ne0\), physical 18 is already a
protected nonunit final position scored by both outputs.
If \(\bar\beta_{18}=0\), (1) makes \(d_{18}=0\) and the
literal calculation above still gives \(A_{19,18}=0\).
If \(\bar b_{18}\ne0\), the same literal living inert unit
argument finishes. Otherwise \(e_{18}\) has both
\(\bar b,d\) zero; \(S e_{18}\) is actual \(E_6\), anchored
and at one clock with ordinary read zero, hence actual
\(F_6\) by the six original ordinary moments. Also
\(A S e_{18}=0\): column 18 and column 19 are both zero.
In this case temporarily drop this one actual pure direction,
by keeping original compact positions 1–17. Both outputs,
(1), and the exact annihilator descend, since this last
coordinate is zero in both outputs and \(d\) and has no
outgoing tap. Original \(S e_{18}\) is recorded as an
original late pure kernel, not silently discarded. The
original weighted row on the strict order-eleven comparison
now reaches physical 17 by the weighted floor, and
\(\bar\beta=\bar b\bar Y\) protects that literal last position
for both outputs.

## 2. Two genuine measures on the last four physical positions

The following reasoning also applies after any of the
strict **linear** quotients in §3: the exact rooted word tests
on transported original grade-seven and grade-eight vectors
are preserved. Denote the current two rows by \(b_*,\beta_*\),
the corresponding strict matrix by \(A_*\), and the clock by
\(Y_*\). The protected final position has both \(b_*,\beta_*\)
nonzero with \(t=y_{\rm last}\ne0\). All original \(L_j\)-rows
and exact grade annihilators used below descend with the
same generator \(d\) and actual reflected clock.

Let \(v\) be genuine projected \(E_7\), supported on the
last four positions. There cannot be a nonzero third tap
\(b_*A_*^3v\). Otherwise the unique three-edge path is
nonzero, ending at the protected last coordinate; it is
therefore nonzero for \(\beta_*\) as well. Put \(v_j=A_*^j v\);
these columns have successive nonzero first reads and are a
causal basis on this suffix. Write \(y_j\) for their first
physical reflected clocks and \(\xi_j\) for the coefficient
of \(v_{j+1}\) in \(Y_*v_j\). For the output of density
\(Y^m\), \(m=0,1\), write \(\mu_i^{(m)}\) for its \(i\)-th
tap and \(a_m=\mu_2^{(m)}/\mu_3^{(m)}\).
The true one-clock word with \(2-j\) outer advances and
\(j\) inner advances gives
\[
                         \xi_j=m+3-j-y_j a_m,\qquad 0\le j\le2 .
\]
Indeed the scalar density of that word is \(m+3-j\)
times the density for \(A_*^3\); terms of higher index
after the clock vanish by the full strict suffix.
The grade is only \(7+3=10\) for both outputs.
Comparing the two \(m\)'s gives
\(y_j(a_1-a_0)=1\) for each \(j\), so the first three
physical clocks are equal. On each of the first two
successive two-position quotients the diagonal clock
is a scalar, hence \(\xi_0=\xi_1=0\). Their displayed
difference is 1, a contradiction.

The last four cannot all be \(d\)-active at distinct
clocks either. Here are the exact pivots, valid even
for interior zero \(b_*\). In strict reverse order the
first read is \(d=-b_* t\), and (1) at this row gives
\(p=t/2\) and \(L_1(t)=0\).
* If the affine leading term of \(L_1\) vanished then
  \(L_1=0\), and there is no first-to-second tap since
  the first \(d\)-read is nonzero. The first two marked
  equations then give \(d=-b_*y\) and \(p=y/2\) at
  both active distinct labels, impossible. This proof
  of the affine pivot **only needs the first two** to
  be \(d\)-active at distinct clocks.
* If the quadratic term of \(L_2\) vanished then
  \(N[d(y-t)]=d(L_2-tL_1)\) has a degree-at-most-one
  correction with two distinct first roots. Thus it
  vanishes identically and the second-to-third tap
  is zero (only the second of these donors is nonzero
  on the input). Through the first three reverse
  rows only the first donor can then appear. The
  equations \(Nd=-tNb_*\), \(N(b_*y)=tNb_*\) yield
  \[
        d(L_1+t)=-t b_* y,\qquad
        b_*y(y/2-t)+d(p-t)=0.
  \]
  Eliminating \(b_*y\) and dividing by the nonzero
  \(d\)-reads gives three distinct roots of the
  genuine quadratic
  \((L_1+t)(y/2-t)-t(p-t)\), impossible.

For four such clocks in forward physical order, let
\(\nu\) be their monic hull and use the suffix Newton
columns with entries
\[
             v_j(i)=\frac{\prod_{a<j}(y_i-y_a)}
                            {d_i\nu'(y_i)},\qquad 0\le j\le3.
\]
The columns start in actual projected \(E_{7+j}\)
by the exact \(dP_2,dP_1,d,0\) chain and the leading
coefficient interpolation identity. Strict support and
the next exact annihilator give \(A_*v_j=\alpha_j v_{j+1}\).
The two genuine reads of \(dY_*\) on \(A_*v_1\) and
\(d\) on \(A_*v_2\) give the leading coefficients of
\(L_2,L_1\), nonzero. If \(\alpha_0=0\), then all three
true \(b_*Y_*^k v_0\) for \(k=1,2,3\) vanish by the
paid \(A_*^k\) identities. On four distinct clocks
these are precisely the three Vandermonde conditions
that \(b_{*,i}y_i/d_i\) is constant, equal to \(-1\)
at the final physical slot. At the second reversed
row \(Nb_*=b_*y+d=0\) would then give no tap from
the only first donor, contradicting the affine pivot.
Thus all three shifts are nonzero, yielding the
forbidden third tap.

## 3. Genuine invariant late folds, and why not one can occur

At current width take the last four positions. Their subspace
\[
      M=\bigoplus_x\ker\bigl(b_*|_x,d|_x\bigr)
\]
uses the two separate pools on each of these actual numerical
clock fibres \(x\), not aggregate weights assumed nonzero.
On at most four active labels \(dP_3\) separates every
\(d\)-pool, so the entire late projected \(E_6\) is the sum of
the separate \(d\)-kernels. On any nonunit part of it, a nonzero
\(b_*\)-read would make \(b_*A_*^3v=b_*Y_*^3v/3!\ne0\).
Here the same complete-three-edge test as §2 applies
already to the lower true grade-six input: both words are
paid through grade nine. Thus on every nonunit suffix
fibre \(b_*\) is proportional to the local \(d\)-row.

Any single-clock component of \(M\) lifts through current
retained representatives and \(S\) to original \(E_6\),
because it kills the exact old \(dP_3\) and \(\ell\) tests.
It is anchored and ordinary-neutral, hence true \(F_6\)
by the original six ordinary moments. Suffix lifts are
after the origin throughout: original \(bC^j\mathbf1\)
moments through degree eleven are still carried on the
transported constant; at most five distinct nonzero scored
clocks would contradict the positive integral of \(X\)
times their squared hull of degree at most eleven.
Thus there are always at least six distinct nonzero scored
clocks, and no four-position suffix ever removes the original
origin. A transported constant can have a zero coordinate;
the proof only uses its exact moments, not that coordinate
being one.

Its original \(A\)-advance is actual \(F_7\), and on the
current strict rows has at most three possible successor
positions. The ordinary \(b_*P_2(C)\) moments and the true
\(dP_2\) tests at grade seven kill their separate pools
by Vandermonde. Hence the advance lies in the same \(M\).
The subspace is also invariant under the diagonal clock.
This proves actual old invariance of the cumulative pure
kernel: previous kernel directions were invariant, and
an original \(A\)-advance of a lifted grade-six vector
is in \(E_7\subset\ker\ell\), so its earlier-coordinate
restriction followed by \(S\) is exact. Thus its difference
from any current lift belongs precisely to the preceding
pure kernel, not to any further numerical alias.

When \(M\ne0\) quotient all of it clock by clock, choosing
the latest independent physical coefficient columns
\((b_{*,i},d_i)\). Every omitted coordinate projects only
to strictly later representatives at its own clock, and
the section keeps retained axes unchanged. Consequently
the new operator is strict: each target of an advance moves
only weakly later, never across its strict donor. Since \(M\)
is invariant, the projection intertwines \(A_*,C_*\), and
both paid output rows and \(dP_3\) factor through it. Their
words and the transported constant therefore hold on every
current image of original grade \(j\), with the same genuine
budget. Exact grade annihilators descend by the original
dimensions (or pullback), since the kernel is contained in
old \(E_6\). Formula (1) also descends by intertwining.
The protected last coordinate is always retained, as the
latest nonzero column of its fibre; its coefficient,
clock and both scores are unchanged. These are paid
linear comparisons, not an assertion of nonlinear rooted
order on the folded width.

After finitely many steps \(M=0\), with all representatives
still original physical indices. Offunit there is at most
one row of each suffix clock and it is \(d\)-active.
At unit there are at most two (the local coefficient rank
is at most two). If there is no late grade-six vector
at unit with \(b_*\)-read nonzero, then at unit also
\(b_*\) is proportional to \(d\), leaving at most one
active row. All four would be distinct active, excluded
by §2. Thus an original grade-six unit marker \(T\)
with \(bT\ne0\) lifts from the final suffix. Moreover the
entire late projected \(E_6\) is exactly the one local
unit-marker line: all other local kernels are zero
when \(M=0\). The ordinary and reflected moments of \(T\)
give the actual anchored model proportional to \(XD\) in
the published
[delayed comparison](../erk12-nineteen-five-pure-localized-spill/README.md),
where \(D=132X^5-330X^4+300X^3-120X^2+20X-1\) in that
formula (the polynomial, not the physical support set).

Write \(J\) for the cumulative kernel lifted to the
original tableau and \(a=\dim J\). Include the optional
initial pure at original 18 from §1. Every removed original
coordinate is at or after the earliest representative of
the final four-position suffix: removing any current
suffix coordinate makes the new earliest suffix position
move earlier. The independent kernel generators use only
their own and later original representative indices, plus
possibly original 19 via \(S\). Thus \(J\) and \(T\)
vanish on the **literal original physical prefix** of
length \(14-a\), since the other original omitted coordinate
19 is last. The entire original \(E_6\) kernel of that
prefix restriction is \(J+\mathbb R T\).
Local original \(E_6\) reads on each prefix fibre are
independent: a failure would give a localized row of
\(W\) supported before original 19, impossible because the
only localized line is \(\ell\) and \(\ell_{19}\ne0\).

In fact \(J\subset F_5\). Otherwise choose a localized
\(\eta\in J\setminus F_5\), possible by clock-invariance
of \(J\). In one-spill, it is outside the actual spread
\(F_5+CF_5\) since its localized part is in the true
grade-five invariant core \(U\). Every original
localized pure of \(F_6\) now lies in \(U+\mathbb R\eta\):
in the proved one-head decomposition the quotient head
cannot isolate one of its at least \(r+2\) effective
labels with degree at most \(r\).
So \(\dim(J\cap U)\ge a-1\).
In full spread choose an invariant complement \(U\) to
\(\eta\) in the maximal invariant \(V_6\subset F_6\).
Here \(J\subset V_6\) and \(\eta\in J\), so again
\(\dim(J\cap U)=a-1\). The genuine grade-five graph
lifts along \(\eta\) are precisely those of the
[full-spread invariant-complement proof](../erk12-nineteen-five-seven-full-spread-unit-inertia/README.md#1-exact-stable-complement-to-the-genuine-late-line).
They need not place all of \(U\) in \(F_5\).
In either actual decomposition the prefix rank
of the nominal core of dimension \(5-r\) is at
most \(5-r-(a-1)\), since the indicated intersection
is wholly late. Removing this rank and the true
origin anchor from the independent local \(E_6\)-reads
leaves at least
\[
                    (14-a)-(5-r-(a-1))-1=7+r
\]
effective original reveals. Both \(T,\eta\) vanish
on them. This exceeds the exact \(6+r\) guard of the
[one-spill](../erk12-nineteen-five-pure-localized-spill/README.md#1-the-late-comparison-with-one-independent-pure)
or full-spread graph gate. In the sole full-spread
\(r=5\) all-common branch, \(V_6=\mathbb R\eta=J\)
and its actual advance is zero by invariance and
strict nilpotence, paying the one possible later read.
All other needed inputs are actual old grade five
on the prefix, as in the cited graph proof. Thus no
new localized \(\eta\) exists.

Now \(T\notin E_5\), since its anchored hypothetical
degree-five model \(P=XQ\) and its actual zero
\(Y P_4\) moments would force
\(\int_0^1 X(1-X)Q^2=0\), contrary to \(bT\ne0\).
Since \(J\subset F_5\), the original prefix \(E_5\)
kernel is exactly \(J\). It is pure, so the literal
strict prefix has a genuine linear dense decoder
through rooted size six: its scalar model is
well-defined on all numerical values of that prefix,
and can be extended linearly. Its actual degree-five
pure rank equals \(5-a\), which by the
[dense quintic floor](../erk-dense-width/README.md)
is at least five. Hence \(a=0\).
This rules out **every** fold and the initial zero
score truncation. The nonzero-advance surviving
comparison is the original eighteen-coordinate
one with \(\bar\beta_{18}\ne0\), \(M=0\), and \(T\)
supported in its last four positions.

The actual advance of this marker is zero. It lies in
\(E_7\subset\ker\ell\), and is supported on at most three
of the current successors, by strictness. Its ordinary
moments through degree two vanish: its scalar model is
the primitive \(JF\) of the model \(F\) for \(T\), and
for \(0\le j\le2\)
\[
        b C^j A T=\int_0^1 X^j JF(X)\,dX
           =\int_0^1 \frac{1-X^{j+1}}{j+1}\,F(X)\,dX=0 .
\]
The final equality uses the original order payment for
\(T\) against this scalar factor, which vanishes at
unit on its support. These real Fubini tests cost
at most \(7+2=9\). The actual \(dP_2\) tests again
separate the at most three successor pools. Thus its
compact advance belongs to \(M=0\), and exact original
\(E_7\) reconstruction gives \(AT=0\), with no inference
from a merely truncated zero outgoing column.

## 4. The second paid word test makes the unit literal

If an original unit suffix coordinate has \(d=0\) and
contributes to a marker, it is itself a valid literal \(T\):
\(M=0\) implies it has nonzero ordinary score. Its lift
is literal since \(D\) is nonunit. The preceding inertia
calculation applies to it directly.

It remains to rule out a marker from two \(d\)-active unit
coordinates in the last four. In reverse order (1) gives
\(p=t/2\) at the protected first row. At a unit receiver
whose strict predecessors have no nonzero \(b_*\)-score
away from \(t\), one has \(N(b_*y)=tNb_*\) there, hence
\(p d=t d\). Since \(t\ne0\), this forces \(d=0\).
Therefore in the two-active-unit case there must be two
different scored clocks preceding the **first** of them.
They occupy the first two reverse slots and are distinct
nonunit \(t,x\); the units occupy slots three and four.
The second score is \(d\)-active because \(b_*\) is
proportional to \(d\) on each nonunit suffix fibre.

Now use the literal last **three** forward positions,
at clocks \(0,x,t\) in reflected coordinates. Their
\(d\)-barycentric \(v_0\) is actual \(E_8\) by the exact
\(dP_1\) tests. As before put \(v_1=Y_*v_0\) and
\(v_2=(Y_*-xI)v_1\); strict support and the true next
annihilators give \(A_*v_i=\alpha_i v_{i+1}\) for \(i=0,1\).
The read \(d A_*v_1\) gives the affine leading coefficient
of \(L_1\), which is nonzero by the **first two reverse
rows alone** (§2). If the first shift were zero, the true
ordinary tests \(b_*Y_*v_0\) and \(b_*Y_*^2 v_0\) vanish,
again making \(b_{*,i}y_i/d_i\) constant on the three
distinct clocks. It equals zero at unit but \(-1\) at
the protected terminal. Thus the two-edge path is complete
and nonzero for both measures. On its causal basis
\(v_0,A_*v_0,A_*^2v_0\), let \(\xi\) be the coefficient
of \(A_*v_0\) in \(Y_*v_0\). Its own first-coordinate
term is zero since its starting clock is zero. Hence
for either output the ratio of \(A_*Y_*v_0\) to
\(A_*^2v_0\) is exactly \(\xi\). Genuine density
\(Y^m\) word payment gives that ratio as \(m+2\).
Both are paid through grade \(8+2=10\), but \(m=0,1\)
give different numbers. This contradiction removes the
nonliteral possibility. No agreement of the two physical
unit Butcher profiles or nonlinear unit shear was assumed.

The original literal unit is living and inert. Move it
to the last physical position by simultaneous permutation:
its old column was never read, and its own old donors all
remain earlier. The actual ordinary order, true grades and
invariance statuses are unchanged. Its first residual
entry is zero, so the new terminal is outside the original
eigenline support. The outside-terminal phase theorem then
applies exactly. It still leaves the stated four-coordinate
one-spill \(f_4=3\) exception, not a new general floor.

[TerminalUnitCosts.lean](TerminalUnitCosts.lean) checks the
genuine order payments, the fixed reveal arithmetic, and the
literal two-unit ordinal guard on all four stock Lean releases.
The original tableau and scalar-model arguments are written.
