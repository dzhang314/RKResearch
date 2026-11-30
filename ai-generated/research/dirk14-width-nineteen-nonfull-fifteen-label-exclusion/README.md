# Real DIRK14 width nineteen: four clean clocks are necessary, and fifteen quadratic labels are impossible

**Results.** In the original real non-full \(E_{11}\) width-19
ordinary DIRK order-14 staircase, a fourth-grade pure can be
visible to the true quadratic adjoint only if its clean contrast
has at least **four distinct nonzero-weight, \(d=0\) physical
clock labels**. This excludes the whole \(r_d=15\) branch after
the actual localized-core exclusion. The only remaining
quadratic-support counts are 13 or 14; at 14 the fourth must
be visible. At 13 the jointly silent fourth is constrained
to a precise separate four-clean, two-ghost configuration
below. No unrestricted stage bound changes.

Use the genuine
[nonterminal ingress](../dirk14-width-nineteen-nonfull-hidden-cubic/README.md)
with \(d=D_2\), original \(D_1=0\), true \(C(2)\), first
forward zero, \(F_6,F_7\) ranks 5,6, \(F_7=F_6+CF_6\), and
both noninvariant. The
[localized-pure theorem](../dirk14-width-nineteen-nonfull-localized-pure-core/README.md)
excludes a rank-three invariant forward core \(U\), so
\(1\le z=\dim U\le2\). In original clock \(C\), or in the
reflected coordinate \(Y=1-C\), the true reverse spaces are
\[
 M_j=\operatorname{Ann}E_{13-j}=dP_{j-2}\quad(2\le j\le6),
 \qquad dP_5\subset M_7,\quad \dim M_7=7.
\]
The quoted \(dP_k\) notation means coordinatewise multiplication
by actual clock evaluations. The non-full staircase has
\(13\le r_d\le15\) by the independent
[low](../dirk14-width-nineteen-nonfull-low-quadratic-support/README.md)
and [high](../dirk14-width-nineteen-nonfull-high-quadratic-cap/README.md)
support bounds. A *clean* row here means \(b_i\ne0,d_i=0\);
a true ghost axis belongs to
\(K=\{u:u_1=0,\ b u=d u=0\}\subset U\), in forward coordinates.
There is at least one actual such axis by joint cubic silence.

## 1. The fourth-grade contrast with three or fewer actual clean labels

For every \(f\in F_4\) the two true products are
\(df=dP_4(Y)\), \(bf=dL_2(Y)\), with the indicated degree
caps. Indeed \(d\) kills \(F_4 E_7\subset E_{11}\),
and the ordinary \(4+9=13\) tests put \(bf\) in \(M_4\).
Thus \(\theta=bP_4(Y)-dL_2(Y)\) is supported only on
actual clean rows; at any \(d\)-active row \(f=P_4(Y)\)
and the two terms cancel, also if \(b_i=0\).
The following argument needs only these degree caps and
that clean support, not the original grade of \(f\).

If the contrast uses at most two numerical labels,
mask by their monic hull \(S\) of degree at most two.
Then \(bSP_4=dSL_2\) pointwise. Test by \(SP_4\);
the ordinary square costs degree at most twelve,
the true \(d\) moments (through eleven) cost at most
ten, and real positivity forces \(P_4=0\).
If the contrast uses exactly three numerical labels,
use the monic cubic hull \(S\) and test every scalar
\(Q\in P_6\) instead, in the same pointwise equality.
The degrees are exactly \(3+4+6\le13\) ordinary and
\(3+2+6\le11\) signed. Thus \(SP_4\in P_7\) is orthogonal
to \(P_6\). If nonzero it is proportional to the fixed
shifted Legendre \(L_7\). The three clean labels are
three distinct roots, and \(P_4\) is its complementary
quartic, with no shared roots. In particular all
three labels are nonzero in reflected coordinates.
No seventh reverse grade is used: at the first actual
nonzero \(\theta\), with reflected clock \(a\), its
true grade-six commutator \(YN-NY-N^2\) is in \(M_6\)
and vanishes at that \(d\)-clean row. Its literal
entry is \(-N_{ii}^2\theta_i\), so the diagonal is
zero. The grade-five primitive discrepancy is also
in the \(d\)-band and zero there. Because the actual
input prefix and diagonal give \(N\theta=0\) there,
we obtain \(JP_4(a)=0\). The exact fixed Gauss
105-placement replay shows this is impossible for
every ordered possible first omitted root and
complementary quartic. Hence \(P_4=0\) in both cases.
If \(\theta\) is identically zero to start with,
the same squared test with \(S=1\) also forces \(P_4=0\).

When \(P_4=0\), we have \(df=bf=0\) pointwise
(the two original coefficient identities), so \(f\in K\).
This proves the claimed four-label requirement for a
visible \(F_4\). In particular at \(r_d=15\), at least
15 physical dirty rows and the already true ghost
leave at most three clean rows; hence \(F_4\subset K\).

## 2. A genuine \(d\)-supported seventh band forces fixed clean Radau atoms

If \(M_7\) is contained in the coordinate support of \(d\),
every actual clean \(e_i\) lies in \(E_6\). Here is the
literal clean-atom consequence, without any assumed
Radau scalar support for the rest of the tableau.

The actual scalar profile of \(e_i\) in \(E_6\) is
\(H_i(x)=b_i K_6(c_i,x)\), by the genuine \(P_6\)
pairings, where \(K_6\) is the ordinary integral
reproducing kernel. All \(F_6\) vanish at that clean
row (pair against \(e_i\), or use \(bF_6\subset M_6\)),
so \(F_7=F_6+CF_6\) vanish there too, and
\(H_i(c_i)=1\). If \(i\ne1\), the original first
forward stage is zero so \(H_i(0)=0\); thus its
clock is a root of \(K_6(0,x)\). That degree-six
polynomial is proportional to the orthogonal
degree-six polynomial for \(x\,dx\): by reproducing
it pairs to zero with \(xP_5\), and is nonzero by
\(K_6(0,0)>0\). Therefore the clean nodes are the
seven fixed left-Radau sites (the six roots together
with zero), with at most one actual row at each:
an \(H_i\) giving value one at its own row cannot
give value zero at a distinct row with the same clock.

The fixed Radau rule is exact through degree twelve,
by division by its degree-seven hull and the stated
orthogonality. Its weights are positive by degree-six
cardinal squares, and the kernel identity identifies
\(H_i\) as its cardinal at \(c_i\) (test against
all \(P_6\) on that rule). For each actual ordered
pair of clean rows,
\[
                             A_{ij}=(JH_j)(c_i)
\]
because \(Ae_j\) has genuine grade seven and its
true pure discrepancy vanishes at each clean row.
The referenced [fixed Radau exact check](../dirk13-real-seventeen-fourth-grade-ghosts/README.md)
and the independent check below show that all 42
integrated cardinal numerator values at a nonorigin
site are nonzero. Therefore no proper clean row can
precede another clean row, by triangularity. There
are at most two physical clean rows, and if two, one
is the true origin, preceding the other. This proof
uses no positivity assumption on original dirty weights.

## 3. The jointly silent fourth allows no configuration with fewer than four clean rows

Suppose \(F_4\subset K\). Since \(f_4\ge2\) and
\(K\subset U\) with \(\dim U\le2\), in fact
\(F_4=K=U\) is the rank-two literal invariant axis
space. Outgoing Hermite then forces \(f_5=4\);
the actual single-exit strip and \(CF_5\subset F_6\)
give \(F_5=U+wP_1(c)\), \(F_6=U+wP_2(c)\).
Subtract true ghost values from \(w\), so it vanishes
on every ghost and at the true forward first row.
We have \(bw=dR(c)\) with \(\deg R\le2\): first
both \(bw\) and \(b C^2w\) are in \(M_6=dP_4\),
and compare the two polynomial expressions
at \(r_d\ge13\) distinct labels, while the difference
degrees are at most six. Thus \(w=0\) on each
actual clean \(b\)-live row. Both \(dw,dCw\) are in
\(M_7\) by genuine grade five times \(E_6\) through
eleven, killed by \(d\).

If one of \(dw,dCw\) is outside \(dP_5\), it fills
the one extra dimension of \(M_7\) with a vector
supported on \(d\). Hence §2 applies. A nonzero
affine \(B\) gives \(d B(c)w=dP(c)\), \(\deg P\le5\),
because the two signed vectors are dependent modulo
\(dP_5\). If \(P=0\), \(w\) can live only at the
single possible root of \(B\) on dirty rows; it is
zero on all other rows by the true ghost cleaning,
zero first row and \(bw=dR\). Its actual head powers
could not be independent. Thus \(P\ne0\).
With two or fewer clean clocks use their hull \(S\),
obtaining \(bSP=dSBR\) everywhere. If fewer than two,
test by \(SP\): its square degree is at most twelve,
the \(d\) term at most ten; contradiction. If exactly
two, test every \(Q\in P_6\) (degrees \(2+5+6=13\)
and \(2+1+2+6=11\)). Then \(SP\) is a nonzero multiple
of \(L_7\), so both clean labels are proper Gauss
roots. This contradicts the necessary clean origin
in §2. Thus neither signed product can escape \(dP_5\).

If both products are in \(dP_5\), write \(dw=dP(c)\)
and compare with \(dCw\) at the at least thirteen
distinct dirty labels. The degree-six comparison
shows \(\deg P\le4\). On dirty rows \(w=P(c)\), so
\(bP-dR\) is a genuine grade-four contrast exactly
as in §1, now with \(w\) possibly true grade five:
\(\deg P\le4\), \(dR\in M_4\), and support entirely
clean. If the visible contrast uses at most three
clean labels §1 forces \(P=0\). But then \(w=0\)
on dirty rows, clean rows and all ghosts, a
contradiction. Hence at least four distinct clean
labels are required.

Consequently a jointly silent \(F_4\) requires
at least four physical clean rows, two distinct
true ghost axes, and the actual two products
\(dw,dCw\in dP_5\). At width 19 this excludes
every \(r_d\ge14\) in this silent branch.
When \(r_d=13\), the required \(13+4+2=19\) is
exact: all thirteen actual \(d\) rows have distinct
clocks, there are exactly four clean physical
rows at distinct labels and precisely two ghost
axes. The clean and dirty *sets of numerical
labels* are not assumed disjoint; only the
physical row types are. There is a quartic upper
cap for \(w\)'s actual dirty profile and an exact
quadratic cap for \(bw/d\), with both ordered
chronologies retained.

Combining §§1–3, the fifteen-label branch is
impossible. Any fourteen-label candidate necessarily
has a visible \(F_4\), hence exactly fourteen
singleton dirty rows, four distinct physical
clean atoms and one genuine ghost; since each
dirty label is singleton and \(bU=0\) pointwise,
a local \(U\) direction outside \(K\) would
contradict \(d\) killing it, so \(U=K\) has rank one.
The thirteen-label visible branch is not excluded
by this proof.

## Exact replay and Lean scope

~~~sh
python3 -B verify_inputs.py --repo /path/to/RKResearch
python3 -B replay.py
lean -j1 FifteenLabels.lean
sha256sum -c SHA256SUMS
~~~

For the Gauss test, take all 105 quartic/omitted-root
assignments. At 643 and 673 the seven distinct roots
of the fixed \(L_7\) form a split list and all integrated
quartic numerators are nonzero. The whole product is
symmetric in the seven fixed algebraic roots.
For the Radau test at 40849 the seven roots also split
with no repeats, and all 42 required primitive
numerators have nonzero whole product. The leading
coefficients and integration denominators are units.
An algebraic zero would make the corresponding
symmetric product zero before reduction, which
would remain zero. No variable physical clock is
specialized modulo a prime. Module-style Lean
checks these finite products and degree budgets.
The genuine signed and stage flags, real orthogonality
and literal causal reads are mathematical proofs.
