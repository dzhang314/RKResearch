# Order fourteen with one zero weight and ten live abscissae

This note considers an ordinary real order-fourteen DIRK tableau with
twenty stages, exactly five zero diagonal entries, and exactly one
zero output weight. Assume the forward cubic discrepancy is supported
on that zero-weight stage. Assume also that the live stages have ten
distinct abscissae, with at most two live stages at each abscissa.

The notation \(A,C,\mathbf b,E_j^\pm,F_j^\pm\), the two literal
endpoints, and the forward and reflected dimension equalities are
those of the [even equality case](DIRK-EVEN-TIGHT-BORDERS.md). A
*live stage* is one with nonzero output weight. Call a numerical
abscissa *proper* if it is different from \(0,1\). A pair at a
proper abscissa is *canceled* if its two live weights sum to zero.
The placements A, B and C refer to the grade-four, grade-five and
grade-six early gains, respectively: the values of
\((f_3,f_4,f_5,f_6)\) are \((1,3,4,5),(1,2,4,5),(1,2,3,5)\).
We assume the forward placement is B.

**Result.** All three reflected placements are impossible under these
hypotheses. Sections 1–5 reduce the reflected B case to one arrangement
with seven nonzero proper squared tap sums and exact middle transports.
Section 6 excludes that arrangement by finding six independent grade-at-most-six
columns in a five-dimensional space. The unrestricted real DIRK14 bound
remains 20–21 stages.

## 1. The clock pools at the dead column

The [output-weight mask](DIRK-EVEN-TIGHT-BORDERS.md#the-output-weight-mask-at-width-twenty)
puts the dead stage at physical position two and gives
\(F_3^+=\mathbb R\mathbf e_2\). Put
\(\mathbf v\coloneqq A\mathbf e_2\).
A live clock is *active* if its fiber has a nonzero entry of
\(\mathbf v\). This definition concerns raw entries, not their
weighted sum. The ten moments of \(\mathbf v\) give
\[
 \sum_{i:c_i=\theta} b_i v_i=0
\]
at every live clock \(\theta\). The literal endpoints have zero
entries in \(\mathbf v\), so the active labels are proper pairs.
Write \(m_\theta\coloneqq\sum_{i:c_i=\theta} b_i v_i^2\), using
only live entries in each sum. The rooted square has six zero
clock moments.

If all \(m_\theta\) vanish, every active pair is canceled and
has equal nonzero tap entries. There are at most two canceled
proper pairs: after removing three or more canceled proper
labels, the polynomial \(x(1-x)\) times the squared nodal
product over the remaining proper labels would vanish at
all quadrature nodes, have degree at most twelve, and have
strictly positive integral. If some \(m_\theta\) is nonzero,
at least seven are nonzero by the six moments. There cannot
be zero active pairs, since the dead stage could then be
deleted.

We say a forward vector is *centered* when its weighted sum
at each live clock is zero. A reflected vector is centered
when its unweighted sum at each live clock is zero. These
are the same condition after multiplying a forward vector
by \(B\coloneqq\operatorname{diag}(\mathbf b)\).
In the following cases \(F_6^+\) is centered.

* **Two canceled active pairs.** For \(\mathbf z\in F_6^+\),
  use the rooted product \(\mathbf v\odot\mathbf z\) and a
  degree-one clock separator. The two entries of
  \(\mathbf z\) agree in each active pair. Its eight zero
  moments then center all eight remaining labels.
* **One canceled active pair.** The same argument centers
  \(F_5^+\), using nine moments on the remaining labels.
  Its three live dimensions cannot be invariant under \(C\):
  isolating by clock would give three separate centered
  lines. Each line has zero weighted square and therefore
  belongs to a canceled pair, none at the endpoints. Hence
  \(F_6^+=F_5^++CF_5^+\), which is centered.
* **At least seven nonzero square masses.** Restriction to
  active clocks makes \(\mathbf e_2,\mathbf v,C\mathbf v,C^2\mathbf v\)
  independent. Choose
  \(\mathbf w\in F_5^+\setminus\operatorname{span}(\mathbf e_2,\mathbf v,C\mathbf v)\).
  Either it already has quadratic ratio to \(\mathbf v\), or
  these four columns and \(\mathbf w\) fill \(F_6^+\), giving
  \((C-\alpha I)\mathbf w=P_2(C)\mathbf v+\eta\mathbf e_2\).
  Off the label \(\alpha\), it is thus a multiple of the
  tap line in each active fiber and zero in the others.
  Its zeroth moment centers it also at \(\alpha\). At an
  active pair its zero-mean line is the tap line. At singletons
  and endpoint pairs it vanishes. The only possible untapped
  exception is a proper doubled fiber at \(\alpha\).

  Write \(w_i=f_\theta v_i\) on active fibers. Rooted
  multiplication gives \(\sum m_\theta f_\theta\theta^k=0\)
  for \(0\le k\le4\). On seven nonzero masses the five
  equations force \(f_\theta\) to be affine there. After
  subtracting that affine multiple and its dead coordinate,
  the remaining nonzero part must be supported on the eighth
  proper pair. It is centered, has zero weighted square, and
  is therefore an equal-entry axis on a canceled pair. The
  resulting \(F_6^+\) basis is centered: the dead axis, this
  pair axis, and three clock powers of the tap profile on the
  seven nonzero-square fibers.

  If all eight proper square masses are nonzero, let
  \(P(x)=\prod_\theta(x-\theta)\) on these labels. Lagrange
  interpolation gives
  \[
       m_\theta=\frac{a+b\theta}{P'(\theta)},\qquad
       m_\theta f_\theta=\frac{Q_2(\theta)}{P'(\theta)} .
  \]
  The first kernel uses six moments and the second uses five.
  If \(b\ne0\), the point \(\rho=-a/b\) is not a label.
  Subtract the affine part of the ratio \(f_\theta\). This
  leaves \(k/(\theta-\rho)\) with \(k\ne0\), since otherwise
  the chosen \(\mathbf w\) would lie in the excluded span.
  There is no untapped proper fiber. The modified grade-five
  pure now has square moment
  \[
     k^2 b\sum_\theta
          \frac1{(\theta-\rho)P'(\theta)}
        =-\frac{k^2 b}{P(\rho)}\ne0 .
  \]
  The equality is the partial fraction identity for \(1/P\).
  Therefore \(b=0\), and \(f\) is quadratic. In particular
  \(C^2\mathbf v\in F_5^+\). Its rooted square marked by
  \(C^3\) has grade thirteen, so the degree-seven moment
  of \(m_\theta\) vanishes. This contradicts the nonzero
  degree-seven moment of the eight-node barycentric weights.
  Thus this last alternative is impossible.

Since \(F_6^+\) is centered and \(BF_6^+\subset F_6^-\) has
dimension four, the pool map on the five-dimensional \(F_6^-\)
has rank at most one. For \(\boldsymbol\lambda\in F_5^-\), its
pool and the pool of \(Y\boldsymbol\lambda\), \(Y=I-C\), both
lie in that image. A nonzero pool would have to be an eigenvector
of clock multiplication, hence be supported at one clock. Its
zeroth moment is zero. Therefore \(F_5^-\) is centered.

## 2. Three facts about matched pivots

Use \(L=CA-AC-A^2\) and the anchored pivot sets \(P_j^\pm\)
from the [kernel definitions](DIRK-EVEN-TIGHT-BORDERS.md#the-low-grade-kernels-and-their-pivot-positions).
A right column starts at its pivot, a reflected column ends
there. In a matched pair their supports meet just at that
site and their scalar models are nonzero and vanish at their
respective origin clocks.

Let \(G(x)=\sum_{i\in I}g_i x^i\) be one model, \(H\) the other,
and \(m_z=\int_0^1x^zH(1-x)\,dx\). If the two grades are \(j,k\),
the advance budget is \(\ell=13-j-k\). Each read with \(n\)
advances and \(q\) primitives is
\[
 \sum_{i\in I}\frac{g_i m_{i+n}}{(i+1)\cdots(i+q)}.
\]
It vanishes at a match whenever \(1\le q\le n\le\ell\).
When the supports are disjoint, the reads with \(q=0\) also
vanish. One may use either orientation for this statement.

**Clock constraint at a match.** If
\(\max I-\min I\le\ell-1\), descend in \(n\) from \(\ell\).
The moment of a term whose preceding exponent gap is at most
\(\ell-n\) is already known from its predecessor at the larger
shift. The number of remaining variables is at most
\(1+\lfloor(\ell-1)/(\ell-n+1)\rfloor\le n\).
The first that many primitive rows give a Vandermonde after
clearing their denominators. Thus the first clock multiplication
has zero read despite the nonzero unmarked corner: the clock
in this orientation is zero. A centered anchored column cannot
pivot at its origin clock, because its literal endpoint entry
and its pool vanish and there is at most one other live site
at that clock.

**Disjoint constraint.** If both models are nonzero,
\(\ell\ge j-1\) and \(\ell+1\ge k\), the supports cannot be
disjoint. With \(d=|I|\), include the clock-only row and
separate the moments at all shifts \(d-1\le n\le\ell\).
There are at least \(\ell+1\) different moment indices.
The numerator of \(m_z\) after multiplying by
\(\prod_{i=1}^{k+1}(z+i)\) has degree at most \(k-1\).

**Localized test for a pure opposite column.** Suppose a
nonpure grade-three or grade-four column is supported from a
pivot through the end of its orientation. No nonzero opposite
pure column of grade at most six can end strictly before that
pivot. To see this, write \(c=\min I\). The supported column
has five supported descendants or linear combinations with
models \(x^c,\ldots,x^{c+4}\), of grades at most \(j+4\).
At shift \(n\ge d-1\), the \(d\) operators
\(X^n,X^{n-q}JX^{q-1}\) for \(1\le q\le d-1\) separate all
exponents by Cauchy interpolation. The resulting intervals
through shift four meet or overlap because \(j\le4\).
Descending with \(x^nG\) gives the lower exponents.

Restrict the opposite orientation to the physical suffix of
this support (a prefix in the opposite ordering). Pairing the
five descendants proves that the first five positive clock
powers are independent modulo every restricted \(F_i^-\) with
\(i\le5\): the moment matrix is a Gram test with weight
\(x^c(1-x)\), after changing polynomial basis. The grade costs
are at most thirteen. On this restricted prefix the primitive
and clock retain their triangular and diagonal forms, the
first two primitive discrepancies still vanish, and the third
is nonzero at the first nonzero clock input. The pure flag
cannot plateau in grades three through six: in a quotient by
a plateau, the first clock power still survives but the
second and third primitive identities would require incompatible
diagonal values at its leading site. If the restricted sixth
rank were at most four, the only ranks from three through six
would be \(1,2,3,4\). The
[five-input early-gain argument](DIRK-EARLY-GAINS.md#when-the-errors-are-proportional)
excludes exactly this case. Its inputs are the independent
normalized clock columns, the actual primitive and clock
advances, and their flag-rank estimates, all retained here.
Thus restriction of the opposite \(F_6^-\) has rank five,
the full rank, proving the test. The proof also applies with
the orientations interchanged.

## 3. The placements and the two-pair arithmetic

In B/A a reflected grade-four and a forward grade-five pivot
must meet among the three interior zero diagonals. The reflected
clock constraint at \((4,5)\) contradicts centering. In B/C the
reflected grade-three pivot is unique. Its low model is
nonzero: the first nonzero reflected clock input has diagonal
one-half that clock by the second primitive identity, and the
cubic discrepancy there is nonzero, so the pure cubic line
cannot lie in the commutator kernel. Both forward grade-five
pivots lie strictly before this reflected pivot by the localized
and disjoint tests. Thus the reflected pivot is the last interior
zero. The right set consists of the two earlier zeros, so the
interior Schur complement of \(L\) is zero. Indeed a triangular
rank-one complement omits a right pivot strictly before its
omitted left pivot. A rank-two complement has too few pivots.
If reflected \(P_4^-\) contains another index, it meets forward
\(P_5^+\), already impossible. Otherwise the singleton grade-four
kernel gives \(L^{\mathsf T}E_4^-=F_6^-\), so the right true
last pivot is available in \(E_7^+\). The reflected \((3,7)\)
clock constraint is again impossible.

For B/B, the forward grade-four pivot is disjoint from
reflected grade five by the
[rooted square](DIRK-EVEN-TIGHT-BORDERS.md#ordinary-rooted-order-five-zeros-in-every-admissible-characteristic);
the reflected grade-four pivot is disjoint from forward grade
five by reflection and centering. Counting gives singletons
\(a\) on the right and \(b\) on the left, and the two grade-five
sets omit respectively \(b,a\) among the three interior zeros.
Both fifth commutator images have rank seven. If the interior
triangular Schur complement had rank one, its omitted right
pivot \(b\) would precede its omitted left pivot \(a\).
If the right low model were nonzero, the localized or disjoint
test would rule this out. If it were pure, it would be a
multiple of \(\mathbf v\) with the stage-two coordinate
removed and would start at stage three, again impossible.
Thus the full commutator nullity is five. The swapped sixth
seam makes every true kernel pivot available in grade six
after removal of its remote axis. Both low degree-four
models are now nonzero because of their matched degree-six
corners. The localized and disjoint tests give \(a<m<b\),
where \(m\) is the common grade-five pivot.

At each \((4,6)\) contact the shift budget is three. The clock
constraint rules out exponent span at most two; three occupied
exponents spanning one through four also force the clock to
zero, by the three, two and one primitive rows in descent.
The remaining possibilities are a binomial on exponents one
and four or a full quartic. The two mid-grade-five columns
are disjoint from the opposite high column at the outer
pivot, and meet each other at \(m\). The binomial alternative
is excluded by these disjoint and middle reads. In brief, its
disjoint middle model has only exponents two and five. At
the middle the four moment roots \(4,5,7,8\) determine the
opposite quintic model. The remaining disjoint equations for
the other quartic reduce to relatively prime resultants.

Normalize the full low quartic and its high moments by
\[
 G=x+u x^2+r u^2 x^3+r(9r-1)u^3x^4/18,
\]
\[
 (m_2,\ldots,m_7)=
 \left(-\frac{2(3r-1)(9r-4)}{315}u^2,
 -\frac{9r-4}{105}u,-\frac4{35},\frac6{7u},
 -\frac{12}{7r u^2},\frac{18}{r(9r-1)u^3}\right).
\]
These follow from the shift-three null line and the two
shift-two reads, then shift one; all denominators here are
nonzero. The moment numerator with denominator
\(\prod_{i=1}^7(z+i)\) has degree at most five, so the six
values determine it. The disjoint middle model plane is
exactly \(\operatorname{span}\{JG,(x-\theta)G\}\), where
\(\theta\ne0\) is the low clock. The two actual advances start
strictly after the low corner, and the six disjoint reads
have rank at least three by the shift-two Vandermonde.
Normalize \((x-\theta)G\) by \(-\theta\) and add \(5JG/\theta\)
to cancel exponent five. The shift-two reads then give its
quadratic coefficient both as \(u+3/(2\theta)\) and
\(-(9r-4)u/2\). Thus \(\theta=-3/[u(9r-2)]\).
At the middle corner, neither model can lack a linear term:
if either is proportional to \(JG\), the primitive reads
and the geometric clock reads force the middle clock to be
one in that orientation, which is excluded by the opposite
centered anchor.

The code [dirk14-ten-clock-bb.py](dirk14-ten-clock-bb.py)
checks the two scalar exclusions in the preceding paragraphs,
and the following finite check. With two canceled proper
pairs the effective clock quadrature is the eight-node
Gauss–Lobatto rule. Indeed its six proper nodes give the monic
degree-six polynomial orthogonal to degrees through five with
weight \(x(1-x)\). The six roots are interior and simple by
the positive weighted sign test, and each quadrature mass
is positive by testing the squared complementary nodal
polynomial times \(x(1-x)\) (or the corresponding endpoint
factor). A matched pivot has nonzero aggregate mass: otherwise
the two centered columns would both be nonzero on both live
sites of that pair. It also cannot have either endpoint clock,
by the anchored centered columns. Thus the two low clocks
are proper Lobatto nodes. With \(t=9r-2\) and \(u=-3/(\theta t)\),
the further equation is
\[
 S_0+u^3t^3/945=0,\qquad S_0=\sum_i g_i m_i.
\]
It follows by the clock read \(S_1=\theta S_0\) and the
explicit \(S_1=u^2t^2/315\). Clear denominators to obtain a
degree-six parameter equation in \(t\) over each clock.

The disjoint opposite high models at \(a,b\) must have
both scalar and one-primitive pairings zero. The code
checks there is no such parameter pair. Over
\(\mathbb Z_{(1237)}\), the two degree-six polynomials
define a finite free algebra of rank 36: all leading
coefficients and denominators are units by the residue
test at the six distinct Lobatto roots. Over each
irreducible left factor field, the right parameter
polynomial and the two pairing polynomials have gcd one.
The 108 checks imply that the two pairings generate the
unit ideal in the residue tensor algebra, hence also
before reduction by a unit maximal minor. After scalar
extension to characteristic zero no common root exists.
The arithmetic proof applies whenever there are two canceled
proper labels, regardless of which labels are active.

## 4. Reduction of the other B/B counts

If one label is active and both endpoints are doubled, the
remaining proper nondegenerate contrasts number six (two
canceled proper pairs were excluded above). Modulo the
dead and canceled axes, \(F_5^+\) is two-dimensional,
\(F_6^+\) three-dimensional, and the clock exit has kernel
dimension one. Thus \(F_5^+\) is spanned there by \(h,Ch\):
a clock eigenvector would lie on a single nondegenerate
centered pair, contrary to its zero square moment. The
rooted squares of these two columns give six zero moments
of the squared contrast masses on six clocks, impossible.
It follows that in the remaining cases exactly one endpoint
is the singleton, and there is one canceled proper pair.

Let \(g\) be its equal-entry axis, and \(h\) the proper
contrast profile on the seven other pairs. The same
clock-exit argument for one active tap, or the affine-ratio
argument for seven nonzero square masses, gives
\[
 U_5=\mathbb Rg\oplus h\mathcal P_1(C),\qquad
 U_6=\mathbb Rg\oplus h\mathcal P_2(C)
\]
on live coordinates. The squared masses of \(h\) are
proportional to the seven-node barycentric weights.
Write \(W_j=B_{\rm live}^{-1}(F_j^-\vert_{\rm live})\),
and \(o\) for the centered origin axis if present.
On the proper pairs, orthogonality to \(U_6\) gives
\(\mathbb Rg\oplus h\mathcal P_3(C)\).
If the fifth dimension of \(W_6/U_6\) has a cubic component,
\(YW_5\subset W_6\) forces \(W_5=U_6\) and then puts the
pure cubic itself in \(W_6\). But pairing that cubic with
the twice-clock-marked forward lift of \(Ch\) uses
\(6+2+5=13\) and would kill the nonzero degree-six
barycentric moment. Consequently
\(W_6=U_6\oplus\mathbb R o\), the terminal is singleton,
and \(W_5=\mathbb Rg\oplus h\mathcal P_1(C)\oplus\mathbb R o\).

The low forward corner cannot have zero proper contrast.
It would then begin at the first occurrence of its label,
and its anchored quartic could have at most three other
earlier proper labels. At least three complete proper pairs
would lie after that pivot. This kills the reflected high
quadratic contrast at three distinct roots; it cannot then
end at the first site of the pivot's pair with a nonzero
entry. Mirror for the low reflected corner. This also rules
out one active tap, whose \(F_4^+\) is supported on the dead
and canceled axes.

Three clock advances from the reflected cubic into \(W_6\)
show it is supported only on the canceled and origin pairs.
If it used both, it and its clock advance would make \(W_4\)
their span, contrary to the nonzero proper contrast of the
last low corner. Its single axis ends at stage nineteen:
the first paid reflected primitive identities there give
diagonal \(y_{19}/2\) and normalized cubic \(y_{19}^3/6\).
Its primitive advance has nonzero proper trace, since
otherwise it is invariant or fills \(W_4\) with the two
special axes. The other special axis ends earlier and also
has nonzero proper advance, since chronology prohibits an
advance into the later axis.

## 5. Exact overlap of the remaining middle columns

Both special pairs straddle \(a<m<b\). The forward advance
of the canceled axis has a nonzero quadratic proper
contrast (otherwise the axis would be invariant), hence
uses at least five whole proper pairs after its first
site. The opposite high contrast at \(a\) permits at most
two whole pairs strictly after \(a\). This puts the canceled
pair's first site before \(a\); the first origin site is
stage one. The two nonzero reflected special advances
similarly need at least five whole proper pairs before
their last sites, and the forward high at \(b\) permits
at most two whole proper pairs before \(b\). Both special
pairs therefore end after \(b\).

Subtract from the middle column the primitive and clock
advances of the low column that supply its scalar model.
The difference is grade-five pure and vanishes through
the low pivot in that orientation. At least five proper
labels already have a site through that pivot, so its
affine proper contrast vanishes. Its special axes vanish
as well by straddling. Thus the transports are exact:
\[
 \mathbf u_m=\alpha A\mathbf u_a+\beta(C-c_aI)\mathbf u_a,
 \qquad
 \boldsymbol\lambda_m=\gamma A^{\mathsf T}\boldsymbol\lambda_b
                         +\delta(Y-y_bI)\boldsymbol\lambda_b ,
 \qquad \beta\delta\ne0 .
\]
The last remaining seven-square, terminal-singleton B/B
case is excluded in Section 6.

## 6. Six supported columns close the seven-square B/B case

In the setting of Sections 4–5,
the remaining seven-square B/B chart is impossible. The argument
uses the word columns and the previously proved centered flags and
middle transports. In particular no reflected rooted product is
needed.

Choose the physical orientation in which the middle pivot has
index \(m\ge11\), renumbering from one in that orientation.
Write \(a\) for its first interior zero, \(X\) for its clock
(\(C\) or \(I-C\)), and \(T\) for its triangular primitive
(\(A\) or \(A^{\mathsf T}\) in the corresponding order).
Write \(x_i=X_{ii}\). In the reflected orientation, an entry
on a live pair in the formulas below means the actual entry
divided by its nonzero weight. This convention does not
change support or linear independence; \(T\) always acts
on the actual columns.

Let \(U\) be the grade-four low column starting at \(a\), and
put \(V=TU\). On the seven nondegenerate proper pairs,
\[
 U_i=G(x_i)+k h_i,\qquad
 V_i=JG(x_i)+p(x_i)h_i ,
\]
where \(J\) integrates from zero, \(G\) is the full anchored
quartic, \(k\ne0\), \(p\) has degree at most one and the two
values of \(h\) in every pair differ. These are just the
grade-four and grade-five proper contrasts; for grade four
the clock advance also lies in the affine grade-five plane,
so its own contrast is constant. The exact transport gives a
grade-five column
\[
 M=(X-x_a I)U+sV
\]
starting at \(m\), for some \(s\), possibly zero.

**The low pivot is at eight.** No nondegenerate proper pair
lies wholly before \(a\), by the nonzero contrast of \(U\).
The opposite high column ending at \(a\) has a nonzero
quadratic-or-lower proper contrast, so at most two such pairs
lie wholly after \(a\). Indeed if that contrast were zero,
its scalar model would vanish on the six other labels and
at its own anchor, impossible for its nonzero degree-at-most-six
model. Thus at least four labels occur strictly before \(a\).

Since \(U\) vanishes strictly before \(a\) and \(V\) vanishes
through \(a\), the polynomial
\[
 F=JG-(p/k)G
\]
vanishes at every earlier label, as well as at zero. Its
degree is at most five. It is not zero: comparing degrees
one, two and three in \(JG=(p/k)G\) would force \(p/k=x/2\)
and then \(1/2=1/3\), since the first two coefficients of
\(G\) are nonzero. Therefore there are exactly four earlier
labels \(\Lambda\), and \(0,\Lambda\) are all its roots.
The pivot \(a\) is its pair's first site, since otherwise
at least five labels would already have occurred. Both
special pairs straddle the pivots. The other three earlier
sites are thus one site of each special pair, and the dead
stage in the forward orientation or the literal terminal in
the reflected orientation. Hence \(a=8\).

**The supported dimension is five.** The projection of
\(E_6\) onto its first seven sites has rank seven. In the
forward orientation there are six distinct live clocks, read
independently by scalar powers through degree five, and
the dead axis \(\mathbf e_2\in F_3^+\) supplies the seventh.
In the reflected orientation there are seven distinct live
clocks, read independently by weighted scalar powers through
degree six. The dead forward row 2 is now reverse row 19,
so it is after the middle pivot; it cannot enter this prefix. Since \(\dim E_6=12\), its columns vanishing
strictly before \(a\) form a space of dimension five.

**Six independent columns.** All intervening sites \(a<j<m\)
are nondegenerate proper sites. Each has \(V_j\ne0\).
If \(x_j\ne x_a\), then \(V_j=0\) would imply \(U_j=0\)
from \(M_j=0\). Thus \(F(x_j)=0\), so \(x_j\in\Lambda\)
and \(U\) would vanish at both sites of that pair. If
\(x_j=x_a\), then \(V_j=V_a=0\) would give
\(p(x_a)=JG(x_a)=0\), contrary to \(F(x_a)\ne0\).

In particular \(V_9 V_{10}\ne0\), and \(x_9\ne x_{10}\).
Indeed, a common label \(\theta\) would be distinct from
\(x_a\) and absent from \(\Lambda\). If \(s=0\), vanishing
of \(M\) on that pair forces both entries of \(U\) to
vanish. If \(s\ne0\), use
\[
 M_i=(x_i-x_a+s p(x_i)/k)U_i+s F(x_i).
\]
The distinct entries of \(U\) force first the coefficient
of \(U_i\) to vanish and then \(F(\theta)=0\), again
impossible.

Consequently \(U,V,XV\) are independent on the strict
prefix before \(m\), using sites \(8,9,10\) and
\(U_8\ne0,\ V_8=0\). The column \(M\) adds its pivot at
\(m\). Finally \(TM,(X-x_m I)M\) both vanish through \(m\)
and are independent. Their models are \(JQ,(x-x_m)Q\),
where \(Q=(x-x_a)G+sJG\) has nonzero linear coefficient
and \(x_m\ne0\). The former starts in degree two and the
latter in degree one. Thus
\[
 U,\ V,\ XV,\ M,\ TM,\ (X-x_m I)M
\]
are six independent grade-at-most-six columns vanishing
strictly before \(a\), contradicting the supported
dimension five.

This closes the ten-live-clock, multiplicity-at-most-two,
one silent dead cubic, exactly five zero diagonals,
forward-placement-B case under the hypotheses of that note.
It does not change the unrestricted real DIRK14 interval
of twenty to twenty-one stages. This is a written proof,
not a Lean verification.
