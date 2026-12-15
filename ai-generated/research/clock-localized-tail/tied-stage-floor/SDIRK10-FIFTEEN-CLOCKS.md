# Nowhere-zero strict SDIRK10 at width fifteen needs seven clocks

**Theorem.** Over the reals, an ordinary order-ten strict SDIRK
tableau of width fifteen with all quadratic stage defects nonzero
has at least seven distinct numerical abscissae. The substantive
exclusion is the exactly-five-clock case, without assuming signs,
clock ordering, or one fixed Gauss diagonal. Exactly six clocks
are impossible already by the complete intersection. The seven-clock
case has the restrictions in §§4–6 but remains open, as do
the wider clock cases and the central singleton. The unrestricted
\(15\)–\(17\) interval is unchanged.

## 1. The five-clock face is the fixed triple Gauss grid

Use the saturated [simple Legendre complete intersection](SIMPLE-LEGENDRE-COMPLETE-INTERSECTION-AND-WEIGHTS.md)
at \(p=10,m=5,n=6\). Its actual pairs \((c_i,g_i)\), with
\(g=A\mathbf c-\mathbf c^{\odot2}/2\), are distinct, since the
weighted polynomial evaluation space \(E_8\) is full. Their
equations of weights five and six have traces \(L_5,L_4\) and
vanishing first equation
\[
 U(c,g)=L_5(c)-g\,[A_3(c)+B_1(c)g],
 \qquad \deg A_3\le3,\quad \deg B_1\le1 .
\]
Here \(L_j\) is monic shifted Legendre. No numerical label can
carry more than three actual pairs: if \(U\) vanishes identically
there as a polynomial in \(g\), its trace \(L_5\) vanishes
there and the second equation has nonzero trace \(L_4\), with
degree in \(g\) at most three. Otherwise \(U\) allows at most two.
In particular, three amplitudes force this clock to be a root
of \(L_5,A_3,B_1\).

Even with signed weights, the scalar degree-nine quadrature
gives the positive definite \(5\times5\) moment Gram and hence
at least five effective pooled labels. At exactly five numerical
clocks their monic nodal polynomial is orthogonal to degree at
most four, so the clocks are the five Gauss roots of \(L_5\).
Fifteen pairs on these five labels force three pairs at every
label. In fact \(A_3=B_1=0\), from their five literal zeros.
No stage ordering has been changed.

For six labels, if \(B_1\ne0\) there can be at most one triple,
giving at most \(2\cdot6+1=13\) pairs. If \(B_1=0\) and
\(A_3\ne0\), its at most three roots carry at most three pairs
each, and every other label carries at most one: at most
\(3\cdot3+3=12\) pairs. If both coefficients are zero, there
are at most five labels.
Thus it suffices to disprove the fixed Gauss case.

## 2. Keep actual prefix and its primitive reads

Let \(\gamma\) be the common nonzero diagonal; row one has
\(c_1=\gamma\). Use normalized pairs \(X=c/\gamma-1\),
\(Z=2g/\gamma^2\), and \(N=A/\gamma-I\), which is strictly
lower triangular. The corresponding scalar operator is
\(\mathcal J f(X)=\int_{-1}^{X}f(t)\,dt-f(X)\).
For floor saturation \(F_j=GE_{j-2}\), with
\(G=\operatorname{diag}(\mathbf g)\); in particular
\(F_2=\operatorname{span}(Z)\),
\(E_2=\operatorname{span}(1,X,X^2,Z)\), and \(F_4=Z E_2\)
(as spaces, constant rescaling of \(G\) is immaterial).
The [first-three-row identities](FIRST-THREE-ROWS-AND-PHYSICAL-LEVEL-OBSTRUCTIONS.md)
give distinct clocks there and either a star \(c_2+c_3=4\gamma\)
or an arithmetic opening \(c_3=2c_2-\gamma\). On the Gauss
grid there is no star, and every arithmetic opening has
\(c_2=1/2,c_3=1-\gamma,\gamma\ne1/2\); the fixed-field check
below verifies these finite statements.

Write \(u=(c_2-\gamma)/\gamma\), \(k(X)=1+2X-X^2\),
\(h=k(u)\), and
\(r=2u(3u-2)/(-2+u+4u^2-u^3)\).
The first three normalized pairs are
\((0,1),(u,h),(2u,k(2u)+2ru)\),
with strict tap rows \(()\), \((u)\), and \((2u-r,r)\).
The same identities specify all four low primitive outputs:
\[
 \begin{aligned}
 N1&=X, & NX&=(Z-k(X))/2,\\
 NX^2&=((X-1)(Z-k(X))+X(Z/h-1))/3, &
 NZ&=XZ/h .
 \end{aligned}
\]
For example, \([A,CA-AC-A^2]\mathbf1=0\) gives
\(2NX^2=X NX+N^2X\), yielding the quadratic formula from the
other three.

At row four let \(f(X)\) be the quadratic interpolant of \(Z\)
at the old three distinct clocks, so \(\Delta=Z-f(X)\) vanishes
there. The Vandermonde on \(1,X,X^2\) has rank three, and
\(\Delta\) is the one missing \(E_2\) input before row four.
Thus \(N\Delta=0\) at row four by strict causality. It is a
linear equation in the unknown defect at each of the five
fixed clocks, and its slope is a unit at the chosen prime.
At an old clock the old pair already satisfies this equation
by those same exact causal zeros, so uniqueness would repeat
the entire pair. Repeating a numerical clock is allowed, but
repeating both coordinates is not: all polynomials in \(E_8\)
would agree on the two physical rows, contradicting that
\(E_8\) is full. At either new clock the solved defect is
nonzero and the leading four rows have \(E_2\)-rank four,
as certified below. The fourth strict row is determined
by its reads of \(1,X,X^2\) on the first three rows.

For a possible fifth row after such an actual fourth row,
the genuine grade-three inputs \(X^3,XZ\) have
\[
  NX^3=\mathcal J X^3+ ZQ,\qquad N(XZ)=ZR,\qquad Q,R\in E_2 .
\]
This is exactly \(F_4=Z E_2\), since \(XZ\) has zero scalar
model. The leading four rows of both outputs are already
determined. Their nonzero \(Z\)'s and full \(E_2\) rank
determine the coefficients of \(Q,R\) uniquely. On a proposed
clock \(X=t\) and an unknown defect \(Z=z\) at row five, its
four strict taps are uniquely linear functions of \(z\):
solve their \(E_2\) reads using the already inverted rank-four
prefix. The two genuine grade-three outputs then impose two
polynomials of degree at most two in \(z\).

## 3. The fixed-field check rules out row five

Work in the real splitting field of the five Gauss nodes.
At the prime 313 their monic polynomial has five simple
reductions, the five distinct labels
\(46,84,157,230,268\) in \(\mathbb F_{313}\); compute from
\(63(2c-1)^5-70(2c-1)^3+15(2c-1)\).
At any prime of the splitting field above 313, reduction
is injective on the five Gauss clocks. The replay checks every
distinct reduced opening triple. The exact roots \(1/2\) and
\(1-\gamma\) give the certified arithmetic residues, so
injectivity identifies the two actual clocks as those roots.
No assumption on numerical order or choice of one embedding
is needed.

For every allowed \(\gamma\) and allowed row-four label the
replay checks the normalized denominators and slope. For the
two new fourth clocks per \(\gamma\) it checks nonzero defect,
the actual four-row \(E_2\) determinant, and all fifth clock
choices. Both polynomials in the hypothetical fifth defect
retain degree two on reduction. At each old clock the exact
old defect is already a shared root: the fifth row with that
pair would give the old row's low reads by the old strict
tap row padded with zeros, and uniqueness of the \(E_2\)
solve then gives the same two higher outputs. Divide out
this exact factor from both quadratics; the two remaining
linears have nonzero determinant modulo 313. Thus there
is no fifth root other than the forbidden exact old pair.
At the fifth unused clock the two quadratics instead have
nonzero Sylvester determinant modulo 313, so no common
root exists at all.

Every reduced quantity used for coefficients lies in the
fixed Gauss splitting field and is integral at the selected
prime after only the tested unit inversions. The nonzero
determinants lift to characteristic zero, and coprimality
holds over any extension of that coefficient field.
No unknown real fifth defect is reduced or assumed integral.

Exact replay: run `python3 -B check-sdirk10-fifteen-clocks.py` in this directory.
All arithmetic is modular integer arithmetic at one split
prime; there is no numerical search or Lean certificate.

## 4. Seven clocks: placement of the Gauss triple

**Scoped consequence.** In a real width-fifteen strict SDIRK
tableau of ordinary order at least ten with nowhere-zero quadratic
defect and exactly seven numerical clocks, exactly one clock is
triple and the other six are double. The actual triple rows
\(i_1<i_2<i_3\) satisfy \(i_1\le9\) and \(i_3\ge7\). This
does not exclude the interior placements.

If \(B_1=0\), the capacities in §1 allow at most thirteen
pairs on seven labels, or at most five labels if \(A_3=0\).
Thus \(B_1\) is nonzero and the capacity \(3+6\cdot2=15\)
forces one triple at a Gauss clock \(a\). Factor
\(U=(x-a)P(x,z)\), where \(P(x,0)=r(x)=L_5(x)/(x-a)\).
The leading \(z^2\) coefficient of \(P\) is nonzero.
Modulo \(P\), the second equation is \(S(x)+zD(x)\) with
\(\deg D\le4\). Its two values at each of the six double
labels vanish, so \(D=0\), and \(S\) has those six roots.
Nor can \(S(a)=0\): at a root of \(P(a,z)\) it would give
an intersection whose \(U\)-gradient vanishes. In particular
the actual column \(P(\mathbf c,\mathbf g)\) is supported
on the triple, and every entry there is nonzero by the same
Jacobian test.

Put \(\lambda_i=b_i P(c_i,g_i)/\int_0^1 r\).
The denominator is \(\omega_a r(a)\ne0\) by Gauss quadrature.
The paid moments of \(P g^k\), \(k=0,1,2\), make \(\lambda\)
the functional evaluating degree-at-most-two polynomials in
\(z\) at \(0\) on that triple. Hence every genuine grade-five
profile is read by \(\lambda\) as its scalar value at \(a\):
its actual restriction to \(c=a\) has \(z\)-degree at most
two. This is a point read supported on the triple, not a
clean physical row.

### Shared off-fibre Hermite test

More generally, in a lower triangular tableau let a row supported
in a leading prefix give an exact scalar point read at \(a\) through grade \(h\). If a genuine
grade-\(d\) column \(F\), of scalar model \(f\), vanishes at every
off-fibre row of that prefix, then
\[
 \int_0^a (x-a)f(x)q(x)\,dx=0
 \qquad(\deg q\le h-d-2).
\]
The actual \((C-aI)q(C)F\) vanishes on the prefix, as does its
\(A\)-image, of grade at most \(d+\deg q+2\). The point read on
that image proves the assertion. For \(m\) distinct defects at
one clock, Lagrange evaluation at \(g=0\) gives this inlet with
\(h=2m-1\) whenever the genuine pairs have that grade of
trace-preserving two-coordinate representation (as here by
\(F_j=GE_{j-2}\)). If \(a\ne0\) is real, the nodal polynomial
of the off-fibre labels gives at least \(m-1\) labels: a node
polynomial \(D\) of smaller degree would pay the strictly negative
square \(a^2\int_0^1(y-1)D(ay)^2\,dy\), also for \(a<0\).
At equality its scaled monic form is orthogonal through degree
\(m-2\) for \((1-y)\,dy\).

### The virtual point costs at least six rows

On the actual prefix through \(i_3\), the functionals
\(\lambda^{\mathsf T}A^k\), \(0\le k\le5-j\), annihilate its
pure grade-\(j\) space and read \(x^m\) as
\(a^{k+m}m!/(k+m)!\). The first
\(\min(j+1,6-j)\) consecutive rows and columns of this moment
matrix have that rank: remove the powers of \(a\) and scale
column \(m\) by \((m+n-1)!/m!\), with \(n\) the indicated
minimum. The rows then have consecutive polynomial degrees
evaluated at the consecutive integers \(m\).
The actual prefix \(M=CA-AC-A^2\) is invertible and sends grade
\(j-2\) into pure grade \(j\). The parity recurrence thus gives
rank bounds \(1,2,4,5,6,6\); in particular \(i_3\ge6\).

If \(i_3=6\), the three regular rows have a nonzero relation on
\(1,c,c^2,g\). Its scalar part is nonzero since the regular
defects are nonzero. The off-fibre Hermite test at \(d=2\)
identifies that scalar part as a multiple of
\(x^2-4ax/5+a^2/10\), by orthogonality to \(1,x\).
Thus with \(Y=c/\gamma,\ t=a/\gamma,\ Z=2g/\gamma^2\) every
regular row among the six satisfies
\[
 Q_t(Y)+\nu Z=0,\qquad Q_t(Y)=Y^2-\tfrac45tY+t^2/10 .
\]
If \(\nu=0\), the three distinct opening clocks in physical units
must be \(a\) and \(a(4\pm\sqrt6)/10\). They are not arithmetic
in any order, and a star would demand first clock \(9a/25\),
which is not one of them. Thus \(\nu\ne0\).

### Actual fourth, fifth and sixth reads exclude equality

Normalize \(X=Y-1\), \(N=A/\gamma-I\),
\(k(X)=1+2X-X^2\), \(h=k(u)\), \(u=X_2\).
Use the first-row identities and the four low primitive outputs
from §2. The same normalized equations hold irrespective of
\(\gamma\): \(X=c/\gamma-1,\ Z=2g/\gamma^2,\ N=A/\gamma-I\),
and all points enter these prefix tests only as the dimensionless
values \(u\) and \(t=a/\gamma\) below.
Opening clocks \(X\) are \(0,u,2-u\) for a star, and \(0,u,2u\)
for arithmetic. Their defects are \(1,h,h\) or \(1,h,hL/D\),
with \(D=u^3-4u^2-u+2,\ L=4u^3-12u^2+3u+2\).
The first three clocks are distinct, so at most one is triple.

If all three are regular, the opening interpolant \(f(X)\) of
\(Z\) must be proportional to \(Q_t(1+X)\). A star gives
\(f=k\), whose quadratic and linear coefficients demand \(t=5\)
but whose constant coefficient then fails. In arithmetic the
coefficients of \(f=1+\alpha X+\beta X^2\) are
\(\alpha=2(u-2)(u^2+u-1)/D\),
\(\beta=-(u-2)(u-1)^2/D\). Matching gives
\(t=5u(2u-1)/(2(u-1)^2)\) and the first line of the table.
If one opening row is triple, \(t\) is its \(Y\) value.
Equate the ratios \(Q_t(Y)/Z\) at the two old regular rows.
In a star the two siblings can be interchanged (no link between
them, so their simultaneous row-column permutation is causal).
A first-row triple in a star would require
\(Q_1(1+u)=Q_1(3-u)\), impossible since the two labels are
distinct and sum to \(4\ne4/5\). The remaining polynomial
conditions, after removing the guarded opening factors, are:
\[
\begin{array}{c|l|c}
 \text{opening / initial triple}&\text{necessary vanishing polynomial in }u&
 \text{good prime}\\ \hline
 \text{arithmetic / none}&4u^3-12u^2-3u+6&19\\
 \text{star / second}&u^3-6u^2+21u-32&17\\
 \text{arithmetic / first}&64u^3+31u^2-24u-12&17\\
 \text{arithmetic / second}&u^6-11u^5+45u^4-68u^3-20u^2+21u+6&19\\
 \text{arithmetic / third}&4u^2-12u-3&17
\end{array}
\]
The last line also admits \(u=2\) before removing factors.
In this case \(t=5\), all three old defects are \(1\),
\(N(Z-1)=X(Z-1)\). The fourth row cannot have triple
clock \(X=4\), which forces the old pair. A regular fourth
row obeys \(Q_5(1+X)+Z/2=0\); if \(X=0\) its defect is \(1\),
and if \(X\ne0\) the vanishing \(N(Z-1)\) forces \(Z=1\)
and \(1+X=1\) or \(3\). Again it repeats an old pair.

For each fixed family in the table put \(\Delta=Z-f(X)\),
zero on the opening. The actual row four obeys \(N\Delta=0\).
If a triple pair was in the opening, the slope at its clock
is a unit, so row four cannot repeat that clock. Its regular
defect is fixed by \(Q_t+\nu Z=0\), using a nonzero old read.
After substituting this quadratic graph, \(N\Delta\) is
at most cubic in the new clock and has the two exact old
regular clock factors. The remaining slope is a unit in every
tested residue, so the new clock and defect are determined.
If no triple pair was in the opening, rows four to six must
all be triple: its known clock at row four and \(N\Delta=0\)
fix the defect. In either case the first four have full
\(E_2\) rank, and the fourth strict taps are determined from
the first three. The \(F_4=Z E_2\) corrections of
\(NX^3\) and \(N(XZ)\) are therefore fixed by those four
rows, exactly as in the five-clock proof.

If initially one triple occurred, remaining triples must be
rows five and six. At row five the two grade-three errors
are quadratic in \(Z\); the exact old triple-pair factor
is common, because at a repeated pair the invertible \(E_2\)
tap solve gives the old row padded by zeros. The two
remaining linears have a unit determinant, excluding another
pair there.

If initially none occurred, use one genuine row-five
quadratic and its exact old root to fix the candidate distinct
second triple defect. Its modular leading coefficient is a unit;
all denominators, nonzero defect and rank-five \(E_3\) on the
first five are checked. For row six use any invertible
five-input minor of the \(E_3\) reads to determine its five
strict taps, quadratic in the hypothetical \(Z\).
For each of the grade-four inputs \(X^4,X^2 Z,Z^2\),
the genuine \(N\) output minus its scalar primitive is in
\(F_5=Z E_3\). On the triple fibre this is \(Z\) times a
linear polynomial in \(Z\), determined already by the
two known triple reads. Thus comparison at row six gives
quadratics, each with both old triple defects as **exact**
roots by the same padded-tap uniqueness. At least one
quadratic is nonzero modulo the selected prime, excluding
any third distinct defect.

The replay factors each fixed polynomial from the table at
its indicated prime, with degree unchanged. It tests only
units and nonzero polynomials in these finite residue
factors. The actual \(u\) is integral at that prime by the
unit leading coefficient of its polynomial; all later
fixed quantities are reconstructed by tested unit
inversions. Nonzero residue certificates therefore lift
without reducing a free unknown real stage. The edge
case \(i_3=6\) is excluded, giving \(i_3\ge7\).

Finally the [saturated weighted transpose](../../../lower-bounds/characteristic-zero/sdirk_saturated_weighted_mirror_duality_20261123.md)
in reversed physical order is a genuine strict order-ten
tableau: \(B=\operatorname{diag}b\) is invertible by the
complete-intersection weights, irrespective of signs. Its
clock is \(1-c\) and its defect a nonzero common scalar
multiple of \(g\), so it preserves the triple and double
multiplicities. The bound there is \(16-i_1\ge7\), hence
\(i_1\le9\).

Exact replay: run `python3 -B check-sdirk10-seven-triple-edge.py` in this directory.

## 5. Both regular end banks have full quadratic rank

In the same seven-clock nowhere-zero chart of §4, the actual
regular rows before the last triple, and those after the first
triple, each have rank four on \(1,c,c^2,g\). Equivalently
the actual prefix through the last triple has \(E_3\)-rank
six in both chronologies. This restricts the interior without
excluding the seven-clock face.

A grade-three polynomial \(f_3(c)+gL_1(c)\) vanishing on the
full triple at \(a\) has \(f_3(a)=L_1(a)=0\), so it is
\((c-a)\) times a grade-two polynomial. On the regular
rows that multiplier never vanishes. Thus a grade-three
relation on the literal prefix through its last triple is
exactly a grade-two relation on its regular rows.

### A regular rank loss gives the same graph throughout the prefix

If the regular \(E_2\) bank loses rank, its grade-two relation
has nonzero scalar trace and the off-fibre test of §4 forces
that trace to be the same quadratic. This uses the actual
prefix through the last triple, not a hypothetical cutoff at
row six. In normalized variables its regular rows thus obey
\(Q_t(1+X)+\nu' Z=0\) as in §4.
The same two-root opening test gives \(\nu'\ne0\).
In particular there is no complete regular double label in
a rank-five prefix: two different defects at one regular
clock would force \(\nu'=0\). Write \(Z=q(X)\) for the quadratic graph.
The same finite opening families from §4 are
now forced, regardless of where the last triple lies.

### The regular graph cannot supply a new fifth or sixth row

With an initial triple, the fourth row is regular and
determined by the exact graph and the \(N\Delta\) equation
of §4. Without an initial triple, the first
three regular pairs interpolate the graph \(f=q\) and the
opening is arithmetic. Substitution into the genuine
\(N\Delta\), \(\Delta=Z-f(X)\), has the factorization
\[
 (N\Delta)(X,f(X))
   =\text{nonzero constant in }u\cdot X(X-u)(X-2u).
\]
Indeed the constant is
\(-2u^3(u-2)(u-1)^2/[3(u^2-2u-1)D^2]\), with
\(D=u^3-4u^2-u+2\); all factors are guarded by
\(u,h,D\ne0\) and nonzero leading coefficient of \(f\).
All three clock roots are old pairs, so the fourth row
must then be the first triple and is determined. In both
situations the actual first four have the three known
regular graph pairs and one triple pair, and \(E_2\) has
rank four.

At a possible regular fifth row, insert \(Z=q(X)\) into the
two genuine grade-three primitive discrepancies from the
edge proof. The strict tap solve from \(E_2\) is affine in
its low read data, and the two comparisons have degree at
most four in \(X\). Each vanishes at the three known
regular clocks: the graph gives their exact old pair, the
old strict taps padded by zeros are the unique low solve,
and give the correct higher outputs. Divide by that exact
three-clock hull. The two remaining linears have nonzero
determinant in every indicated fixed residue factor.
Thus a regular fifth row is impossible. The existing
triple fifth-row comparison then excludes all initial-triple
families; in the no-initial-triple family it fixes the
second triple defect at row five. The existing triple
sixth-row comparison forbids a third triple there.

For a regular sixth row in that last family, the first
five have \(E_3\)-rank five, using the checked five-input
minor. The omitted polynomial direction is exactly
\((X-(t-1))(Z-q(X))\), so every \(E_3\) correction whose
values were read on the first five has a unique induced
evaluation on the entire regular graph. Solve the actual
sixth strict taps from the five fixed grade-three reads.
Apply \(F_5=ZE_3\) to the grade-four inputs \(X^2Z,Z^2\).
Their discrepancies on the graph have degree at most
five; again both vanish at the same three exact old
regular clocks. After dividing by their hull, the
remaining two quadratics keep degree two and are coprime
in both fixed mod-19 factors. So a regular sixth row is
also impossible. All first six rows would have to be in
the graph-or-triple prefix, by the timing bound of §4.
This contradicts rank five. No new free normalized
clock or defect was reduced to a residue field.

The signed-weight transpose applies just as in the edge
proof. For example if the last triple is at row seven,
its four regular predecessors must have at least three
numerical labels; four different labels cannot all lie
on one quadratic defect graph. The corresponding rear
condition holds at first triple row nine.

Exact replay: run `python3 -B check-sdirk10-seven-triple-edge.py --interior`
from this directory. The default run remains the boundary check of §4.

## 6. The seventh-row triple needs four distinct regular clocks

In the same seven-clock, nowhere-zero width-fifteen face, if
\(i_3=7\) the four actual regular predecessors have four distinct
clocks. By the weighted transpose, the four regular rows among
the last seven also have distinct clocks if \(i_1=9\).
These positions themselves are not excluded.

The rank-four test of §5 forbids fewer than three regular labels:
on two labels the scalar quadratic columns have rank at most
two, and \(g\) adds at most one. Consider precisely three labels
on the four regular rows, with one doubled label. The argument
below excludes this remaining possibility using the same
Hermite test and first five actual rows.

Let its regular labels in normalized \(Y=c/\gamma\) be
\(Y_r,Y_i,Y_j\), repeated \(r\) and singleton \(i,j\), and
\(t=a/\gamma\ne0\). The functional
\(\int_0^t(Y-t)f(Y)\,dY\) on \(E_3\) factors through the four
regular rows by the lemma at \(d=3,h=5\). The evaluation
there already has rank four on \(1,Y,Y^2,Z\),
\(Z=2g/\gamma^2\): scalar quadratics interpolate the three
labels, and \(Z\) distinguishes the repeated pair. Thus it is
an honest four-slot functional, with pooled masses \(\beta\),
exact on cubics and killing \(Z,YZ\). For their cubic nodal
polynomial \(H\) write
\[
 H'\!(Y_\theta)\beta_\theta
 =-\frac{t^2}{12}Q_t(Y_v,Y_w),\qquad
 Q_t(v,w)=t^2-2t(v+w)+6vw
\]
where \(v,w\) are the other two labels. This is the degree-two
cardinal integral. The \(Z,YZ\) identities put the pooled
weighted defects on the barycentric line, giving
\(Z_i Q_t(Y_r,Y_j)=Z_j Q_t(Y_r,Y_i)\).
The other necessary condition is \(\int_0^t(Y-t)H(Y)\,dY=0\).

### Common low comparisons

Put \(X=Y-1\), \(N=A/\gamma-I\), and let \(f(X)\) interpolate
\(Z\) at the opening three distinct clocks. Write \(\Delta=Z-f\)
and \(\mathcal Jp=\int_{-1}^{X}p-p\).
Use the four explicit low \(N\)-outputs from §2. For an anchored comparison denote by \(\mathcal N\)
the corresponding evaluation of \(N\) on \(E_2\) polynomials.
Row four obeys \(\mathcal N\Delta=0\) on the actual pair
\((s,v)\). For \(F=X^3\) and \(F=XZ\), let \(F_0\) be its old
quadratic interpolant and let \(Q_0\) interpolate the three old
values \((N F-\mathcal J F)/Z\). If \(\Delta(s,v)\ne0\),
the exact row-five comparison is
\[
 \mathcal N F_0+\alpha\mathcal N\Delta
       -\mathcal J F-ZQ_0-\beta Z\Delta=0,\qquad
 \alpha=\frac{F(s,v)-F_0(s)}{\Delta(s,v)},\quad
 \beta=\frac{(\mathcal N F_0-\mathcal JF)(s,v)/v-Q_0(s)}
                    {\Delta(s,v)} .
\]
Indeed the first four rows have \(E_2\)-rank four, and
\(NF-\mathcal JF\in Z E_2\) by the genuine \(F_4\) cap.
The right side uses \(\mathcal NF_0\) at row four because
\(\Delta\) vanishes on its strict predecessors. At an
already-read clock the comparison polynomial has an
**exact** old-pair factor: the low interpolation at that
pair reproduces the old strict tap row padded by zeros.
When the fresh row-four label repeats at row five, that
division shifts the linear quotient's constant by
\(-\beta(v-f(s))\) relative to the opening-based formula.
The shift is common to the two comparisons, as a multiple
of their respective slopes, so their determinant is unchanged.
A second identical pair of stage coordinates is impossible
by the full \(E_8\) space.

### No triple in the opening

Now all three regular labels are the three opening clocks.
A star cannot repeat its first label: its two singleton
defects agree, forcing \(t=3\), where the cubic moment has
normalized numerator \(-24\). The two star siblings can
be interchanged since their mutual tap is zero.
For each remaining possible repeated label, apply the
resultant in \(t\) to the two Hermite equations. The
primitive reduction of the second equation removes only
guards \(u,h,u-2\) in the applicable opening cases, as checked
in the replay; it does not remove \(u=2\) in an arithmetic
case. The linear subresultant has constant content, and its
\(t\)-coefficient is coprime to each surviving factor. The
linear factors \(u+1\) or \(2u+1\), when present, give \(t=0\)
and are discarded. The exact irreducible degrees are
\[
 \begin{array}{c|c|c}
 \text{opening / repeat index}&\text{degrees}&
           \text{prime for other-than-shared factor}\\ \hline
 \text{star / 2}&5&17\\
 \text{arithmetic / 1}&3,6&23\\
 \text{arithmetic / 2}&3,11&17\\
 \text{arithmetic / 3}&2,3&17
 \end{array}
\]
Thus \(t\) and every candidate row-four read are rational
functions of a root \(u\) of a fixed rational factor.

For each non-shared factor the slope of \(\mathcal N\Delta\)
at the old repeated clock is nonzero, so row four must be
triple. Its slope there determines \(v\) and gives rank four.
The two comparison determinants after division by their
old-pair factors are nonzero both at the triple clock and at
the repeated regular clock, the only two possibilities for
row five. The replay uses a good prime factor of each fixed
**irreducible characteristic-zero polynomial**: all
denominators are defined there, so a nonzero determinant
residue proves a nonzero field element at every conjugate.
There is no reduction of an unknown row-five defect.

On the shared cubic \(4u^3-12u^2-3u+6\) one has
\(t=5u(2u-1)/(2(u-1)^2)\) and the old defect graph is
proportional to \(q_t(Y)=Y^2-4tY/5+t^2/10\).
Again row four is triple by the nonzero repeated-clock
slope, and has \(E_2\)-rank four: \(\mathcal N\Delta\)
on the opening graph is a nonzero constant times its
three old clock factors. Use the genuine grade-three
column \(R=(Y-t)\Delta\), zero before the first regular
repeat. For \(p=(Y-t)q_t(Y)\),
\(Jp=Y(Y-t)^2(5Y-2t)/20\). The pure correction of
\(NR\) divided by \(Z\) takes the old three values
\(Jp(\theta)/q_t(\theta)-(\theta-t)\) and is zero on the
first triple because \(Jp(t)=p(t)=0\).
The quadratic interpolation of the old values already
vanishes at \(t\): since
\(\beta_\theta q_t(\theta)=\text{constant}/H'(\theta)\),
this is just
\[
 \sum_\theta\beta_\theta\,Jp(\theta)/(\theta-t)
 =\int_0^t Jp(Y)\,dY=0 .
\]
The barycentric constant is nonzero by \(q_t(\theta)\ne0\)
and the nonzero total mass, and the displayed quotient is
a cubic. Rank four gives this same quadratic correction,
independent of \(Z\). None of its old values is zero by the
exact cubic gcds. Thus at the old label a regular repeat
would be the old pair, since \(NR\) there is that correction
times the change in \(Z\).

### One triple in the opening

There are just five opening types (swap the star siblings
if needed). Now \(t\) is the opening triple's \(Y\) value.
The two old regular clocks \(A,B\) are known in \(u\).
The nodal integral is linear in the remaining regular
clock \(w\), giving
\[
 w=\frac{t(3t^2-5t(A+B)+10AB)}{5Q_t(A,B)}.
\]
The numerator and denominator have no allowed common
zero (exact univariate gcd, with \(t\ne0\)), so the
division is necessary.

* If the new label \(w\) is repeated, the singleton equation
  fixes a nonzero polynomial in \(u\) using the two old
  defects. After the opening guards its surviving
  polynomials are exactly the four initial-triple
  edge-family polynomials from §4, including
  \(u=2\) in the arithmetic third-triple case, and no
  root in the star first-triple case. The slope at the old
  triple is nonzero on the candidates, so row four must be
  \(w\), and \(\mathcal N\Delta=0\) fixes \(Z_w\). Full
  \(E_2\) rank and the two exact old-factor determinants
  exclude both possibilities for row five. The only rank
  loss is \(u=2\) with third initial triple: all four
  defects are \(1\) and \(N(Z-1)=X(Z-1)\). Every later
  label in the prefix is either the triple or \(w\), both
  with \(X\ne0\), so strict causality keeps \(Z=1\).
  Distinct triple pairs are then impossible.
* If \(A\) is repeated, the singleton equation fixes
  \(Z_w=Z_B Q_t(A,w)/Q_t(A,B)\) (similarly for \(B\)
  repeated). If row four is at \(w\), its known pair
  must pass \(\mathcal N\Delta=0\), giving a nonzero
  polynomial in \(u\). The full-rank candidates are
  excluded by the two old-factor determinants for row
  five. The only rank losses are arithmetic, initial
  triple second, old first label repeated, \(u=1,2\).
  Their four distinct clocks lie on respective affine
  defect graphs. The cubic coefficient of the four
  values \((NX^3-\mathcal J X^3)/Z\) is \(29/4\) or
  \(12/5\), impossible for a correction in \(E_2\) on
  an affine graph.
* If row four is at an old label, it can only be the
  triple or the old repeat label. It must have zero
  \(\mathcal N\Delta\) slope and leaves the nonzero
  distinct defect \(v\) free. In the common comparison
  \(\alpha=\partial_Z F(s,Z)\), and
  \[
  \beta=-\frac{b_F}{v Z_s},\qquad
  b_F=(\mathcal N F_0-\mathcal J F)(s,0).
  \]
  Indeed the known and new read numerators at the same
  clock are values of one affine function of \(Z\)
  with constant term \(b_F\). Thus after multiplication
  by \(v\), each comparison is
  \(vA_F(X,Z)+(b_F/Z_s)Z\Delta=0\), with \(A_F\)
  affine in \(Z\). If row five uses the other old label,
  division by its exact old factor gives two homogeneous
  equations in \(v,Z\), with nonzero determinant.
  If row five is the fresh label \(w\), the two
  comparisons are linear in \(v\) since \(Z_w\) is known.
  Row five cannot repeat row four's old type: it would
  already complete the triple at row five or create a
  third pair at an ordinary double label.
  Their determinant is again nonzero except arithmetic,
  initial triple second, repeat first, \(u=1,2\);
  one comparison in each case then forces \(v=0\),
  forbidden.

The last three bullets use only exact univariate numerator
gcds over the rationals. The stripped factors are literal
nonzero clock differences, nonzero defects, nonzero opening
or Hermite denominators, and rank-loss factors handled
explicitly. In particular no arithmetic denominator is
assumed in a star case. The two exceptional cubic
coefficients and the two forced zero reads are replayed
exactly. No off-grid order, unknown real clock reduction or
unearned nonzero diagonal-tap assumption is used.

Exact replay: run `python3 -B check-sdirk10-seven-triple-edge.py --row-seven-no-initial`
and `python3 -B check-sdirk10-seven-triple-edge.py --row-seven-initial`
separately. The default and `--interior` modes remain the checks of §§4–5.
