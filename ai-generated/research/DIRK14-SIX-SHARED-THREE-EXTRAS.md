# The six-shared DIRK14 chart with a dead numerical zero

**Result.** There is no real ordinary order-14 DIRK tableau of width
20 with exactly twelve zero output weights, exactly six numerical
dead-stage labels all shared with a weighted nonterminal stage
(\(m=e=6\)), a weighted literal forward origin (\(c_1=0,b_1\ne0\)),
and an unweighted stage at numerical zero. The hypothesis is on
weights and clocks, not on zero diagonals. The six-proper-label
mask, dead literal origin, partly shared masks and unrestricted
real DIRK14 remain separate.

The [actual chronology](DIRK14-SIX-SHARED-ZERO-CLOCK.md) gives
\(10\le k\le11\) for the first proper live stage. Take the forward
receiver when \(k=10\) and the reflected receiver when \(k=11\).
The chosen strict prefix has the literal zero and five proper seeded
labels, with three extra sites. In forward an endpoint extra has
clock zero; in reflection it has clock one and zero seed.

| Endpoint extras | Exhaustion of the chosen crop |
| --- | --- |
| 0 | The actual proper-only receiver bank of [§16.4](DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#164-the-orientation-with-at-most-three-extra-sites) excludes both pool alternatives. |
| 3 | The [aligned-proper signed mask](DIRK14-SIX-SHARED-ZERO-CLOCK.md#1-one-extra-clock-no-misaligned-proper-fibre) kills every cubic pool, contrary to the first proper singleton's nonzero cubic and scalar tap. |
| 2 | [One proper double](#two-endpoint-extras-and-a-proper-double) is excluded in both pool alternatives. |
| 1 | [Zero pools](#the-binary-check-with-two-active-axes), [nonzero proper triples and noncyclic doubles](#nonzero-pools-the-proper-triple-and-noncyclic-proper-doubles), and the [cyclic split](#nonzero-pools-the-cyclic-split) are all excluded. |

The earlier [chronology at 4081d1](https://github.com/dzhang314/RKResearch/blob/4081d1d9e8fc65862a0c5c881cb14848be7df9f6/ai-generated/research/DIRK14-SIX-SHARED-ZERO-CLOCK.md)
and [three-extra proof at fcb8dd](https://github.com/dzhang314/RKResearch/blob/fcb8ddeb83cae255abcf6adfc8b175170c760884/ai-generated/research/DIRK14-SIX-SHARED-THREE-EXTRAS.md)
pin the intermediate stages of the proof. Run the
[six-shared replay](dirk14-six-shared-zero-clock-replay.py),
the [split-1237 replay](dirk14-twelve-dead-four-label-lobatto-replay.py),
and `python3 dirk14-twelve-dead-leading-triple-replay.py --six-shared-cyclic`
from this directory. The optional final runner reuses the leading-triple
helpers and leaves its historical default checks unchanged.

## The binary check with two active axes

**Local result.** Use a genuine normalized seven-node receiver of
ordinary real width-twenty DIRK14. The current proper node is \(r\);
the five other proper Lobatto nodes are \(S\); the literal zero is
pure-zero; and the actual current reads of \(F_7\) vanish. The output
word bank and \(f_6=5\) are as in DIRK14-DEAD-WEIGHT-CLOCK-COUNTS
§§16.2–16.4. Suppose that, besides literal zero and five distinct
unit-seeded proper measurement sites, the strict prefix has just
two independent coordinate axes with genuine fourth prefix lifts
and zero raw \(\beta,\mathfrak w\) taps, and a seed-zero spare at
\(\eta\in\{0,1\}\). It is impossible. The axis seeds are arbitrary;
the spare's raw taps need not vanish.

Write \(Y\) for the clock, \(N\) for the primitive, \(g\) for the
seed, \(\Delta q=Nq(Y)g-(Jq)(Y)g\), \(P=\prod_S(X-x)\),
\(H=X(X-r)P\), and
\(\mathfrak w=\beta N-\beta(rI-Y)\).
On each unit-seeded proper measurement, the genuine weights are
\(\beta_x=\omega_x\ne0\), \(\mathfrak w_x=\kappa/H'(x)\ne0\):
they are the seeded scalar pools, since every non-measurement
site on that proper clock has zero raw taps. The endpoint spare
does not contribute to any seeded pool.

Let \(W\) be the proper measurement trace of \(F_5\). It lies
in the hyperplane \(\sum_{x\in S}(x-\eta)\omega_x f_x=0\) by the
true \(\beta(Y-\eta)\) test. Its normal has no zero coordinate.
If \(x,y\) are the first two proper measurements, the marked
\(p=X(X-x)(X-y)\) and \(Xp\) inputs through the second one
vanish except on the two axes: the spare has zero seed. Match
their actual axis inputs with the two true fourth lifts and
advance, then subtract the scalar discrepancy. Thus \(Jp,J(Xp)\)
are genuine fifth reads on \(x,y\), with nonzero determinant
\(-x^3y^3(y-x)^3/120\). So \(\dim W\ge2\).
The true sixth projection has dimension at most three because
the two coordinate axes belong to its kernel; it contains
\(W+XW\). A nonzero invariant subspace of a distinct diagonal
clock contains a coordinate direction, forbidden here. Hence
\(\dim W=2,\dim(W+XW)=3\), and the sixth prefix kernel on the
measurements is precisely the two fourth axes.

Choose \(0\ne\psi\in W\) with \(X\psi\in W\) by the one-dimensional
clock exit. These two profiles are independent. For a true
fifth lift \(z\) of \(\psi\), its clock shift and a fifth lift
of \(X\psi\) differ in the sixth prefix kernel just proved.
Subtract the two actual fourth lifts to see that \(Yz\) itself
has a genuine fifth prefix lift; \(Y^2z\) then has a sixth lift.
Thus the fifth and sixth proper traces are respectively
\(\psi P_1\) and \(\psi P_2\). The latter has dimension three
since premature dependence would make \(W\) invariant.

The true tests \(\mathfrak w(Y-\eta)z,\ \beta(Y-\eta)z,\
\beta Y(Y-\eta)z\) vanish. Use the fifth lift of \(Yz\) for
the first and last test; no arbitrary shifted fifth is paid.
They erase the off-anchor spare and ignore the two axes.
The first test makes the interpolant of
\((x-\eta)\psi_x/[x(x-r)]\) on \(S\) have degree at most three,
by its top divided difference. The other two give its
orthogonality to \(1,X\) for \(t(t-r)\,dt\) on \([0,r]\),
using the true signed degree-four rule in §16.2. Consequently
\[
 \psi_x=\frac{x(x-r)}{x-\eta}\bigl(AQ_2(x)+BQ_3(x)\bigr),
 \qquad
 Q_2=5X^2-5rX+r^2,\quad
 Q_3=14X^3-21rX^2+9r^2X-r^3 ,
\]
with \((A,B)\ne(0,0)\).

Let \(U_3\subset U_4\) be the first three and first four
proper measurement labels, \(P_i=\prod_{x\in U_i}(X-x)\),
\(K_i=XP_i\) for \(i=3,4\). Through the last selected row,
\(K_i(Y)g\) is supported only on the two axes. Matching
it with true fourth lifts and advancing shows that
\(JK_3,JK_4\) on their respective selected labels belong to
\(\psi P_1,\psi P_2\). The short proper primitive guards
(also replayed below) mean each \(JK_i(x)\ne0\) there,
so all used \(\psi_x\ne0\). The top divided differences of
\(JK_i/\psi\) therefore vanish. On clearing only these
nonzero factors, the two homogeneous equations are
\[
 G_i(A,B)=\sum_{x\in U_i}
 \frac{(x-\eta)JK_i(x)}{x(x-r)P_i'(x)}
 \prod_{y\in U_i\setminus\{x\}}\bigl(AQ_2(y)+BQ_3(y)\bigr)=0.
\]
The binary quadratic/cubic Sylvester determinant is nonzero
on all 120 roles for each endpoint at the split place
100279: products \(19643,64691\), respectively. These roles
are six \(r\)'s, five choices of omitted label from \(U_4\),
and four omissions from \(U_4\) for \(U_3\); order internal
to each subset is irrelevant. The primitive read product is
39370. All basis/clock differences and integration denominators
are units, and the usual finite-free ordered Lobatto algebra
of §13 upgrades the exact split checks to actual real tuples.
A common projective point, including \(A=0\), made every
degree-four homogeneous Sylvester column vanish there; hence
the determinant test also covers degree drops. No generic
nonzero mode coefficient is divided.

**Three-extra application, one endpoint plus two proper.**
Use the adjacent \(m=e=6\), living literal origin,
dead numerical zero chart once its actual \(k=10,11\)
cutoffs are established. Choose forward for \(k=10\) and
reflection for \(k=11\); the chosen crop has three extra
sites beyond its literal zero and five proper labels.
Assume exactly one is at the endpoint \(\eta\) and two are
proper, and that its true cubic pools are all zero.
The endpoint seed can be zeroed by subtracting the literal
forward-zero coordinate in forward (all its pure reads are
zero there); in reflection it already is zero at unit.
Originally the first two distinct proper rows are seeded
and the first has nonzero cubic. Every proper singleton
has zero cubic, so activity is restricted to the extra
proper labels and the endpoint. On each active block the
raw \(\beta,\mathfrak w\) pools kill its cubic, by the
assumption and three true marked \(\mathfrak w\) tests,
respectively. Concentrate each cubic on its earliest
nonzero site by a causal same-clock shear, carrying the
seed and both raw rows. It is then an actual dirty axis
with zero raw taps.

* Two active proper blocks leave exactly two independent
  fourth axes from \(d,Yd\), five proper measurements, and
  the one seed-zero endpoint spare. Apply the local gate.
* If exactly one proper label and the endpoint are active,
  the two actual fourth axes instead include the unseeded
  endpoint coordinate. The one spare is proper. The
  existing §16.9 proof applies verbatim after omitting the
  dirty axes from its measurements: it uses only their
  genuine fourth lifts in fitting marked inputs, the two
  zero raw taps on each, the sixth dimension cap and
  unchanged five proper geometry labels. In particular
  both exact cases use only proper \(t\) roles; no endpoint
  substitutes for a proper measurement.
* Three active blocks leave all five proper measurements
  and three dirty axes, one the seed-zero endpoint. Their
  \(d,Yd,Y^2d\) span is genuine grade at most five.
  The nonzero fifth case of §16.7 uses only that span to
  fit hull inputs and the five proper measurements, so
  its 30-role Cramer check applies. Its zero fifth case is
  even shorter: the first proper measurement would need
  three earlier distinct seeded dirty inputs by the short
  degree-four scalar hull, whereas the endpoint axis is
  unseeded.

Thus in the stated one-endpoint/two-proper **zero-pool**
chosen crop there can be only one active numerical cubic
label, necessarily proper. This does not exclude that
one-active case, nonzero cubic pools, the two-endpoint
distribution, or the adjacent \(m=e=6\) chart generally.

## Zero cubic pools with one active abscissa

**Scope.** Use the actual three-extra receiver in the real width-twenty
ordinary order-14 \(m=e=6\), live-literal-origin, dead-numerical-zero chart:
forward at physical ten or reflected at physical eleven, after
[the forward proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md) and [the reflected proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md#reflected-bound-at-least-three-later-dead-stages). Suppose exactly one extra is at the endpoint
\(\eta\) (forward \(0\), reflected \(1\)), the other two are proper,
all six numerical cubic pools vanish, and only one numerical clock
has any nonzero physical cubic read. This crop is impossible.
The independently verified ENDPOINT-SPARE-TWO-AXES proof treats two
or three active blocks under the same one-endpoint inventory. No
nonzero-pool branch is claimed here.

### The actual bank and small-kernel exits

Use the same \(N,Y,g,r,S,P,H,\omega,\kappa,\beta,\mathfrak w\) and grades
as the adjacent proofs, with \(P=\prod_S(X-x)\), \(H=X(X-r)P\).
Write \(d=\Delta X^2\). The literal origin and the actual current
\(r\) are pure-zero through grade seven. Use the actual strict-prefix restrictions; the sixth rank is
at most the full \(f_6=5\). In original physical
chronology the first two proper sites \(u,v\) are seeded and distinct
and \(d_u/g_u=u^3/6\ne0\). Thus the sole active clock is proper \(u\).
Its raw \(\beta,\mathfrak w\) pools kill the cubic. Causally concentrate
\(d\) on its first head, carrying \(N,g\) and both rows. The resulting
coordinate head \(e_u\) has a genuine third lift and both raw taps zero.

The endpoint spare \(s\) is unseeded in reflection. In forward, subtract
the literal-zero seed coordinate from it by a causal same-clock change;
this changes neither pure reads (the literal origin is pure-zero) nor
any other seed. After removing the dirty head from the measurement
list, there is just one remaining double at a proper \(t\). Concentrate
its \(\beta\)-tap at the latest nonzero raw tap and normalize all five
proper measurement seeds to one. Write \(j\) for the other proper
\(t\)-coordinate and \(\gamma=g_j\). Its raw \(\beta_j=0\);
\(\mathfrak w_j\) may be zero or nonzero. These are similarities of
the actual word data, not new ordinary tableaux.

The proper fifth geometry \(W\) is in the hyperplane
\(\sum_S(x-\eta)\omega_x f_x=0\), by the true masked \(\beta\) test.
Its normal has no zero coordinate. A nonzero fourth proper trace
has at least three supporting labels by the two true
\(\beta(Y-\eta),\beta Y(Y-\eta)\) tests. Such a trace exists: at the
first two distinct seeded proper nonaxis sites \(x,y\), the marked
\(p=X(X-x)(X-y)\) input through the second one is supported only on
\(e_u\); both \(Jp\) reads are nonzero by the proper half guard,
and they are true fourth reads after matching that real third input.
At most one of these two sites can be the proper spare. Thus both
clock shifts of some nonzero fourth trace give three genuine measured
sixth directions.

Since \(d\) is invisible on the measurements, their sixth rank is
at most four. A four-dimensional \(W\) would fill its hyperplane
and advance to five. If \(\dim W=3\), then \(W+XW\) has dimension
four and the exact sixth kernel on measurements is \(\mathbb R d\).
There is a chain \(\psi,X\psi,X^2\psi\) spanning \(W\): successive
clock preimage intersections lose at most one dimension, and
premature dependence gives an invariant space containing a coordinate
axis. Taking a true fifth lift \(z\) of \(\psi\), its first and second
clock shifts have true fifth prefix lifts, since their differences
from lifts with the same geometry lie in that sixth kernel. Thus
the whole sixth prefix is \(d\) plus \(zP_3(Y)\), with real read
identities; it is not merely a fifth measurement comparison.

If \(\mathfrak w_j=0\), proper reads are aligned at all labels.
In the rank-three chain, the three true \(\beta(Y-\eta)\) tests
on those fifth lifts give \((x-\eta)\omega_x\psi_x=L(x)/P'(x)\)
for affine \(L\). The two true \(\mathfrak w(Y-\eta)\) tests on
\(z,Yz\) give the two cofactor cancellations for \(L/U_x\),
\(U_x=\omega_xH'(x)\), so its interpolant has degree at most two.
The fixed-sign Gram in [the forward proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md) §1 kills it. Hence this
aligned case has \(\dim W\le2\).

Whenever \(\dim W\le2\), fourth geometry has rank one (rank two
would be an invariant \(W\)). If there is no invisible fifth
except \(d\), the fourth/fifth prefixes are exactly
\(\langle d,Z\rangle,\langle d,Z,YZ\rangle\), \(Z=Ne_u\).
Indeed original leading \(v\) gives the actual nonzero
after normalizing its nonzero seed, \(Z_v=-v^3/[6u(u-v)]\), so \(Z\) is not invisible, and its
two proper modes are independent. The genuine small typed test
of §16.10 / §15.25 applies unchanged: for an intervening unseeded
endpoint or spare, at most three earlier distinct seeded labels
give zero scalar pools; with four labels \(0,u,v,w\) before the
third distinct seeded nonaxis proper clock, the genuine
\(X(X-v)(X-w)\) comparison differs from
\(D_4/Z=u(u-v)(2u-v)/2\) by the pinned \(w\ne v/2\) guard.
Thus these rows have zero \(Z\)-input. Normalize nonzero spare
seeds; the same-label typed comparison then earns equal scalar
and \(Z\) input pooling before the third distinct label. The
actual current diagonal is included in the old 1260-role check.

If \(\mathfrak w_j=0\) and both raw endpoint taps are zero, the
full aligned fourth Gram would give zero geometry, already
impossible. Otherwise the single possible invisible axis besides
\(d\) is \(e_j\), because a nonzero raw endpoint tap kills its
coordinate in the geometry kernel. A genuine fourth lift of
\(e_j\) is excluded by the endpoint-spare binary gate: both removed
axes are true fourths with zero raw taps. If \(e_j\) does not lift
at fifth, use the typed test just discussed. The fifth-only
\(e_j\) case is addressed below.

For \(\mathfrak w_j\ne0,\ \dim W\le2\), a nonzero \(\beta_s\)
forces both spare coordinates zero in the invisible fifth by the
true \(\beta,\mathfrak w\) tests. If \(\beta_s=0,\mathfrak w_s\ne0\)
a nonzero invisible fifth beyond \(d\) would need both \(j,s\)
reads, whose distinct clocks make its first shift independent.
Those two invisible sixth directions and \(d\), together with
three measured sixth directions, exceed five. If both endpoint
raw taps vanish, the only possible invisible axis besides \(d\)
is \(e_s\). A true fourth \(e_s\) is excluded by the independent
proper-pair case of §16.9 (its two axes \(d,e_s\) are genuine
fourths); a true fifth-only \(e_s\) is excluded by the final
last-column case of §16.10. In the latter proof remove the actual
\(d,e_s\) inputs first, so its entire passive crop and its raw
\(t\) tests use only proper roles; the endpoint axis's own
clock never enters those formulas. These transplants use
the stated true grades, not full ranks after a fold. When
there is no invisible fifth use the same typed test.

### One passive word identity for the two remaining rank cases

Remove the indicated coordinate inputs from the strict prefix
**only for reading a submatrix**: both \(e_u,e_j\) in the aligned
fifth-only case, just \(e_u\) in the unaligned rank-three case.
Let \(N_*\) be the passive submatrix and \(G(p)=p(Y)g\) on its
kept coordinates. Choose a genuine fifth \(z\) with zero reads
on the removed axes. The passive sixths are \(zP_m(Y)\), with
\(m=2\) in the aligned case and \(m=3\) in the rank-three case.
In the first case take \(Z=Ne_u\) and subtract its two axis
reads; \(z,Yz,Y^2z\) have genuine grades at most five, five,
six, respectively, since both removed coordinates are
clock-local and have fifth lifts. Their measurements are
independent by the fourth support test. In the second case
use the true chain already proved, including fifth \(Yz,Y^2z\).

For every \(\deg p\le5\),
\[
 N_*G(p)=G(Jp)+q_p(Y)z,\quad \deg q_p\le m.
\]
Match the actual marked inputs on removed coordinates with their
genuine at-most-fifth lifts before advancing, and subtract the
true scalar-discrepancy column. This is an actual sixth, so
restrict to the passive space. Also \(N_*q(Y)z=q_*(Y)z\) for
\(\deg q\le1\) in the aligned case or \(\le2\) in the rank-three
case: the relevant \(q(Y)z\) already has a genuine fifth lift
and zero axis reads. No scalar seed or operator is changed
by this submatrix argument. Its last-column zeroes are just
original lower triangularity on kept physical coordinates.

#### Aligned fifth-only proper axis

The passive sites are literal zero, five proper measurements,
and the unseeded endpoint spare. Put \(\psi_x=z_x\) at the
proper measurements. Here \(z_s\ne0\): if the original fourth
\(Z\) vanished at \(s\), the full aligned fourth Gram applied
to \(Z\) would kill its nonzero geometry. Subtracting the
invisible axes did not affect \(s\). The genuine
\(\mathfrak w(Y-\eta)Z,\beta(Y-\eta)Z,\beta Y(Y-\eta)Z\)
tests give exactly
\[
 (x-\eta)\psi_x=x(x-r)Q(x),\qquad
 Q=AQ_2+BQ_3
\]
with the degree-two/three polynomials of §16.2. This is the
same single masked fourth trace as in the binary gate.

If the last passive site is a proper measurement \(\xi\), its
column is \(G(L_\xi)=e_\xi\), for the degree-five cardinal on
\(\{0\}\cup S\). At the earlier unseeded endpoint the column
vanishes, giving \(q_{L_\xi}(\eta)=0\) since \(z_s\ne0\).
On the four earlier proper measurements this forces
\[
 JK_\xi(x)=x(x-r)Q(x)\ell(x),\qquad \deg\ell\le1,
 \quad K_\xi=X\prod_{y\in S\setminus\{\xi\}}(X-y).
\]
The cardinal normalization and sign are absorbed in \(\ell\).
On any three-element \(T\) of those four, the homogeneous
quadratic
\[
 \sum_{x\in T}\frac{JK_\xi(x)}{x(x-r)P_T'(x)}
           \prod_{y\in T\setminus\{x\}}Q(y)
\]
must vanish. This follows by substituting the equation and factoring
the common product, even if some \(Q(y)=0\). The split-1237
binary resultant of two such tests is nonzero in all 30 roles,
product 731.

If the last passive site is \(s\), interpolate \(V(0)=0\),
\(V(x)=\psi_x\) on the five proper labels, with degree at most
five. Then \(z-G(V)=z_s e_s\). Reading its advance at the
earlier proper sites gives \(JV(x)=q_2(x)\psi_x\) with
\(\deg q_2\le2\). For any four of the proper labels multiply
the top divided difference out as above, using each \(JV(x)\)
linear in \(A,B\) and the product of the other three \(\psi_y\).
The resulting homogeneous quartics have nonzero binary
resultant in every role (six \(r\)'s per endpoint, products
1184,168). Neither test divides a mode or assumes its leading
coefficient does not drop.

#### Unaligned rank-three proper geometry

This is the only remaining rank. The true
\(\beta(Y-\eta)\) tests on the three fifth lifts give
\[
 (x-\eta)\omega_x\psi_x=L(x)/P'(x),\qquad\deg L\le1 .
\]
The actual \(\mathfrak w(Y-\eta)(Y-t)z\) test is paid by those
very same lifts. The two factors remove the extra proper fibre
and endpoint. Thus \(L\) is proportional to \(C_0X-C_1\), where
\(C_i=\sum_{S\setminus\{t\}}x^i/(U_xP_{S\setminus\{t\}}'(x))\)
are the existing cofactor constants of [the forward proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md)/[the reflected proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md#reflected-bound-at-least-three-later-dead-stages).
Scale \(z\) to use \(M=C_0X-C_1\) exactly and put
\(\Theta_x=(x-\eta)\psi_x=M(x)/[\omega_xP'(x)]\).
All those values are nonzero. The true \(\beta z=0\)
gives \(\beta_s z_s=M(\eta)/P(\eta)\ne0\) by the same
cofactor identity, since \(\beta_j=0\). In particular this
rank is impossible when \(\beta_s=0\).

The typed proper contrast
\(\delta=z_j-\gamma\psi_t\ne0\). Otherwise this particular
\(z\) has aligned proper pools; the two paid
\(\mathfrak w(Y-\eta)\) tests on \(z,Yz\), with the three
\(\beta(Y-\eta)\) tests on the fifth lifts, would kill \(L\)
by the signed Gram just used in the aligned rank cap.
The contrast produces a sixth-clean seeded \(t\)-site no
later than the second \(t\)-site (if the earlier \(z\)-read
is zero it is already seeded and clean; otherwise causally
subtract the earlier z-mode read from the later).
Its dirty head tap is zero by its true fourth primitive
\(Ne_u\). Exact degree-five scalar integration at that
clean site needs all four other proper measurement labels
earlier, else the genuine seeded hull of degree at most
five has nonzero proper primitive. The endpoint is unseeded.
Thus the second \(t\)-site is last among proper passive sites.
If the endpoint is earlier, that last site cannot be the
raw-\(\beta\)-zero \(j\): the true \(\mathfrak w_j\) would
vanish by last-column support (only the receiver could
contribute, by \(\beta_j=0\)). Undo the cleaning. The last
passive site is therefore either \(s\) or the proper
measurement at \(t\).

If \(s\) is last, let \(\ell_i\) be the coefficient of
\(X^5\) in the degree-five interpolant on \(\{0\}\cup S\)
of the values zero at 0 and \(x^i\psi_x\) at proper \(x\),
for \(i=0,1\). Set \(R=\ell_1-\ell_0X\) and interpolate
\(V(0)=0,\ V(x)=R(x)\psi_x\); its fifth coefficient is zero,
so \(\deg V\le4\). The guarded value \(R(\eta)\ne0\)
is the same proper leading functional on \(\Theta\).
Then
\[
 (Y-t)\big(R(Y)z-G(V)\big)=(\eta-t)R(\eta)z_s e_s
\]
on passive coordinates. Both the mode multiplier and scalar
polynomial \((X-t)V\) are paid in the common submatrix identity.
Earlier proper reads therefore require \(J((X-t)V)/\psi\)
to interpolate in degree at most three on all five proper
labels. The exact top divided difference is nonzero.

Otherwise the last passive site is the proper measurement at
\(t\). If \(\gamma=0\), its column is \(G(L_t)\). At the
earlier endpoint and at the unseeded \(t\)-spare, where
\(z_j=\delta\ne0\), the lower-triangular column gives
\(q_{L_t}(\eta)=q_{L_t}(t)=0\). Hence on the four other
proper measurements \(JK_t/[(x-t)\Theta_x]\) is affine,
with \(K_t=X\prod_{y\in S\setminus\{t\}}(X-y)\). Its exact
second divided difference already fails.

If \(\gamma\ne0\), put \(b=(t-\eta) z_j/\gamma\); choose
\(p(0)=0,\ p(t)=b,\ p(x)=\Theta_x\) at the four other
proper measurements. Then \(G(p)-(Y-\eta)z\) is a nonzero
multiple of the last coordinate by \(\delta\ne0\).
Its earlier endpoint read forces the common cubic multiplier
to vanish at \(\eta\). Thus at the other four proper nodes
\(Jp/\Theta\) must interpolate a quadratic \(q\), and
the earlier seeded \(t\)-spare imposes \(Jp(t)=bq(t)\).
Write \(p=p_0+bL_t\) with \(p_0(t)=0\). The nonzero linear
pivot of the top divided difference on the four other nodes
fixes \(b\); the last equation then fails. No division by
\(b\) or by the diagonal of the final measurement is used.

These three scalar tests take 30 \((r,t)\) roles at the
same split prime 1237: unseeded-pair residual 221, seeded-pair
linear pivot 225 and residual 344, last-endpoint residuals
977 and 528 with common \(R(\eta)\) guard 31 (all products).
All denominators are guarded by the monic split place;
the binary resultants retain projective points even when a
leading coefficient drops. The exact small replay uses the
existing cardinal, determinant, root and primitive functions.

Together these cases exclude the indicated one-active zero-pool
crop. With the previously checked two/three-active transfer,
this closes the entire zero-pool alternative for the chosen
one-endpoint/two-proper three-extra crop, not any nonzero-pool
case, unshared mask, or unrestricted stage-count interval.

## Two endpoint extras and a proper double

**Local scope.** In the \(m=e=6\) live-literal-origin,
dead-numerical-zero twelve-dead DIRK14 chart, take its
true three-extra crop: forward for first proper index ten
or reflected for index eleven. If exactly two extras are
at the endpoint clock \(\eta\) (forward zero, reflected
unit) and the other makes one proper double \(t\), the
crop is impossible. This exclusion covers both zero and
nonzero cubic pools. It does not cover one endpoint
extra and two proper extras, or four-extra crops.

Use the actual seven-node bank, true \(F_7\)-clean current
proper receiver \(r\), and first two original proper seeds
of [the forward proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md) and [the reflected proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md#reflected-bound-at-least-three-later-dead-stages) proofs.
On the reflected endpoint every extra seed is zero;
on the forward endpoint any polynomial hull used below
has the factor \(X\). Thus the endpoint extras never
supply a marked scalar input to those hulls. The literal
zero pure read is zero in either orientation. Keep
\(\beta,\mathfrak w,H,P,U_x,C_j,T_d\) as there, with
cofactor denominator \((X-\eta)P\).

### Zero cubic pools

The only active proper block is \(t=u\) (first proper).
The two true masked \(\mathfrak w\) moments isolate
the proper and endpoint cubic pools. Clear the proper
copy causally and normalize the clean proper seed
to one, so on proper geometry both raw rows are the
true seeded cardinal rows and both annihilate the
proper dirty head.

If the endpoint cubic is active, clear it at its
later endpoint copy. The actual two cubic axes at
\(u,\eta\) have independent grade-four lifts via
\(d,Yd\), and both raw rows ignore those axes.
Proper fifth geometry has rank at least two from
the actual first-two proper readings of
\(Jp,J(Xp)\), \(p=X(X-x)(X-y)\): there are no
endpoint marks, and the two true fourth lifts fit
the dirty inputs. Apply the binary quadratic/cubic
gate of [the binary check above](#the-binary-check-with-two-active-axes),
whose masked proof only needs endpoint scalar marks
zero, not the forward endpoint's actual seed zero.
Every proper role and exact product in its
100279 checker is identical.

If the endpoint cubic is zero, there is only the
proper dirty axis. Both endpoint raw rows cannot
both ignore all extras, else the full fourth Gram
kills the singleton \(v\)'s actual nonzero fourth.
The same rank-three cyclic-triple argument of
[the forward proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md) §2, with \(\beta(Y-\eta)\) and the two
true \(\mathfrak w(Y-\eta),\mathfrak w Y(Y-\eta)\)
lifts, bounds fifth proper geometry by two, fourth
by one. The true \(Z=N e_u\) generates the fourth
geometry, and \(Z,YZ\) span the fifth geometry.
If there is no invisible fifth beyond \(d\), the
same small typed 1260 argument applies. In forward
coordinates subtract the literal-zero seed from both
zero copies to make them seed-zero; pure reads,
proper seeds, and causal response are unchanged. For
every intervening zero-seed row the old three-label
zero moments or four-label \(X(X-v)(X-w)\) comparator
prove its \(Z\)-input is zero, as in [the forward proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md) §2.

Otherwise take an actual fifth invisible \(e\)
beyond \(d\), adjust by \(d\) to support it only
on the two endpoint extras. The sixth proper
trace is \(\operatorname{span}(Z,YZ,Y^2Z)\): the
two actual axes \(d,e\) limit it to three
and the three displayed reads are independent.
In fact the two proper \(\beta(Y-\eta)\) moments
preclude a nonzero fourth trace with at most
two supporting labels. Use the same binary gate:
the axis with a true fifth (not necessarily
fourth) lift already lies in the sixth kernel,
and all selected integral hull inputs on its
endpoint support are zero. The only dirty nonzero
scalar input is on the proper head, with a true
fourth lift. Thus the genuine first-three fifth
and first-four sixth integral probes and the
homogeneous 120-role check from that gate are
unchanged. This covers the zero-pool cases.

### Nonzero cubic pools; no early extra proper input

The affine cofactor and scalar mask in [the forward proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md)
§2 / [the reflected proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md#reflected-bound-at-least-three-later-dead-stages) §1 do not count copies within a
masked fibre. Thus \(M\) is a nonzero multiple of
\(C_0X-C_1\), nonzero at each supported numerical
label by the corresponding existing guards. The
proper \(t\)-cubic two-vector is not proportional
to its seed, else proper pools align and the
signed Gram of [the forward proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md) §1 kills \(M\).
The same extra-fifth proof now has two possible
outcomes. Either \(F_5=K_5\), or the extra true
fifth after a quadratic correction is a single-clock
eigenvector supported at the endpoint: a proper
singleton is invalid, and an eigenline at \(t\)
would align its two raw rows. The nonzero
resonant constant cofactor is still excluded by
\(C_0\ne0\). If the extra is present,
\(F_6=K_6+\mathbb R e\) with \(e\) supported on
the endpoint (clock confinement, no single
physical coordinate assumption). Thus every
fourth, fifth and sixth **proper** read has the
cyclic polynomial form of degrees at most
one, two and three, respectively. In particular
all proper \(D_4,D_5,Nd,N(Y-\eta)d\) ratios
have their old degrees; neither endpoint read
is assumed to obey those ratios in the noncyclic
case.

As before a clean proper \(t\) mate has nonzero
seed and all fifth reads zero by causal clearing.
A seeded \(t\) followed by its dead copy therefore
cannot have that copy before the fourth distinct
seeded proper label, by the pinned degree-four
hull. This covers the forward case; even if the
first proper \(t\) had zero cubic, it would itself
be clean and could not precede that cutoff.
In reflection a seed-zero \(t\) before its seeded
mate has nonzero cubic. Both original physical
\(u,v\) are seeded. If the extra \(t\) is before
the third seeded proper \(w\), then
\(D_4(t)/d_t=u+v\) using the actual seeded
positive inputs \(u,v\), independent of any
earlier endpoint sites. The [the reflected proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md#reflected-bound-at-least-three-later-dead-stages) 360/34362
guard excludes this. If it is between \(w\) and
the fourth seeded proper \(x\), then \(u,v,w\)
are all singleton. Divide the positive scalar
moment equations 1,2,3 at the unseeded \(t\)
by its nonzero \(d_t\); the right sides are
\(0,1,A_1(t)\). These determine \(D_5(t)/d_t\)
from the three actual positive taps. It must
equal the actual quadratic ratio from
\(u,v,w\), which fails on all 720 proper roles
at 100279, product 28246. No endpoint \(Nd\)
read or endpoint cubic activity is needed for
this latter ingress guard. Thus there is
no extra proper input to the first four
distinct seeded proper rows in either orientation.

### Cyclic fifths use the previous three probe orders

If \(F_5=K_5\), choose the first endpoint extra
\(s\) with nonzero actual \(d_s\); one exists
by \(T_d(\eta)\ne0\). All earlier same-endpoint
extras have zero cubic, so they contribute
nothing to an \(Nd\) test before \(s\).
All endpoint extras are erased in
\(N(Y-\eta)d\), and none contribute to the
positive scalar moments. The three probe
chronologies of [the forward proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md) §4 when \(\eta=0\),
or [the reflected proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md#reflected-bound-at-least-three-later-dead-stages) §3 when \(\eta=1\), are therefore
exactly the old equations with the same
one unknown and actual diagonals. The
endpoint's own positive moments at \(s\)
are divided by its nonzero cubic; this
normalization is unchanged even if
another endpoint site is present.
Those already audited exact checks exclude
the cyclic fifth possibility.

### Proper cyclic sixths handle the remaining eigenline

Let \(u,v,w,x,y\) be the five proper seeded
labels in chronological order, no extra proper
input through \(x\). The cubic on proper
singletons follows the affirmed cofactor.
If \(t=u\), the one scalar \(z\ne0\) is
its pool scale with \(d_u\) known; otherwise
the singleton \(u\) fixes the scale and
the first \(t\) read is the only possible
unknown. The first \(t\) read is nonzero
if among \(u,v,w\). If \(t=x\) it is
allowed to be zero until the first test
below, whose guarded constant excludes it.

Use the same true positive scalar cardinal
solves through \(u,v,w,x\) as mixed-nine §4,
with moments through 1,2,3,4 respectively.
They compute the true \(\Delta X^3,\Delta X^4\)
ratios (affine and quadratic) and the
true fifth \(N(Y-\eta)d\) ratio (quadratic)
on the appropriate initial rows. The
first residual is
\[
 N(Y-\eta)d(x)
   -d_x\,\operatorname{Interp}_{u,v,w}
       (N(Y-\eta)d/d)(x).
\]
Its actual taps on endpoint ghosts contribute
zero; its coefficient at the proper current
diagonal is included. If \(t=y\), this is a
constant and suffices. If \(t=x\), it
contains no division by \(d_x\), and its
nonzero constant term rules out \(d_x=0\).

The true \(\Delta X^5\) and
\(N(Y-\eta)(Y-t)d\) are grade six, with
cubic ratios on the proper reads in this
case. The positive taps through \(x\)
determine those ratios by interpolation
on \(u,v,w,x\). At \(y\), the actual scalar
equations through degree five (using the
true \(\Delta X^5\) ratio) determine the
positive **seeded pools** of its taps on
the five proper clocks. These need not
be individual taps at the proper
double. The true shifted pure ignores
every endpoint and every proper \(t\)-input,
so its actual value at \(y\) uses only
the singleton-proper taps from that
solve. Compare this value with the
predicted cubic ratio times \(d_y\).
No shift of an unearned seventh grade
and no omitted current diagonal occurs.

The common replay suffix uses the verified
100279 coefficient helpers. Its first
residual has exponent bounds \(0..2\)
if \(t=u,x\), \(-1..1\) if \(t=v,w\),
and is a constant for \(t=y\).
Indeed the taps through \(x\) are linear
in \(1,d_x,d_x/d_v,d_x/d_w\), and likewise
through \(w\) with no \(d_w\)-denominator.
The cubic ratios at each already seeded
row are allowed only where that row's
nonzero \(d\) was justified. The pivot
constant and leading terms are units in
all roles after multiplying by \(z\)
only for \(t=v,w\). Reduce the second
residual in that monic quadratic quotient;
its multiplication image spans the
whole quotient in every role. The
usual split-place finite-free lift
gives the exact real exclusion, including
all admissible scales. The suffix checks all
3600 ordered roles for each endpoint,
plus the early proper fifth 720/28246
guard. The binary gate used in the
zero-pool case is the separately
audited binary checker above;
there are no duplicate binary checks
or changed earlier exact receipts.

Thus the stated two-endpoint/one-proper
three-extra distribution never occurs.

## Nonzero pools: the proper triple and noncyclic proper doubles

**Local scope.** Same true three-extra proper receiver bank of the
adjacent \(m=e=6\), live-literal-origin, numerical-zero-dead chart.
There is one endpoint extra (forward clock \(\eta=0\), reflected
clock \(\eta=1\)) and two proper extras, either at one tripled
label or two doubled labels. The actual cubic pools are nonzero.
We exclude the whole proper-triple distribution, and exclude a
noncyclic fifth prefix in the split-two-doubles distribution.
The latter's cyclic fifth case remains open here.

Use the actual pure-zero literal origin and seventh-clean proper
receiver \(r\), five other proper labels \(S\), the seeded
\(\beta,\mathfrak w\) rows, and \(H,P,U_x,\kappa\) as in
[the forward proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md) and [the reflected proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md#reflected-bound-at-least-three-later-dead-stages). The cubic \(d=\Delta X^2\) has
pools \(M/[(X-\eta)P]'\) for affine \(M\ne0\). If there is
one proper exceptional fibre \(t\), or all other proper
fibres have aligned cubic pools, the true test
\(\mathfrak w(Y-\eta)(Y-t)d\) forces
\(M\) proportional to \(C_0 X-C_1\) for
\[
 C_j=\sum_{x\in S\setminus\{t\}}\frac{x^j}{U_xP_{S\setminus\{t\}}'(x)}.
\]
Both constants and the needed numerator values are
guarded in the existing exact replays. Aligning all
proper cubic pools is impossible by [the forward proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md) §1,
even if the endpoint's raw rows do not align.

### A genuine eigenline, not a generic fitted fifth

Write \(K_j=\langle d,Yd,\ldots,Y^{j-3}d\rangle\).
At least five numerical pools are nonzero, so the
Krylov ranks here are literal. If \([X]M\ne0\),
\(\beta Y P_3(Y)d=0\) for a genuine fifth forces
\([X^3]P_3=0\), by the cofactor top coefficient.
If \(M\) is constant and \(Y^3d\) had a fifth
lift, all degree-at-most-three masks on it
are paid in the \(\mathfrak w\) test. Use
\((Y-\eta)(Y-t_1)(Y-t_2)\), taking for \(t_2\)
any other proper label if only one proper
fibre is exceptional. At the three remaining
proper singleton labels the endpoint and the
two proper factors cancel exactly to the
existing nonzero two-proper quadratic
mask (proper 60/968 at 1237). Hence again
\(F_5|_{\rm pre}\cap K_6=K_5\).
In particular an extra fifth also lies
outside \(K_6\).

Thus in the noncyclic case \(K_6,w\) fills
the actual sixth (globally as well as on
the prefix). Its true relation is
\((Y-\lambda)w=Q_3(Y)d\). Divide \(Q_3\)
by \(X-\lambda\) and subtract the quadratic
multiple of \(d\) to get a genuine \(w'\)
with \((Y-\lambda)w'=q_0d\). The actual
pool identity (degree at most four on
six distinct sites) is
\((X-\lambda)R= q_0 M\), with \(R\) the
cofactor numerator of \(w'\).
If \(q_0\ne0\), \(M\) has root \(\lambda\)
and \(R=q_0[X]M\) is a nonzero constant.
Now the first *three* clock shifts of
\(w'\) have fifth lifts: use its relation
and \(d,Yd,Y^2d\in F_5\).
Thus the same cubic mask
\((Y-\eta)(Y-t_1)(Y-t_2)\) is indeed paid
on \(w'\), killing the constant cofactor
by the same proper scalar guard. This
cost is not paid on an arbitrary fifth
nor on an arbitrary third shift of \(d\).
Consequently the noncyclic direction is
a genuine one-clock eigenline \(e=w'\).
Its only possible clocks are the
anomalous labels because a singleton
proper \(\beta\) tap is nonzero.

An endpoint eigenline is impossible:
it is supported on the sole extra at
\(\eta\) (the literal zero read is zero).
It forces \(\beta_s=\mathfrak w_s=0\)
there, and hence \(M(\eta)=0\).
After cancellation of \(X-\eta\) the
proper cubic pools are a nonzero
constant cofactor on \(S\).
The paid ordinary quadratic proper
mask \((Y-t_1)(Y-t_2)\) now kills them:
the endpoint contributes zero by
its raw \(\mathfrak w_s=0\).

### The same scalar fifth kills both proper placements

First suppose the proper exceptional fibre \(t\)
is tripled. The two raw rows on \(g,d\) there
are independent: if their determinant were
zero, the cubic pool would align at \(t\)
along with every proper singleton, which is
impossible by the signed Gram. They both
kill the nonzero eigenline \(e\) at \(t\).
Hence \(g,d,e\) on this three-site fibre
are independent. Set \(v=(Y-\eta)(Y-t)d\).
It is a genuine fifth, and a seeded scalar
profile \(f(Y)g\): interpolate \(f\) at
\(\{0\}\cup S\) by
\[
    f(0)=f(t)=0,\qquad
    f(x)=\frac{M(x)}{\omega_x P_{S\setminus\{t\}}'(x)}
                 \quad(x\in S\setminus\{t\}).
\]
The equality holds also at all actual
extras: at the proper fibre and the
endpoint \(v\) is zero; the endpoint's
seed is zero in reflection, and in the
forward case \(f(0)=0\). Therefore
\(N v-\Delta f=(Jf)(Y)g\) is a genuine
sixth. At \(t\) its read must be in
\(\langle d,e\rangle\), forcing \(Jf(t)=0\).
The exact 30-role guarded integral
below contradicts this.

If the proper repeats are distinct and the
eigenline is on \(t_1\), its two physical rows
force raw \(\beta,\mathfrak w\) proportional
there, so that proper cubic aligns. The
remaining proper anomaly \(t=t_2\) fixes
the same affine \(M\) by the quadratic mask.
On \(t_1\), \(g,e\) are independent by
the nonzero seeded scalar pool and
\(\beta e=0\). Thus \(d=\mu g+\delta e\)
on that fibre, with \(\mu=T_d(t_1)/\omega_{t_1}\).
Subtract \(\delta(t_1-\eta)(t_1-t)e\)
from \((Y-\eta)(Y-t)d\). This is still
genuinely fifth and gives exactly the
same seeded scalar profile \(f(Y)g\)
as above, now with \(t=t_2\).
Again \((Jf)(Y)g\) is genuine sixth.
At \(t_2\) the sixth read has only the
\(d\) direction (the extra is at \(t_1\)).
But \(g,d\) at \(t_2\) cannot be
proportional: otherwise its cubic
aligns too and the signed Gram kills \(M\).
Thus the same \(Jf(t_2)=0\) fails.

The additional replay gives 30 nonzero
values of \(Jf(t)\) for the unscaled
\(M=C_0X-C_1\), with product 76652
at the already guarded split place
100279. All denominators are the
same proper cardinal and cofactor
denominators of [the reflected proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md#reflected-bound-at-least-three-later-dead-stages). The
usual finite-free ordered-root
nonvanishing proves the real claim.

### The cyclic proper triple

If the sole proper exceptional fibre
is tripled and \(F_5=K_5\), causally
concentrate its nonzero \(d\) reads at
its first active site. Earlier zero
cubic reads remain zero. Any paired
seeded clean read must be at or after
the fourth distinct seeded proper
position by the actual fifth-clean
hull. There is such a clean seed,
since \(d\) proportional to seed on
the whole triple would align the cubic
pools there and §1 of [the forward proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md)
kills \(M\). Other t-sites before the
fourth are either the single dirty
head or seed/cubic-inert. If that
dirty head is itself unseeded
reflected \(t\) before the fourth
seeded proper label, the same early
\(D_4(t)/d_t=u+v\) test before the
third, or true fifth \(D_5(t)/d_t\)
test between third and fourth, from
[the reflected proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md#reflected-bound-at-least-three-later-dead-stages) and TWO-ENDPOINT-EXTRAS-
ONE-PROPER excludes it. These tests
ignore seed/cubic-inert rows and
the earlier endpoint input by the
stated scalar/shift masking. Thus
through the actual first four seeded
proper rows the only effective
intervening non-proper slot is the
endpoint extra. Its three analytic
probe chronologies and exact roles
are the same ones already verified
in [the forward proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md) or [the reflected proof](DIRK14-SIX-SHARED-ZERO-CLOCK.md#reflected-bound-at-least-three-later-dead-stages). They
exclude the cyclic proper triple.
The cyclic split is treated below.

## Nonzero pools: the cyclic split

Use the true bank of the preceding section with one endpoint extra
and two different proper doubles. The remaining possibility has
\(F_5|_{\rm pre}=K_5=\langle d,Yd,Y^2d\rangle\), \(d=\Delta X^2\),
and nonzero pools \(M/[(X-\eta)P]'\) on \(\{\eta\}\cup S\).
At least five pools are nonzero, so the four Krylov directions
through \(Y^3d\) are independent. Thus \(YF_4\subset F_5\) gives
\(F_4|_{\rm pre}=dP_1(Y)\). Use the actual affine ratios
\(E=D_4/d,\ Z=Nd/d\) and quadratic
\(J_5=D_5/d,\ K=NYd/d\), where \(D_j=\Delta X^{j-1}\).
These are true column identities, including at unseeded sites.

### The first four actual proper reads

Zero the forward endpoint seed by subtracting the literal origin;
in reflection the endpoint extra is already unseeded. At a proper
double clear the later cubic by causal subtraction when the earlier
one is nonzero; carry the seed and primitive and normalize surviving
seeds. The first two original proper sites \(u,v\) remain seeded and
distinct. A clean seeded proper site has scalar exactness through
degree four, so the short hull forbids one before the fourth
distinct seeded proper label. An extra with zero seed and cubic is
inert in the scalar and cubic probes below.

Write \(w,x\) for the third and fourth distinct seeded proper
labels. If a nonzero-cubic unseeded row of clock \(h\) intervenes
before \(w\), the available positive inputs \(u,v\) give
\(E(h)=u+v,\ J_5(h)=u^2+uv+v^2\) from the actual scalar powers.
There cannot be two distinct such clocks, since
\(E(u)=3u/2\ne u+v\). If a seeded \(w\) has the same clock as an
earlier active ghost, its clean read is already impossible there.
Otherwise, the leading actual \(v\)-row has
\(E(v)=u+v+v^3(v-2u)/(12d_v)\), so the slope
\((v-u/2)/(h-u)\) fixes \(d_v\). The normalized \(N(Y-h)d\)
at \(h\) uses its two positive taps from scalar moments \((0,1)\),
with \(h\)'s diagonal killed. Interpolate its ratio and \(J_5\)
from \(u,v,h\). The actual positive \(w\)-taps have moments
\((w^2/2,w^3/3+d_w,w^4/4+E(w)d_w)\). Their two fifth tests are
linear and quadratic in \(d_w\) and have no common root.

If the first active unseeded \(h\) lies between \(w,x\), use
\(P_3=X(X-u)(X-v)(X-w)\). The true quadratic
\(R=J_5-(u+v+w)E+uv+uw+vw\) reads \(-JP_3(i)/d_i\) at
\(i=u,v,w\), and zero at \(h\) by the actual marked hull.
Thus \(W=d_w^{-1}\) is affine in \(V=d_v^{-1}\), with unit
proper primitive and interpolation pivots. The undivided actual
\(Nd(w)-Z(w)d_w\) residual and the normalized \(N(Y-h)d(h)\)
ratio against its quadratic interpolation from \(u,v,w\)
give padded cubics after multiplying by \(VW^2,VW\), respectively.
Indeed the \(v\)-taps are affine in \(1,V^{-1}\), the \(w\)-taps
are in \(1,W^{-1},VW^{-1}\), and the normalized \(h\)-taps
from moments \((0,1,E(h))\) are affine in \(1,V\).
The actual \(h\)-diagonal is killed again. Their determinant
is nonzero. The shared split-100279 replay checks
\([120,360,120]\) roles (zero / proper / unit) for each test,
products \([99022,46939,99022]\) and \([42480,92741,92017]\);
its cubic coefficients use four modular samples and a fifth check
with the stated degree bounds.

Thus through \(x\) there are no effective extra inputs. If \(d_x=0\),
its actual degree-four cardinals on \(0,u,v,w,x\) and
\(Nd=NYd=0\) fix the two intermediate cubics. The all-proper
roles of the [840-role first-clean test](DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#1510-the-remaining-nonzero-cubic-tail-has-three-active-copies)
exclude its actual \(Nd(w)\) residual. All four cubics are
therefore nonzero.

### One projected prefix and the fifth proper label

Reuse the exact universal \(F,G,N\) projection of
[§15.12](DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#1512-the-nonzero-pool-stage-nine-equality-is-impossible).
Write \(t=d_v,z=d_w,D=d_x\). The actual \(Nd(w)\) residual gives
\(F=tS_w\). At \(x\) its five scalar cardinals use the true
discrepancies \(D,E(x)D,J_5(x)D\), and its fifth cubic equations
are \(R_0(D)=g_0+g_1D+g_2D^2=0,\ R_1(D)=q_0-q_1D=0\).
Here \(R_1\) is the \(N(Y-x)d\) test: it kills the actual current
diagonal, which remains in \(R_0\). Thus
\(G=t^2z^2(g_0q_1^2+g_1q_0q_1+g_2q_0^2)=0\).
The exact same characteristic-zero boundary factors \(t^3 F_2\)
in \(\operatorname{Res}_z(F,G)\) give the monic degree-twelve
\(N(t)\); \(t=0,F_2(t)=0\) are excluded by the old nonzero-read
and finite-fibre checks. This projection contains no cofactor
or later placement assumption. For any additional necessary
polynomial \(H\), take the norm of the \(z\)-resultant modulo
\(N\). The checked \(F_2\)-unit allows trimming modular top
zeros: padding would add only a unit power of \(F_2\).
First-four leading, finite-pivot and finite-residual products
are \([72686,91412,79781]\), with \(F_2\) guard 52935.

* **Next effective site before the fifth proper label \(y\).**
  A clean seeded repeat is excluded by the existing
  [first-copy test](DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#1511-no-active-copy-precedes-the-fifth-nonzero-live-row):
  degree-four scalar cardinals and \(N(Y-\mu)d=0\) at the
  clean repeated clock \(\mu\) give its equation (22).
  If the site is instead an active unseeded \(h\), divide
  its positive scalar moments by its nonzero cubic to get
  \((0,1,E(h),J_5(h))\), fixing four positive taps \(a_i(h)\).
  The actual \(N(Y-h)d/d\) read gives \(k_0+k_1D=0\), where
  \(k_0=\sum_{u,v,w}(i-h)a_i(h)d_i-K(h)+hZ(h)\) and
  \(k_1=(x-h)a_x(h)\). Its own diagonal is killed.
  Project \(H=t^2z^2(k_0q_1+k_1q_0)\), of \(z\)-degree
  at most four by the old \(\mathcal B,\mathcal L\) supports.
  All proper \(h\) and reflected unit \(h=1\) norms are units
  (720/45778 and 360/47467). For forward \(h=0\) this
  separate norm is inconclusive; keep the actual equation.
* **Paired \(y\), irrespective of extra chronology.**
  Three first-four proper labels form a singleton set \(B\).
  Put \(\lambda_i=(i-\eta)\omega_i P'(i)\).
  Their actual weighted cubics are \(M(i)=\lambda_i d_i\);
  the affine divided difference gives
  \(\sum_{i\in B}\lambda_i d_i/P_B'(i)=c_0+c_1D=0\).
  If \(x\in B\), project \(tz(c_0q_1+c_1q_0)\);
  otherwise project \(c_0\). The 720 roles per earlier
  paired position give products
  \([9802,9802,77778,92845]\) for \(\eta=0\) and
  \([27073,27073,49107,9704]\) for \(\eta=1\).
* **Singleton \(y\) before every effective extra.**
  With the two earlier singletons \(a,b\), the true
  affine pools give \(d_y=\alpha d_a+\gamma d_b\),
  \(\alpha=(b-y)\lambda_a/[(b-a)\lambda_y]\),
  \(\gamma=(y-a)\lambda_b/[(b-a)\lambda_y]\).
  Let \(\ell_i\) be the degree-four cardinals on the five
  earlier seeded clocks. The earlier \(y\)-taps are
  \(B_i-a_{yy}\ell_i(y)\), with
  \(B_i=J\ell_i(y)+d_y L_i\) and
  \(L_i=[X^2]\ell_i+[X^3]\ell_i E(y)+[X^4]\ell_i J_5(y)\).
  Scale the actual cubic reads by \(q_1\), writing \(T_i=q_1d_i\)
  except \(T_x=q_0\). Thus \(T_y=\alpha T_a+\gamma T_b\).
  The true two cubic-input equations \(Nd,NYd\) require
  proportional columns
  \[
  T_y m_y-\sum_i\ell_i(y)T_i m_i,\qquad
  q_1T_y(Z(y),K(y))^{\mathsf T}
       -\sum_i\big(q_1J\ell_i(y)+T_y L_i\big)T_i m_i,\quad
  m_i=(1,i)^{\mathsf T}.
  \]
  The determinant after multiplying by \(t^4z^4\) is a
  polynomial with \(z\)-degree at most ten: the columns lie
  in \(\mathcal A^2\mathcal B,\mathcal A^4\mathcal B^3\).
  Its projected norms are units, 4320 each endpoint,
  products 18175,78950. Neither a true \(d_y\) nor \(q_1\)
  is assumed nonzero in this division-free calculation.

These are the same exact \(F,G,N\) data with three further
consumers, not independent scalar tableaux. All residue
units lift in the ordered Lobatto algebra. They close the
reflected cyclic split and leave only the forward active
zero strictly after \(x\) and before singleton \(y\).

### The last forward zero: one actual sixth direction

At the remaining zero extra \(s\), \(d_s\ne0\). Use true sixth
columns \(U=\Delta X^5,\ V=NY^2d\). Let \(\widehat U,\widehat V\)
interpolate the ratios \(U_i/d_i,V_i/d_i\) on \(u,v,w,x\) by
cubics. The residuals \(U_*=U-\widehat U(Y)d\),
\(V_*=V-\widehat V(Y)d\) are in the one-dimensional actual
sixth kernel on those four rows, since \(K_6\) gives four
independent reads and \(f_6=5\). Any two of their physical
reads must therefore be proportional.

At \(s\), divide by its true \(d_s\): the positive taps
\(a_i^s\) now have moments \((0,1,E(0),J_5(0))\). They give
\(B=(U_*)_s/d_s=\sum_i a_i^s i^5-\widehat U(0)\),
\(C=(V_*)_s/d_s=\sum_i a_i^s i^2d_i-\widehat V(0)\).
Keep also the above true late-zero equation
\(H_0=t^2z^2(k_0q_1+k_1q_0)=0\). In this forward crop every
later proper copy already has its cubic cleared; if its transformed
seed is zero it is inert. The next effective row is thus either a
seeded clean repeat or the singleton \(y\).

If the next effective site is a clean proper repeat \(\mu\),
its degree-four scalar pools on \(0,u,v,w,x\) are
\(b_i^\mu\). Put \(P_4=X\prod_{u,v,w,x}(X-i)\). Its residuals
are \(U_*=-JP_4(\mu)\) and
\[
 V_*=(NY(Y-\mu)d)_\mu=\sum_i i(i-\mu)b_i^\mu d_i.
\]
The zero hull proves the first; true \(NYd(\mu)=0\) permits
the second. Both the actual zero ghost and the two raw
\(\mu\)-taps are killed by these marks. Thus the real
sixth determinant \(B V_*-C U_*\) must vanish.

Otherwise \(y\) is next. Keep the same true \(B_i\) and
\(b_i(\theta)=B_i-\theta\ell_i(y)\), \(\theta=a_{yy}\),
from the singleton formula. Its actual \(NYd,U,V\) do not
receive the zero ghost, without assuming its raw tap is
zero. In particular the following are affine in \(\theta\):
\[
\begin{aligned}
 L(\theta)&=\sum_i b_i(\theta)i d_i+\theta y d_y-K(y)d_y,\\
 U_y(\theta)&=\sum_i b_i(\theta)i^5+\theta y^5-y^6/6,\\
 V_y(\theta)&=\sum_i b_i(\theta)i^2 d_i+\theta y^2 d_y .
\end{aligned}
\]
The true fifth imposes \(L=0\); the true sixth kernel
imposes \(B(V_y-\widehat V(y)d_y)-C(U_y-\widehat U(y)d_y)=0\).
Eliminate the same actual diagonal by the two affine
coefficient vectors, without dividing either slope.

For the exact tests use the **same** monic \(N\) and the
quadratic \(F\) with its guarded leading unit, a rank-24
finite free algebra over the ordered-root localization.
Impose the actual relations \(G,H_0\) to form a finite
quotient. The split ideal has rank 19; the quotient
unit tests for \(t,z,q_1,D=q_0/q_1\) have norm products
\([18654,18654,1756,18654]\), legitimizing these last ratio
divisions. Multiplication by the respective sixth
determinants is invertible in the split quotient in
all 1440 clean and 4320 singleton roles (products
21777 and 9633). Nakayama on the finite cokernel
lifts surjectivity; the quotient need not be free.
An actual solution would evaluate one of these units
to zero. This closes the last entry of the scope table.
