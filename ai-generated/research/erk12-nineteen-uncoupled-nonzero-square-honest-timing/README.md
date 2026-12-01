# Actual forward and backward timing in the uncoupled nonzero-square chart

**Result.** In the real protected aligned full-spread
\((f_5,f_6;r,q)=(5,7;5,4)\) chart with \(d\in U,\ Bw\in K\),
\(h\in K\), \(\dim E_8=17\), nonfixed \(\kappa=c_{18}\)
and nonzero square residue \(\delta\), the second and third
positive honest interiors, in physical order, are at least
physical **11 and 13**, respectively. The fourth and fifth
are already known to be physical 16 and 17. After the
second (third), at most three (two) distinct head labels
can have any nonzero head contributor. The later labels are
roots of exact polynomials obtained from actual honest
rows. An original reverse test gives additional leading
coefficient laws and sharpens the two cutoffs to 12 or 14
when the corresponding true coefficient vanishes.
These are necessary conditions, not a closure of the
nonzero-square chart or a new bound on stages.

Use grades equal to rooted size minus one, \(C=\operatorname{diag}(c)\),
\(Jf(x)=\int_0^x f(t)\,dt\), and write \(A_i\) for row
\(i\) of the original strict matrix. Use the seven original
unique honest coordinates of the
[nine-site neutral packet](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-uncoupled-nonfixed-rank-seventeen/README.md),
one each at \(\mathcal N=\{0,1\}\cup\Xi\), where
\[
 D=132X^5-330X^4+300X^3-120X^2+20X-1,\qquad
 F=XD,\qquad \Xi=Z(D)\subset(0,1).
\]
Here honesty means zero on the genuine \(F_6\).
Write \(i_a\) for the unique honest physical index at \(a\).
The nonhonest set \(\mathcal R\) has twelve actual positions,
including the opposite-weight neutral pair; no position is
removed or replaced. The true rooms are
\[
 F_6=U+wP_4(C),\quad
 F_7=U+wP_5(C)+\mathbb R(JF)(c),\quad
 W=\operatorname{Ann}(E_6)=K+sP_3(C),\quad
 K=\mathbb R h .
\]
The exact fourth adjoint is \(L_4=K+sP_2(C)=\operatorname{Ann}(E_7)\),
and the exact third is \(L_3=\langle h,g\rangle=\operatorname{Ann}(E_8)\),
where \(g=hA=sL(C)+k\), \(L\in P_1\), \(k\in K\).
There are nine distinct labels with \(M_a=\sum_{c_j=a}s_j w_j\ne0\);
\(h\) is localized at nonfixed \(\kappa\), with \(h_{18}\ne0\).
By the
[nonzero-square support packet](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-uncoupled-nonzero-square/README.md),
put \(G(X)=(X-p)S(X)\) for its actual quartic-or-lower square
polynomial \(S\) and \(p=c_4=c_5\). Then
\[
                 s_{i_a}=-\frac{\nu\delta}{F'(a)G(a)}
                       \ne0\qquad (a\in Z(F)).
\]
This is a statement on the actual honest axis even if
there is a distinct raw peer at the same numerical clock.
Gauge \(s_{18}=0\) by subtracting a multiple of \(h\);
it does not change \(s_{i_a}\), \(\nu\), or the \(M_a\)
since \(h\) kills \(w\) and is localized. A **head
contributor** below is an actual coordinate with
\(s_jw_j\ne0\) in this gauge.

## 1. Actual forward differences give cubic equations on all later raw donors

The restriction of \(F_6\) to \(\mathcal R\) has rank
seven since \(F_6\) is zero on every honest coordinate.
Its annihilator on these twelve positions is exactly
the restriction of \(K+sP_3\). In fact all five candidate
rows annihilate it. If \((a h+sP)|_{\mathcal R}=0\) with
\(\deg P\le3\), take its separate pooled \(w\)-reads.
The contribution of \(h\) vanishes on every fibre
by localization and \(hw=0\). Thus \(P(x)M_x=0\)
on nine labels, so \(P=0\). The nonzero \(h_{18}\)
then gives \(a=0\), proving the rank equality.

For any distinct actual honest interior labels \(x,y\),
put
\[
 D_{xy}=\frac{A_{i_y}}{JF(y)}-\frac{A_{i_x}}{JF(x)} .
\]
The two denominators are nonzero by the fixed \(JF\)
receipt cited above. For any genuine \(E_6\) input \(v\)
with model \(f\) of grade at most six,
\(Av-(Jf)(c)\in F_7\). Its honest trace is one common
multiple of \(JF\), by the displayed genuine seventh
room. Hence
\[
                 D_{xy}v=\frac{Jf(y)}{JF(y)}-\frac{Jf(x)}{JF(x)}.
\]
In particular \(D_{xy}\) kills \(F_6\); its restriction
to \(\mathcal R\) is \(a h+sP_{xy}(C)\) for a unique
\(P_{xy}\in P_3\). At actual physical 18 both incoming
row reads in \(D_{xy}\) vanish, and \(s_{18}=0\);
therefore \(a=0\). Any head contributor \(j\) after both
honest rows satisfies \(P_{xy}(c_j)=0\), by strictness
again. This includes a possible older neutral peer
with a nonzero head contribution. Nothing was assumed
about distinct numerical clocks within either part.

For \(a\in\Xi\) whose actual honest position is at
or after both rows, apply the honestly supported row
\(D_{xy}-sP_{xy}(C)\) to the true scalar bush polynomial
\(\Lambda_a(c)\), where
\[
             \Lambda_a(X)=\frac{(X-1)F(X)}
                                 {(a-1)F'(a)(X-a)}
\]
is the seven-node scalar cardinal. Its grade is six.
On the honest axes this input is exactly the indicator
of \(i_a\), though no assertion is made that it is a
full numerical axis. As \(sP_{xy}\in W\),
the actual scalar primitive equality above gives
\[
           P_{xy}(a)=\frac{G(a)}{\nu\delta} K_{xy}(a),
 \qquad
 K_{xy}(a)=\frac{J[F/(X-a)](y)}{JF(y)}
                  -\frac{J[F/(X-a)](x)}{JF(x)} .               \tag{1}
\]
To see the sign and scaling, the actual \(D_{xy}\)
coefficient at \(i_a\) is zero, and the corresponding
coefficient in \(D_{xy}-sP_{xy}\) is \(-s_{i_a}P_{xy}(a)\).
In the primitive of \(\Lambda_a\), use
\((X-1)/(X-a)=1+(a-1)/(X-a)\); the first term
cancels in the normalized difference. This leaves
\(K_{xy}(a)/F'(a)\). The formula for \(s_{i_a}\)
above gives (1).

In particular for the first two positive honest
interiors \(x,y\), all four \(a\in\Xi\setminus\{x\}\)
are usable, including the diagonal \(a=y\). Thus
\(P_{xy}\) is the unique cubic interpolant of (1) on
those four sites, and none of these four values is
zero by §4. A head contributor after \(i_y\) cannot
have any of those four later honest numerical labels.

For the first three positive honest interiors \(x,y,z\),
the two polynomials \(P_{xy},P_{xz}\) are independent:
evaluate (1) at the remaining two honest interiors
\(a,b\), both strictly after \(i_z\). The \(2\times2\)
determinant of the \(K\)-values is nonzero by §4,
and both factors \(G(a),G(b)\) are nonzero.
Their common zero set has at most two distinct values:
two independent cubics with three common roots would
both be multiples of the same monic cubic. This
controls every physical head contributor after \(i_z\).

## 2. The physical count includes repeated early clocks

Every one of the nine nonzero pooled \(M_a\) labels
has a genuine contributor. Since a nonzero cubic
in §1 permits at most three later labels, at least
six different labels have contributors *before*
\(i_y\). After \(i_z\) only two distinct labels can
still contribute, so at least seven different labels
have contributors before \(i_z\). The current honest
axis has \(w=0\), as does every honest axis. Count
one distinct physical row per such prior label.
The original physical 1 and 2 have \(w=0\)
and are separate from these selected rows and from
the earlier positive honest stages. The true
physical 4,5 are both nonhonest and precede both
cuts; they share \(p\), so at most one was selected
in the label count. This supplies one further
physical predecessor. Therefore the second
honest has at least \(6+2+1+1=10\) actual
predecessors, and the third has at least
\(7+2+1+2=12\). These are the stated cutoffs 11 and 13.
No selected label is counted twice, and no mere
nominal \(w\)-read was counted as a contributor.

## 3. Genuine reverse marks constrain the leading coefficients

For each \(z\in\Xi\), subtract \(A_{19}/JF(1)\)
from \(A_{i_z}/JF(z)\). This row again kills the
actual \(F_6\). On \(\mathcal R\) it has the
unique form \(a h+sT_z(C)\), \(\deg T_z\le3\).
Its actual column 18 fixes \(a\) to be the same
for every \(z\), as \(A_{i_z,18}=0\) and
\(s_{18}=0\). In particular \(P_{xy}=T_y-T_x\).

Use the original corrected read
\(\widehat b=b+h/(1-\kappa)^2\), which is literally
the seven positive honest weights \(\omega\)
in this nonfixed case. For \(0\le m\le3\) let
\(H_m(X)=\int_X^1 t^m\,dt\).
The true row \(b C^m A-bH_m(C)\) kills \(E_{10-m}\)
by the ordinary identity and scalar Fubini: the
total genuine grade is at most \(m+1+10-m=11\).
Replacing \(b\) by \(\widehat b\) changes it by a
linear combination of \(h,g\), since \(h\) has
one clock. Hence the corrected row is in
\(L_3=K+sL\) for \(m\le2\), and in \(L_4=K+sP_2\)
for \(m=3\). These are actual grade memberships.

On \(\mathcal R\) the row \(\widehat b H_m(C)\) is
zero. Expand the remaining \(\widehat b C^m A\)
using the \(T_z\) comparison with the literal unit.
The \(A_{19}\) terms cancel, because
\(\sum_{a\in\mathcal N}\omega_a a^m JF(a)=0\).
This is the actual \(JF(c)\in F_7\) moment, using
\(7+m\le11\) and \(h\) killing all scalar clock
polynomials; the origin term has \(JF(0)=0\) and
\(A_1=0\). Modulo \(K\) on \(\mathcal R\) one gets
the exact polynomial memberships
\[
  \sum_{z\in\Xi}\omega_z z^m JF(z) T_z(X)\ \in\
      \begin{cases} P_1,&m=0,1,2,\\ P_2,&m=3.\end{cases}
\]
The polynomial conclusion uses the proved independence
on \(\mathcal R\), not a dual interpolation assumption.

The five nonzero values \(\omega_z(1-z)JF(z)\)
annihilate scalar marks through degree three:
use the genuine pure \(JF(c)\) with the extra
factor \(1-X\) and \(7+1+3=11\). The origin and
unit terms vanish. This is the unique nonzero
barycentric row up to scale on the five \(z\)-sites.
The rows annihilating through degree two are
exactly linear marks of that row, by Vandermonde.
Consequently there are real \(\alpha,\beta,\tau\) such that
\[
       [X^3]T_z=\alpha(1-z),\qquad
       [X^2]T_z=(1-z)(\beta+\tau z) .                            \tag{2}
\]
In particular if \(\alpha=0\), the nonzero \(P_{xy}\)
has degree at most two and the second cutoff in §2
becomes physical 12. For the first three interiors,
\[
       \frac{P_{xz}}{z-x}-\frac{P_{xy}}{y-x}
\]
is a genuine nonzero polynomial by the independence
in §1. Its cubic coefficient cancels by (2) and
its quadratic coefficient is \(\tau(y-z)\).
Every later contributor label is its root. At
\(\tau=0\) there is at most one such label, and the
third cutoff becomes physical 14. Neither vanishing
is asserted automatically. The two read comparisons
are in physical chronology, not an ordering of
\(x,y,z\) as real numbers.

## 4. Exact fixed arithmetic

Use the scaled integer primitive \(\mathcal J=420J\).
For the first gate take the numerator
\[
 N_{xy}(a)=(\mathcal JF)(x)\,\mathcal J[F/(X-a)](y)
                -(\mathcal JF)(y)\,\mathcal J[F/(X-a)](x).
\]
For the second take
\(N_{xy}(a)N_{xz}(b)-N_{xy}(b)N_{xz}(a)\) when
\(x,y,z,a,b\) are the five distinct roots. At the
split prime 181 the five residues are
\(52,81,91,101,130\). The first gate over the 80
orientations \(x\ne y,\ a\ne x\) has nonzero product
\(170\); the second over all 120 orientations has
nonzero product \(42\). The leaders and the primitive
scale are units. The polynomial \(D/132\) is monic
over the localization at this prime, so its five
characteristic-zero roots are integral there and
reduce distinctly at every extension of the prime.
Each real orientation therefore reduces to one of
the tested orientations. Neither the varying square
\(S\) nor any raw clock is reduced at this prime.

[replay.py](replay.py) is the exact rational and
modular arithmetic replay, and
[HonestTimingGates.lean](HonestTimingGates.lean)
contains the stock arithmetic checks.
The original rank, primitive, and timing arguments
are written and do not assert a full native theorem.
