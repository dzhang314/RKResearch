# The minimum rank-two terminal opposite pair cannot occur at real ERK12 width eighteen

**Scope.** Work over the reals at strict ERK order twelve and width
eighteen, with exactly two zero output weights, noninvariant \(f_6=6\),
one-escape rank \(r=2\), and minimum backward rank \(\dim L_5=4\).
If \(k=2\), i.e. both actual internal ghost axes belong to \(F_5\),
the [minimum-rank core exit](../erk12-eighteen-two-ghost-f6six-minimum-r2-core-exit/README.md)
leaves a uniform opposite pair at clock one containing terminal.
This packet excludes that final pair. It covers **both** actual
grade-eight ranks. Other forward ranks, full backward rank, and the
unrestricted stage bound are separate.

Use grade equal to rooted size minus one. Adopt the notation of the
[saturated terminal-pair ingress](../erk12-eighteen-two-ghost-f6six-minimum-terminal-pair/README.md).
Its only remaining case has nonzero degree-fourteen exterior
eliminant. Write \(s=e_p+e_{18}\) for the pair, \(\sigma=Bs\),
\(U=\ker B+\mathbb R s\), and \(\Omega\) for the fourteen physical
living rows off the pair. On \(\Omega\) the actual features
\((c_i,w_i)\) are distinct, at most two at any clock, and \(h_i\ne0\).
Write \(F=XP_*\), where \(P_*=J_5\) or \(J_6+\tau J_5\)
for monic \(X\,dX\) Jacobi polynomials. The exterior has
\(F(c)=wQ(c)\), \(\deg Q\le3,\ Q(0)\ne0\), and \(Bw=hR\).
All three mask sources are in positions 2–5; in particular physical
13–17 are actual exterior rows and \(p<13\). There is at most one
nonorigin exterior dormant. The clock comparisons satisfy
\[
 \operatorname{Ann}(\mathcal E_{6+j})
       =\mathbb R\sigma+hP_{3-j}\qquad(0\le j\le3).
\]
And \(hP_{3-j}\) kills the **actual** \(E_{6+j}\) for those grades,
whether or not it also has the comparison's \(\sigma\) constraint.
The actual row \(\sigma A=hS\), \(\deg S\le3\), vanishes on \(E_6\).
Its small degree is needed below only to exclude a terminal leak
from a true grade-six vector.

## 1. The first three actual reverse polynomial advances are nonzero

On \(\Omega\) write \(y=1-c,\ z=h/b\) and let \(M\) be the actual
strict lower matrix obtained by taking the principal weighted
transpose \(B_\Omega^{-1}A_{\Omega\Omega}^{\mathsf T}B_\Omega\) in
reversed physical order. This is just a computational matrix,
not an assumed ordinary order-twelve reverse tableau.
For \(j=1,\ldots,4\), the paid scalar adjoint identity, and for
\(k=0,1,2\) the paid \(h\)-advance, give
\[
 My^j=\frac{y^{j+1}}{j+1}+zP_{j-1}(y),\qquad
 M(y^kz)=zL_{k+1}(y),\qquad \deg L_{k+1}\le k+1 .
 \tag{1}
\]
In this display \(P_j,L_j\) are particular scalar polynomials.
The removed pair donors have \(y=0\), the raw ghosts have
\(b=0\), and \(h\) is zero at every removed row. Thus these
identities use no inverse on a raw ghost. They come exactly
from \(L_{j+1}^{\rm flag}=hP_{j-1}(C)\) and
\(hY^kA\in hP_{k+1}(C)\) in the actual minimum backward flag.

The first reverse row is physical 17. Its clock \(t=y_{17}\)
is nonzero by the paid effective-size-eleven floor on \(bA=bY\),
and \(z_{17}=-t^2\). Let \(u\) denote the second exterior
reverse clock. It differs from \(t\): at a supposed repeat of
\(t\), the genuine input \(Y(Y-t)\) has zero strict advance
at both rows; \(J[Y(Y-t)](t)=-t^3/6\ne0\) in (1).
The amplitudes \(z\) cannot repeat at a common exterior clock,
since \(w=Rz\) and the features are distinct.
The third row cannot repeat any earlier **nonzero** clock:
use \(Y(Y-t)(Y-u)\) and its first clock mark. Their strict
advances at both peers are zero, forcing both nominal primitives
zero there. At the nonzero repeated endpoint \(x\), the
first input is \(Y(Y-x)(Y-a)\) for the other preceding clock
\(a\). A combination of the two integrals would give zero
for \(J[Y(Y-x)(Y-a)^2](x)\), impossible by the definite sign
after scaling the segment from 0 to \(x\). This argument
allows \(a=0\) or \(x<0\).

**Linear advance.** Suppose \(Mz=0\). The sole second-row
tap into the first is zero, so the first two distinct clocks
are nonzero with \(z=-y^2\) there. Equation (1) for \(My^2\)
then makes \(P_1(Y)=Y/3\). For \(g=z+y^2\), \(Mg=yg/3\).
There must be an exterior \(y=0\), since otherwise the first
possible nonzero \(g\) contradicts strictness and then
\(hY=-bY^3\ne0\). Before the first such zero row all \(g=0\).
The identity
\(M(yg)=y^2g/4+zD_2(y)\), \(\deg D_2\le2\), follows by
adding the true \(My^3,M(yz)\). At the first two rows and
the first zero-clock row the advance of \(yg\) is zero,
so \(D_2\) has the three distinct roots \(t,u,0\); hence it
vanishes. The first nonzero \(g\) at a nonzero clock is now
impossible by strictness on \(yg\), and \(hY=-bY^3\) again
contradicts its paid zero moment. Thus \(L_1=\alpha(Y-t)\)
with \(\alpha\ne0\).

**Quadratic advance.** Put \(K_2=L_2-tL_1\). It is zero at
\(t,u\) by strictness on \((y-t)z\). If \(K_2\) were
identically zero, the third row could have no tap from the
second. For all first three rows the scalar tests would then
act as if only \(t\) were a donor, so
\[
 z(L_1(y)+t/2)=-t y^2/2,\qquad
 y^3/3-t y^2/2+z(P_1(y)-t/2)=0 .
\]
At each nonzero \(y\) elimination gives a root of
\[
 (L_1(Y)+t/2)(Y/3-t/2)-\tfrac t2(P_1(Y)-t/2),
\]
a true quadratic with leading coefficient \(\alpha/3\).
Three distinct nonzero roots are impossible. If a zero
clock appears, the same two tests give
\(L_1=(Y-t)/2,\ P_1=t/2-Y/6\);
the quadratic becomes \(Y(Y-t)/6\). Thus the first
three would have to be \(t,0,0\). At the fourth row
the two zero donors contribute no \(y^j\), and their
total \(z\)-contribution is zero by \(M((y-t)z)=0\).
So the same two tests apply. A third zero is forbidden
by the exterior feature count, while a nonzero clock
would have to be \(t\) with \(z=-t^2\), duplicating
the first feature. Therefore \(K_2\ne0\); it is a
nonzero multiple of \((Y-t)(Y-u)\).

**Cubic advance.** Suppose \(M[(y-t)(y-u)z]=0\).
First let \(u\ne0\), and scale \(t=1\) (use \(M/t,y/t,z/t^2\),
preserving all degrees in (1)). Denote the second normalized
clock by \(a\) and its amplitude by \(d\ne0\).
Let \(sY+qY^2\) and \(s'Y+q'Y^2\) interpolate \(z\) and
\(yz\), respectively, at the two donors \(1,a\).
Then \(s+q=s'+q'=-1\) and
\[
          q=\frac{d+a}{a(a-1)},\qquad
          q'=\frac{d+1}{a-1},\qquad q-q'=-d/a\ne0 .
\]
Both two-donor tests are exact through the fourth row:
the third clock is distinct from \(1,a\), and its tap
into the fourth is zero by the supposed cubic null.
Consequently at each of these rows
\[
 z V_1(y)=y^2(s/2+q y/3),\qquad
 z V_2(y)=y^2(s'/2+q' y/3),
\]
where \(V_1=L_1-s/2-qP_1\) and \(V_2=L_2-s'/2-q'P_1\).
The degree-two leading coefficient of \(V_2\) is nonzero
by the quadratic advance. A nonzero clock cannot repeat
in these tests with unequal \(z\): both right sides would
vanish there, impossible from independence of the two
affine coefficient vectors. If rows three and four are
both zero, their total \(z\)-contribution into row five
vanishes by the supposed cubic null, and their other
tested input values \(y,y^2,yz\) are zero. The two-donor
tests therefore extend through row five; its clock is
nonzero and, by the same argument, new. Thus in all
cases the scalar polynomial
\[
             (s/2+qY/3)V_2-(s'/2+q'Y/3)V_1
\]
vanishes at four distinct clocks. This includes a possible
zero clock since it forces \(V_1(0)=V_2(0)=0\).
The polynomial is identically zero, so its cubic coefficient
forces \(q=0\). Hence \(d=-a,\ V_1=Y/2\) and \(L_1=(Y-1)/2\).
At the first tested nonzero clocks \(z=-y\), with at least
three such clocks. For \(g=z+y\), the true difference
\(M(yg)-y^2g/3=z(L_2+P_1-Y^2/3)\) vanishes there: every
earlier \(yg\) is zero, including any zero-clock predecessor.
The degree-two correction is identically zero. Strictness
on \(yg\) propagates \(z=-y\) at all nonzero clocks.
Undoing the scale gives \(hY=-t\,bY^2\ne0\), a contradiction.

If \(u=0\), the second-row tests instead give
\(L_1=(Y-t)/2,\ P_1=t/2-Y/6\) and
\(L_2=(Y-t)(t/2+\beta Y)\) with \(\beta\ne0\).
At a fresh nonzero clock \(y\ne t\), as long as only \(t\)
is a nonzero donor in the tested sums, \(My^2=t My\)
gives \(z=y(2y-3t)\), and
\(M(yz)=-t^2 My\) then gives
\[
                   0=y^2(y-t)[t+\beta(2y-3t)] .
\]
The affine displayed factor allows only one such fresh clock.
In fact the tests reach **two** fresh nonzero clocks:
the first follows \(t\) and one or two zero peers (a repeat
of \(t\) would have the same \(z\)). After this first fresh
clock the assumed cubic null forces its tap to zero until
the next fresh clock, since it is the only predecessor with
nonzero \((y-t)y z\). An attempted repeat of it, or of \(t\),
would have the same \(z\), hence cannot intervene; at most
one extra zero is possible. There are further clocks in the
fourteen-feature exterior. This contradiction proves
\(M[(y-t)(y-u)z]\ne0\) in the zero-clock case as well.

## 2. The last five exterior clocks cannot all be distinct

Assume the physical 13–17 clocks \(y_0,\ldots,y_4\) are
distinct, in original physical order, so \(t=y_4\).
Put \(\nu(Y)=\prod_{i=0}^4(Y-y_i)\) and
\(N_j(Y)=\prod_{i<j}(Y-y_i)\). The actual five-site
Newton vector \(v_j\) has entries \(N_j(y_i)/(h_i\nu'(y_i))\)
on these rows and zero elsewhere. By the comparison
annihilators, \(v_j\in E_{6+j}\) for \(0\le j\le3\):
the needed \(h\)-moments are precisely the monic
Lagrange leading-coefficient identities through degree
three. Strictness, the remaining genuine \(h\)-moments
on the advances, and one-dimensional Vandermonde
kernels give, for \(0\le j\le3\),
\[
                      A v_j=\alpha_j v_{j+1}+\omega_j e_{18}.
\]
Here \(\omega_0=0\) from \(\sigma A\in hP_3\) and \(v_0\in E_6\).
For \(j=1,2,3\), testing against \(hY^{3-j}\) shows
\(\alpha_j=[Y^{4-j}](hY^{3-j}A/h)\): the Lagrange
leading-coefficient terms on both sides have factor one.
These three leading coefficients are nonzero by section 1.
In the cubic case the first three reverse clocks are now
distinct, so three roots and nonvanishing give degree
exactly three.

Write \(b'=bA=bY\). If \(\alpha_0=0\), then \(Av_0=0\)
and the paid weighted tests \(b'Y^k v_0=(k+1)!\,b'A^k v_0\)
vanish for \(k=0,\ldots,4\). Vandermonde on the five
distinct exterior clocks contradicts
\(b'_{17}(v_0)_{17}\ne0\). Thus the fourth shift is nonzero.
The terminal axis is killed by \(A,b'\), so
\(bA^5v_0=(\prod_{j=0}^3\alpha_j)b'v_4\ne0\).

Apply the original paid physical suffix theorem with
\(b,g=6,L=5,t_{\rm physical}=18\).
The [L=5 penultimate extension](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md#the-penultimate-tap-already-vanishes-at-budget-five)
and its
[geometric identity](../clock-localized-tail/PENULTIMATE-PAID-TAP.md)
give \(bA^4v_0=bA^3v_0=0\).
Equivalently \(b'v_3=b'v_2=0\) by the just verified nonzero
shifts. These are the first and second highest-coefficient
divided differences of \(b'_i/h_i\) on the last two and
last three exterior clocks. Hence \(b'_i/h_i=-1/t\) on
the last three (use \(h_{17}=-b_{17}t^2\)).
Thus \(z=-t y\) on the first three actual reverse rows,
all three nonzero and distinct. Comparing \(Mz=-t My\)
there gives \(L_1=(Y-t)/2\), and comparing \(M(yz)=-t My^2\)
gives \(L_2=Y^2/3-tP_1\). Therefore for \(g=z+t y\)
\[
                Mg=y g/2,\qquad M(y g)=y^2g/3 .
\]
The first nonzero \(yg\) would violate strictness, so
\(g\) is supported only at zero. This contradicts the
paid \(hY=0\) because \(hY=-t\,bY^2=-t/3\).
The five clocks cannot all be distinct.

## 3. A repeated last-five clock must be the reflected endpoint

If two of physical 13–17 share original clock \(\gamma\),
their distinct exterior features give \(F(\gamma)=Q(\gamma)=0\).
The true grade-six test with scalar \(F/(X-\gamma)\) and
head coefficient \(-Q/(X-\gamma)\) is a literal vector
supported on those two rows after the real \(U\) corrections.
Its two reads are nonzero by the saturated Jacobian:
they are \(F'(\gamma)-w_iQ'(\gamma)\). For
\(p=P_* /(X-\gamma)\),
\[
             \int Xp^2=p(\gamma)\int Xp\ne0,
\]
using the five true orthogonality moments of \(P_*\);
the left side is positive and the subtracted test factor
has degree at most four. For \(0\le k\le5\), its actual
\(bA^k\) read is therefore
\((1-\gamma)^k\int Xp/k!\), since \(Y^k-(1-\gamma)^k\)
is divisible by \(X-\gamma\) with quotient through degree
four. If \(\gamma\ne1\), both the genuine top (five) and
penultimate (four) reads are nonzero on an actual grade-six
vector in the same physical suffix, contradicting the same
L=5 extension. Thus the repeat forced by section 2 is
two actual exterior clock-one rows, both in physical 13–17.

They force \(F=X(X-1)D\) after rescaling, with
\(D=132X^5-330X^4+300X^3-120X^2+20X-1\):
\(P_*(1)=0\), \(J_5(1)\ne0\), and
\(P_* /(X-1)\) is the unique degree-five orthogonal
line for \(X(1-X)\,dX\). Also \(Q=(X-1)q,\ \deg q\le2\),
\(q(0)\ne0\). Thus on every nonendpoint exterior feature
\[
                               XD=w q.
\]
There are at least eight nonorigin exterior rows before
physical 13; in particular neither of the two exterior
endpoint reads is a predecessor at the central cuts below.

## 4. The fixed forward comparison closes the forced endpoint case

For the first six nonorigin exterior reveals, use genuine
grade-five \(f(c)+wv(c)\), \(f=X\widetilde f,\ \deg\widetilde f\le4\),
\(\deg v\le1\), corrected by the three actual masks in
\(U\subset F_4\). In particular the literal pair is cleared
by its indicator, not by deleting either actor. The original
origin read is zero; both additional exterior clock-one rows
are later. Let \(G_*=\gcd(D,q)\), \(t_*=\deg G_*\le2\).
The true numerator
\(\Pi=q_0\widetilde f+D_0v\), \(D_0=D/G_*,q_0=q/G_*\), is
onto \(P_{6-t_*}\). Its kernel
\((\widetilde f,v)=(D_0p,-q_0p)\), \(\deg p\le t_*-1\),
gives the \(t_*\) independent virtual common-node reads.
A normal reveal imposes \(\Pi(c)=0\). At a common node
\(\gamma\), saturation gives two physical amplitudes, both
nonzero (otherwise \(Bw=hR\) would make both zero), and
\(\gamma D_0(\gamma)-wq_0(\gamma)\ne0\) at each by the
nonzero Jacobian. Hence the first reveal ties \(f(\gamma)\)
to a finite nonzero multiple of \(\Pi(\gamma)\), and the
second kills both. The true strict advance pays grade six,
uses head degree two, and raises the numerator budget to
\(7-t_*\) with exact primitive \(Jf\). This is the
[published forward central rule at degree six](../erk12-eighteen-two-ghost-f6six-nonaligned-r2-contrasts/README.md#3-the-forward-only-central-model-rule-at-degree-six),
using cuts 4 and 5 and the same fixed five-node integral
\(\mathcal J\). No ordinary weighted reverse is used here.

For clarity, an ordinary reveal at a fixed model node could
only be a nonorigin dormant, and there is at most one.
If it occurs by cut 5, a free common axis at cut 5 is
impossible: choose its true representative with \(\Pi=0\),
zero on all predecessors, then its nonzero fixed integral
at the earlier dormant contradicts the zero strict output
there. Thus all common roots are begun and the cut-5 room
is \(z_*P_1\) with missing support and at least two nonzero
model nodes (at most two completed common nodes and one
dormant). The next normal/completion step has output
\((C-a)z_*P_1\). With at least three nonzero nodes the
[published missing-support rigidity](../erk12-eighteen-common-root-causal-exit/README.md#3-three-fixed-model-tests)
applies, because \(C-a\) is injective on the room.
With exactly two nodes the room is the full coordinate
plane on its support, which cannot advance into that
support by the nonzero entries of \(\mathcal J\).
If instead the ordinary fixed node is slot 6, the same
free-axis argument concerns its own zero strict output.
Without a free axis, the missing-support test applies
if some common node was complete, and otherwise the
full-support model-node version of that test would require
the interior ordinary clock \(a\) to be 0 or 1. Thus no
such extra fixed normal reveal can occur in the six
tested slots. The published rule now applies without
any exceptional normal-node case, and gives a contradiction.

This finishes the width-eighteen real minimum-backward
\(r=2,k=2\) exit. For \(k=1\), the earlier
[one-dimensional living-annihilator case](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md)
and [literal origin-marker case](../erk12-eighteen-two-ghost-f6six-q2-origin/README.md)
already exclude both possible numerical ghost ranks. Thus
the aligned minimum-backward \(r=2\) branch is exhausted
under the stated \(f_6=6\), noninvariant and exactly-two-zero
hypotheses. Full backward rank is not claimed here.
The companion module and Python replay check the new local
polynomial identities, not a native formalization of the
rooted or model-space arguments.
