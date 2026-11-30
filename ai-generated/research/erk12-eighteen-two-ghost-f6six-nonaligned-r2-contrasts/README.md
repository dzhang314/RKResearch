# Nonaligned rank-two heads with two literal contrast directions are impossible

**Result.** Let a strict real eighteen-stage explicit tableau have ordinary
rooted order at least twelve and exactly two zero output weights.
Assume noninvariant \(f_6=6\), forward one-escape parameter \(r=2\),
and a nonzero actual first backward residual \(\ell_1=bA-b(I-C)\).
Then the following are impossible:

1. \(k=q_G=1\), where \(k=\dim(F_5\cap\ker B)\) and
   \(q_G=\dim(E_6\cap\ker B)\).
2. \(k=q_G=2\) and the remaining one living uniform mask has
   three actual members.

The earlier [full-backward small-core analysis](../erk12-eighteen-two-ghost-f6six-full-backward/README.md)
already excludes \(f_4=3\) in the nonaligned case and supplies the
uniform masks at \(f_4=4\).
The dormant-origin \(k=1,q_G=2\) exit is
[separate](../erk12-eighteen-two-ghost-f6six-q2-end/README.md).
Thus with two zeros the only nonaligned \(r=2\) chart not covered
by these results is both genuine internal ghost axes and a
living mask of **size two**, not three. This is not an
unrestricted width-eighteen exclusion.

Use grade equal to rooted size minus one. Write \(B=\operatorname{diag}(b)\),
\(c=A1\), \(Y=I-C\). The true equality band has
\[
 \mathcal E_7=E_7,\quad\mathcal E_8=E_8,\quad\mathcal E_9=E_9,
 \qquad \dim E_7,E_8,E_9=14,15,16,
\]
where \(\mathcal E_j=E_6+\cdots+C^{j-6}E_6\).
Its forward gaps have
\[
       F_4=U+\mathbb Rw,\quad F_5=U+wP_1(c),\quad
       F_6=U+wP_2(c),\quad U\subset F_4 .
\]
Here \(P_d\) denotes scalar polynomials through degree \(d\).
The three uniform disjoint indicators span the invariant \(U\).
In case 1 they are two opposite-weight living pairs and one literal
ghost axis, leaving one spare physical ghost \(g\) outside all masks.
In case 2 they are two raw literal ghost axes and one living triple.
The weight pool of each living mask is zero. Gauge the true head
\(w\) to be zero on all the masks; its actual origin read is always
zero. In either case the two independent within-mask contrasts exhaust
\[
                         K=L_2=\operatorname{Ann}(E_9).
\]
This applies even when different masks have the same numerical clock.
Let \(\Omega\) be the physical complement of the three masks.
It has thirteen rows; its living subset \(O\) has twelve rows in case 1
and thirteen in case 2. The thirteen physical \((c_i,w_i)\) features on
\(\Omega\) are distinct **as features**: another equal pair would
have its contrast in \(\operatorname{Ann}(E_9)\) by the measured
comparison representation, disjoint from \(K\).

## 1. Exact reverse primitive ingress without reverse order

Choose \(\rho\in L_3\setminus K\), subtracting mask contrasts
to make it zero on all masks. This clearing is legitimate:
\(\rho\) kills every genuine mask indicator and already kills
each true ghost axis. The row \(\rho\) must see at least four
distinct numerical clocks. Otherwise its first two paid
clock shifts, both in \(W=\operatorname{Ann}(E_6)=L_5\),
would permit diagonal interpolation of a nonzero localized
row outside the masks. Such a one-clock row in \(W\) also
annihilates \(\mathcal E_9\), contradicting the exact support of
\(K\). Dimension and these actual shifts now give
\[
              L_3=K+\mathbb R\rho,\qquad
              L_4=K+\rho P_1(c),\qquad W=K+\rho P_2(c).
\]
Both \(Bw\in L_4\) (the product grade is \(4+7\))
and its mask reads are zero, hence
\[
                 Bw=\rho R_1(c),\qquad \deg R_1\le1, R_1\ne0.
\]
The head has nonzero living projection by the exact one-escape
flags. In case 1 the spare ghost is seen by \(W\) because
\(E_6\cap\ker B\) is exactly the other ghost axis. Thus
\(\rho_g\ne0\), and \(R_1=\kappa(X-c_g)\).

Now reverse chronology, transpose the actual \(A\) to \(N\),
write \(y=1-c\), and transpose \(b,\rho\) to \(v,\rho\)
in the corresponding coordinates. For \(j=0,1,2\) the
genuine scalar discrepancies
\[
                   N(vy^j)-v y^{j+1}/(j+1)\in L_{j+1}
\]
are paid (rows understood under this transpose). Every omitted
mask donor part of \(v y^j\) belongs to \(K\), since the
clock is constant and its ordinary weight pool is zero.
Every \(Nk\) for \(k\in K\) is in \(L_3\), so on \(\Omega\)
is a constant multiple of \(\rho\). Consequently
\[
  N_{\Omega\Omega}(v y^j)
       = v y^{j+1}/(j+1)+a_j\rho\quad(j=0,1,2)
                                                        \tag{1}
\]
on every actual \(\Omega\) output including a spare raw ghost.
On \(O\), all weights are nonzero; restricting both input
and output to \(O\) loses only the raw ghost's zero input.
Put \(M=\operatorname{diag}(v_O)^{-1}N_{OO}\operatorname{diag}(v_O)\)
and \(z=\rho/v\) there. It follows that
\(M y^j=y^{j+1}/(j+1)+a_jz\) for \(j=0,1,2\).
This uses no ordinary reverse order claim.

If the first retained living reverse clock is \(t\ne0\),
strictness makes \(z\) on that row nonzero and calibrates the
three constants. After a nonzero scaling of \(z\), the
second retained living row, with clock \(s\) and sole earlier
tap \(m\), gives
\[
           m=s-z,\qquad 2tm=s^2-tz,\qquad
                              3t^2m=s^3-t^2z.
\]
The [cleared two-row identities](../erk12-eighteen-two-ghost-f6six-q2-end/README.md#2-the-first-two-actual-offmask-reverse-rows)
give \(s(s-t)^2=0\). At \(s=t\), the two \(z\) values agree;
since \(w=R_1(c)\rho/v\) this gives identical features,
impossible. Thus \(s=0,z=0,m=0\).
If the very first retained clock is zero, nonzero \(z\)
there would make every \(a_j\) zero. Then the first nonzero
retained \(y\) would violate the quadratic equation in
(1), as all earlier retained \(y\) are zero. Such a nonzero
\(y\) does exist: the zero-pool masks and ghosts do not
contribute to the ordinary moments, and \(bY1=1/2\).

In both cases we have a literal retained living stage \(i_*\)
at clock \(c=1\) with \(\rho=w=0\). In primal chronology it is
one of the last two living \(\Omega\) rows. If it is second
last, its actual primal tap to the last such row is zero
(the preceding \(m=0\)). It will not contaminate a later
living reveal.

If there is a spare raw ghost, it occurs before this marker
in primal chronology. To verify the assertion without a
physical clock distinctness premise, take the first nonzero
retained reverse \(y=t\), which reads \(a_1\ne0\) and
\(a_2/a_1=2t/3\) in (1) because its predecessors have zero
scalar marked inputs. At the raw ghost, \(v_g=0,\rho_g\ne0\).
If before the first nonzero living reverse row, its \(vy\)
primitive in (1) gives \(a_1\rho_g=0\), impossible. If between
the first and second nonzero living reverse rows, the two
marked input values at all its predecessors are related by
\(vy^2=t,vy\), giving \(a_2=t a_1\), impossible. The second
nonzero row exists by the ordinary weighted moments: a
scalar rule on at most two labels (including 0) cannot
integrate the squared label hull. The marker was one of
the first two living reverse rows, so the spare ghost
must occur after it in reverse. Thus the marker cannot be
a predecessor input for the raw ghost.

## 2. The actual clock-one literal marker and the square algebra

The numerical \(e_{i_*}\) is in true \(E_6\) because every
row of \(W\) has zero there. A genuine order-eleven product
with any \(F_5\) pure makes \(F_5\) zero there (since
\(b_{i_*}\ne0\)); consequently \(F_6\) is zero there too.
Its scalar model is \(F=XD_5\), where
\[
 D_5=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
Indeed the model has degree at most six, original anchor
zero, value 1 at the marker, and its five moments after
the \(1-X\) mark are zero. The usual \(X(1-X)\) orthogonal
line gives this unique normalization. Its ordinary weight
is \(\int_0^1 XD_5=1/42\). In particular
\[
                (XD_5)(c)=e_{i_*}+u_*+wQ(c),\qquad
                       u_*\in U,\quad\deg Q\le2 .              \tag{2}
\]
The real physical terminal need not be this marker.
Marking by \(C-I\) gives the first comparison relation with
scalar polynomial \(X(X-1)D_5\); its one shift accounts for
the second relation at \(E_8\). These exact ranks justify
the following square gauge in the real \(E_8\):
\[
                   w^2=H_0(c)+u_2+wT(c),\qquad
         \deg T\le4,\quad H_0=\zeta X(1-X)D_4 ,
                                                        \tag{3}
\]
where \(u_2\in U\), \(D_4=42X^4-84X^3+56X^2-14X+1\).
In fact subtract the two numerical comparison relations
to reduce the scalar degree to at most six. The true
origin and marker reads give two zeros; the true
grade-eight square and four ordinary moments give the
\(X(1-X)\)-orthogonal quartic line. The two fixed adjacent
Jacobi polynomials \(D_4,D_5\) are coprime. The companion
independently verifies their coprimeness by the guarded
split at 181.

Here \(H_0\ne0\). If it were zero, every head on \(\Omega\)
would fit \(w=T(c)\). The true first moments through degree
seven then require at least nine different living head
labels: in at most eight, every first pool is zero, while
a fitted head has only one actual feature per clock and
all thirteen \(\Omega\) features are distinct. Comparing
(2) gives \(XD_5=TQ\) as a polynomial identity. Let
\(M_0=X\) if \(T(0)\ne0\), and \(M_0=1\) otherwise.
Take the genuine grade-five input \(M_0(c)(T(c)-w)\),
cleared on all three masks using their indicators.
It is nonzero by scalar separation at grade five.
Its first nonzero read has nonzero clock, \(w=0\)
and no mask, hence the true \(F_6\) vanishes there.
By (2) its clock is 1 or an omitted \(D_5\) root.
Thus exact strict advance forces \(J[M_0T]\) zero there,
contrary to the checked
[fixed omitted-factor gate](../erk12-eighteen-six-pure-surplus/README.md#2-low-degree-multipliers-and-a-one-primitive-fixed-factor-gate).
The test applies to the literal raw ghost too if that is
the first mismatch; no positive raw ghost weight is used.

If the original literal origin \(e_1\) were in \(E_6\),
its own genuine model, after marking by \(C\), must produce
the same first relation. The exact origin value then makes
its model \((X-1)D_5\). Comparing the two marked numerical
relations forces the polynomial identity between the head
parts: if \(Q_0\) is the origin head polynomial, then
\(XQ_0=(X-1)Q\). Indeed the first formal comparison relation
is unique and its head coefficient is unique in the
clock complement. Thus \(Q=Xq\) with \(\deg q\le1\).
Subtracting the two unmarked models gives
\(D_5=wq\) on every \(\Omega\) feature except the two markers.
There are eleven such distinct features. If \(q=0\), its
five possible clocks with at most two amplitudes give
at most ten features. Otherwise use
\[
                  D_5^2-D_5 qT-H_0q^2 .
\]
It is a nonzero polynomial of degree at most ten, by
evaluation at a \(D_5\) root where \(q\ne0\) and
\(H_0\ne0\). Each clock with \(q\ne0\) accounts for at
most one feature; at a common root the polynomial has
multiplicity at least two and there are at most two
solutions of the true square equation. This contradicts
eleven distinct features, counting repetitions with
their actual possibilities. Hence \(e_1\notin E_6\).

In case 1 this forces \(c_g=0\): if \(c_g\ne0\), the
origin is living and \(w_1=0\) would imply \(\rho_1=0\)
via \(R_1=\kappa(X-c_g)\), giving \(e_1\in E_6\).
In case 2 the same reasoning gives \(\rho_1\ne0\) and
\(R_1(0)=0\). In all cases now
\[
                              Bw=\kappa C\rho,\quad\kappa\ne0.
                                                        \tag{4}
\]

## 3. The forward-only central model rule at degree six

We will use the precise
[forward-only feature argument](../erk12-eighteen-two-ghost-f6six-feature-exit/README.md#4-exhausting-central-reveal-chronologies)
on the same five fixed virtual roots of \(D_5\).
Here is its budget shift. Suppose the scalar numerator of a
genuine grade-five input has all coefficients free through
degree \(6-t\), where \(0\le t\le2\) is the number of
common roots. At a normal reveal its numerator must vanish
(at a numerical real label outside the fixed virtual roots);
at a common clock the first reveal ties its virtual model
to a finite nonzero multiple of the numerator, and its
second reveal forces both zero. At an unbegun clock the
virtual value is free even at a fixed numerator. The scalar
model itself is anchored through degree five, so its
genuine primitive at virtual nodes is the same \(\mathcal J\).
Assume the actual causal output pays one more numerator
degree and the two adjacent reveals have no unaccounted
predecessor. Then the exact argument applies: its rooms
are \(zP_{6-m-u}\) plus the free axes, where \(u\) is the
number of unbegun roots. The central cuts are therefore
**4 and 5** in place of 5 and 6, and the only putative two
consecutive openings are in slots **5 and 6**.
Everything in the linked argument depends only on these
degree-zero, -one and -two rooms, their consecutive reveal
updates, and the fixed model operator. In particular:

- no free axes with all roots open uses the two
  full-support spaces or the fixed switch test;
  with a completed node the missing-node test applies;
- one free axis with no missing node is ruled out by
  the one-free \(P_1\) or \(P_0\) rigidity, or the two
  consecutive opening identities;
- one complete and one free uses the off-diagonal
  derivative and the nonzero integral columns;
  two free axes use the Cauchy columns at the preceding
  normal step.

This is a forward primitive rule only, not a replacement
of the original tableau by its feature quotient. Copies
read the same tested input; only a first feature reveal
adds a constraint. The marker in §1 is either later or
has zero tap to every tested successor, and actual mask
reads are always separately cleared by \(U\).

## 4. Single feature at numerical zero: eleven actual head reveals

This covers case 2 and case 1 when the spare raw ghost is
the physical origin. On \(\Omega\) the only feature at
numerical zero is the actual origin, with head value zero:
any living peer there would also have \(w=0\) by (4), and
would give identical features. There is no other raw spare
ghost. Except for the marker, twelve actual features
satisfy \(XD_5=wQ\). If \(Q=0\), the six fixed roots of
\(XD_5\), with only one feature at zero and at most two
elsewhere, permit at most eleven features. For \(Q\ne0\)
the polynomial
\[
                   (XD_5)^2-XD_5 Q T-H_0Q^2
\]
has degree at most twelve and is nonzero by evaluation at
a \(D_5\) root not a root of \(Q\). The twelve features
saturate the degree/multiplicity count. It follows that
\(Q(0)\ne0\) (a shared zero would already cost two
multiplicities for just one feature), and each common
root of \(D_5,Q\) has two physical features. The remaining
eleven features are all living nonzero heads, since a
dormant offmarker feature would require a common root of
\(XD_5,H_0\), which can only be zero.

Put \(K_0=\gcd(D_5,Q)\), \(t=\deg K_0\le2\),
\(D_0=D_5/K_0\), \(Q_0=Q/K_0\). Write the genuine grade-five
input as \(f(c)+wv(c)+u\) with \(f=X\widetilde f\),
\(\widetilde f\in P_4\), \(v\in P_1\), and clear all actual
mask reads using \(u\in U\). The numerator after dividing out
the fixed origin factor is
\[
                         \Pi=Q_0\widetilde f+D_0v\in P_{6-t}.
\]
Its kernel consists exactly of \(\widetilde f=D_0p,v=-Q_0p\),
\(p\in P_{t-1}\). The dimensions prove surjectivity and the
common model values \(f(\gamma)\) are free at fixed numerator
by interpolation. A normal physical head has nonzero clock,
and its input equals \(c\Pi/Q_0(c)\). At a common \(\gamma\),
use the genuine localized input with scalar
\(XD_5/(X-\gamma)\) and head coefficient
\(-Q/(X-\gamma)\), with all real masks cleared. It is
zero at all earlier feature reads other than its own
cohort and the harmless literal marker. The omitted
primitive \(J[XD_5/(X-\gamma)](\gamma)\ne0\) proves the
first amplitude and its mismatch are nonzero: if the
first amplitude were zero the exact advance could not
cancel the scalar value; if it fitted the canceled
ratio, both causal reveal outputs would be zero at
two distinct amplitudes, again impossible. Thus the
first reveal ties \(f(\gamma)\) to a finite nonzero multiple
of \(\Pi(\gamma)\); the second kills both.
The true \(Jf\) has degree at most six and origin anchor,
and through \(F_6\) the output head degree is at most two;
after the same division by \(X\) the numerator bound is
\(7-t\). This gives precisely the central rule of §3.
There are enough real reveals (eleven); all actual ghost
and repeated-clock guards were accounted for.
Thus these cases are impossible.

## 5. A genuinely internal raw ghost at clock zero

The physical origin is living in this last case 1. The spare
raw ghost \(g\) at clock zero has \(w_g\ne0\) by distinct
features and \(w_1=0\). Thus (2) gives \(Q(0)=0\).
In fact \(\chi_0=e_1-(\rho_1/\rho_g)e_g\in E_6\)
by \(W=K+\rho P_2\), and its model is \((X-1)D_5\)
from the same \(C\)-mark and actual origin anchor. We do
**not** assert the literal origin is in \(E_6\).
Writing \(q=Q/X\) gives \(D_5=wq\) on all ten living
features other than the two living endpoint markers
(the raw ghost excluded). All ten are nonzero heads,
since (3) precludes \(w=0\) at a \(D_5\) root.
There is no other living offmask feature at zero by (4).

If \(q\ne0\), the degree-ten eliminant above is nonzero
and saturated on the ten features: every common root
of \(D_5,q\) has two actual features. There are at most
one such root. With \(K_0=\gcd(D_5,q)\), \(t=\deg K_0\),
use the usual numerator
\[
                  \Pi=(q/K_0) f +(D_5/K_0)v\in P_{6-t},
       \quad f(0)=0,\ \deg f\le5,\quad v\in P_1 .
\]
The kernel is \(f=(D_5/K_0)p,v=-(q/K_0)p\),
\(p\in XP_{t-1}\), so the same numerator surjectivity and
common free values hold. On the raw physical ghost
at zero the actual input is \(w_g v(0)\), which vanishes
exactly when \(\Pi(0)=0\).
The output primitive also has zero anchor and the
same test for its new numerator. The raw ghost thus
supplies **one extra genuine normal reveal at zero**,
distinct from all ten heads and not interchangeable
with the literal origin. No earlier marker can affect
it by §1. At a nonzero common root, the true localized
input with scalar \(XD_5/(X-\gamma)\) and head
\(-Xq/(X-\gamma)\) is zero on the raw ghost by the
\(X\) mark, and gives the same two nonvanishing guards
from its actual primitive. The one higher grade pays
numerator \(7-t\), so §3 again applies to the eleven
reveals.

Finally let \(q=0\). Exactly two distinct nonzero
amplitudes occur at each of the five roots of \(D_5\).
All five first reveals must precede every completion.
Indeed if \(\alpha\) is still unbegun when both actual
features at \(\gamma\ne\alpha\) have revealed, choose
the anchored scalar input modeled by the virtual
unit vector \(e_\alpha\) and with head factor zero.
All earlier inputs, including the raw zero-clock ghost,
are then zero on the tested causal prefix after mask
clearing, except possibly the harmless marker.
The two zero advances at \(\gamma\) would give
\((\mathcal J e_\alpha)_\gamma=0\), contrary to the fixed
nonzero integral entries.

Let \(z(\gamma)=-w_{\rm first}(\gamma)\ne0\) on the five
fixed model nodes. After a fixed root opens, its
remaining condition is \(f(\gamma)=z(\gamma)v(\gamma)\);
a completion also kills \(v(\gamma)\). The raw ghost
imposes \(v(0)=0\) once it reveals. Here \(v\in P_1\)
and its primitive's new head factor is through \(P_2\).
There are three exhaustive placements of this raw reveal:

- **Before the fourth opening.** At the final two
  consecutive openings the prior factor \(v(0)=0\)
  makes the input multiplier \(Xz\). The exact flags
  are \(H(XzP_1+\mathbb R e_\gamma)=XzP_0+
  \mathbb R e_\alpha+\mathbb R e_\gamma\) and
  \(H(XzP_1)=XzP_0+\mathbb R e_\gamma\).
  These are precisely the forbidden double opening
  flags in the linked forward-only result.
- **Between the fourth and fifth openings.** Its
  step gives \(W=zP_1+\mathbb R e_\gamma\) and
  \(W^+=CW\) (the free node \(\gamma\ne0\)).
  The one-free \(P_1\) rigidity excludes it.
- **After the fifth opening.** If the next reveal is
  a completion at \(\gamma\), it gives a full-support
  \(zP_1\) flag for \(H(C-\gamma)\), forbidden at an
  interior model node. Otherwise the next reveal is
  the raw ghost, giving the full-support \(H C\) flag.
  Fixed rigidity makes \(z\) proportional to \(X^j\)
  at the model nodes for \(1\le j\le4\). The following
  completion has input room \(XzP_0\), but its true
  anchored primitive has nonzero read at that
  nonzero completion clock: the input model is the
  actual monomial \(X^{j+1}\) through degree five.
  This contradicts the paid completion requirement.

Hence this last internal raw-ghost case is impossible
as well. The mathematical arguments use only the
original grade-five and grade-six forward models
after the three genuine weighted backward scalar
discrepancies in (1). No result is asserted for a
remaining living mask of size two with two pure
ghost axes, or for minimum-backward charts.

The portable Lean module checks the new cleared raw
ghost exclusion and the fixed neighboring Jacobi
non-common-root certificate; the full rooted model
and chronology argument is written.
