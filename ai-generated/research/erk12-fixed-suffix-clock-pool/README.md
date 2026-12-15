# An exclusion of one fixed real ERK12 suffix

**Result.** The exact physical suffix below cannot extend to a real
strict aligned order-twelve width-nineteen tableau with
\((f_5,f_6)=(5,7)\) and the stated invariant backward rank two.
This uses genuine rooted spaces, not merely the seven-row word
class. It does not exclude the unrestricted nineteen-stage case.

## Exact input data

Use rooted grade equal to tree size minus one. Assume a genuine
strict aligned order-twelve tableau, \((f_5,f_6)=(5,7)\), with
\(K=L_3\) clock invariant of dimension two. The numerical premises below describe the
specific physical suffix (rows 12–19) in [the replay](replay.py).
The replay checks these data exactly. It does not certify membership
in the genuine rooted spaces or the existence of a full tableau.

* The genuine \(Q\in E_5\) is \(\rho e_{12}+\lambda e_{19}\), with
  \(\rho\ne0\), model \(p\) of degree at most five and
  \(p(1)=\lambda\ne0\). The living unit \(T=e_{19}\) is in \(E_6\).
* The primal clocks on 13,14,15,16 are respectively
  \(1/2,1,(1+a)/2,(2-a)/2\), with \(5a^2-5a+1=0\).
  Rows 17 and 18 have one common, distinct clock \(t\).
  Put \(\delta=a_*=1/2\), \(G=AQ/\delta\) and
  \(Z=(C-a_*I)/\delta\).
  On 13–16 the entries of \(G\) are all one; at 17–18 they are zero.
  The suffix replay gives
  \[
  b\odot\big((A/\delta)ZG-Z^2G/2\big)
  =(23/960)(e_{14}^{\mathsf T}-e_{19}^{\mathsf T}).
  \]
  In particular \(b_{14}\ne0\); \(b_{15}=b_{16}=5/12\).
* Restriction of the genuine rows \(L_5\) to 12–19 has rank five;
  restriction of \(K\) to 17–18 has rank two.

## Apply the paid growth lemma

Take \(W=\operatorname{Ann}(E_6)\). Anchored separation gives
\(\dim W=19-(7+f_6)=5\), so restriction to the suffix is injective.
Spectral projection to the clock \(t\) preserves \(K\); it still
has rank two on 17–18, hence all of \(K\) is supported at \(t\).
Every row of \(W\) vanishes at 19 and 12 by \(T,Q\).
Thus restriction to 13–16 has kernel exactly \(K\): in the kernel
the only remaining suffix coordinates are at 17–18, and can be cleared
by \(K\). Its image is the three-dimensional zero-sum space on
four distinct clocks, by pairing with \(G\). Restriction to these four coordinates intertwines right clock
multiplication wherever it is defined; this zero-sum space contains no nonzero
invariant subspace, so \(K\) is the maximal invariant part of \(W\).

Let \(R=(A/\delta)ZG-Z^2G/2\in E_8\), without assigning it a zero
original model. For every actual \(v\in F_3\), the paid \(R\odot v\)
and \(T\odot v\) pairings give \(v_{14}=v_{19}=0\).
In \(W/K\), the images of \(BF_3\) and their two paid clock marks
therefore all lie in the two-dimensional zero-14 subspace of the
four-coordinate zero-sum space. The
[paid growth lemma](../RK-CLOCK-POOL-QUOTIENT-ERK12.md#paid-defect-growth-in-the-clock-pool-quotient) with \(m=6,n=5,j=3\)
would require dimension at least three for a nonzero starting
image. Thus \(BF_3\subseteq K\): every living off-\(t\) row is
exact through grade three.

If \(f_3=3\), strict growth and \(f_5=5\) give \(f_4=4\).
The [invariant-intermediate debit](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
at grades four and five forbids invariant \(F_3,F_4\), since
each gain is one. Therefore \(F_4=F_3+CF_3\) and \(F_5=F_4+CF_4\).
It follows that \(BF_5\subseteq K\). But \(Q-p(c)\in F_5\)
has entry \(-\lambda\) at living 14, contrary to \(K\)'s support.
Thus \(f_3=2\). If \(f_4=3\), the same first step gives
\(BF_4\subseteq K\) as well.

## The five-proper-clean check at \(f_4=3\)

Put \(d=Ac-c^{\odot2}/2\). If there are at least two dirty
labels, the [existing clean-support rank argument](../erk12-nineteen-clean-clock-requirement/README.md#1-the-clean-support-rank-test)
gives \(d_i=L(c_i)\) on the dirty rows for a quadratic \(L\).
With a single dirty label, \(d^2\) must be proportional to \(d\):
if independent and in \(F_3\), the two localized columns span an
invariant \(F_3\); otherwise \(F_4=F_3+\langle d^2\rangle\) is
invariant since \(CF_3\subset F_4\) and \(d^2\) is localized.
Both violate the grade-four debit. Thus in all cases \(d_i\)
is constant among dirty rows at each clock. As \(Bd\in K\),
its clock pools vanish, so all dirty-only output pools vanish.

With exactly five proper clean clocks, the original quadrature
therefore lives on those five labels and the two endpoints.
Testing \(X(1-X)\) times their monic nodal times \(P_4\) makes
the nodal proportional to the global \(D_5\).
But living row 15 is off-\(t\), hence truly clean, and
\(D_5((1+a)/2)=(51-112a)/200\ne0\). This excludes five proper
clean labels for this fixed suffix at \(f_4=3\).

## The two repeated rows have different paid defect budgets

Put \(\gamma=1-t\), \(k=\ell_2=b^{\mathsf T}\!(I-C)A-b^{\mathsf T}\!(I-C)^2/2\), and \(u=kA\),
where \(b\) is the column of ordinary weights. At physical rows 17 and 18 their coordinates are
\(k=(0,-\gamma^2/2)\) and \(u=(-\gamma^3/4,0)\):
both weights are 1, \(A_{18,17}=\gamma/2\), and the terminal is at
one. Thus \(k,u\) span \(K\), and \(k\) annihilates \(E_9\).

The grade-nine column \(AR\) is zero on the prefix and has coordinates at 17 and 18 \((-A_{17,14}/2,0)\), with \(A_{17,14}=(9-15a)/32\ne0\).
Consequently \(u(AR)\ne0\). Since \(Bd\in K\) and the genuine
product \(d\odot AR\) costs \(2+9=11\), \(Bd\) is a multiple of
\(k\). **Row 17 is quadratically clean.** If at least two dirty
labels occur, \(f_3=2\) makes \(F_3=\langle d,Cd\rangle\), so it
is also cubic-clean.

Every same-clock row in \(W\) belongs to \(K\), its maximal
invariant part. For \(z\in E_2\), \(u\odot z^{\mathsf T}\) is
such a row, by \(E_2\odot E_6\subseteq E_8\). Likewise
\(k\odot z^{\mathsf T}\in K\) for \(z\in E_3\), using \(kE_9=0\).
Their separate late pivots then give
\(u\odot d^{\mathsf T}=0\) and
\(k\odot z^{\mathsf T}=z_{18}k\) for \(z\in E_3\).
The zero sum and nonzero late pivot of \(u\) require an earlier
clean peer at \(t\).

If \(d_{18}\ne0\), the earlier nonzero coordinates of \(k\) are exactly
the living dirty peers at \(t\), all matching the true cubic
profile of 18. Their ordinary weights sum to \(-1\), since
\(Bd=(d_{18}/k_{18})k\) and \(b_{18}=1\).
They are disjoint from the nonempty earlier support of \(u\).
In particular, overlap of the two earlier supports, or just one
earlier **physical** peer, forces \(Bd=0\): all living rows are
quadratically clean, but zero-weight rows need not be. No earlier
coordinate was discarded in the \(K\) reconstruction: 17 and 18
are independent pivots, so the earlier coordinates are free within \(K^\perp\).
Merely one earlier *living* peer does not suffice: the required
clean peer could have zero weight. The local profile reads
\((s,v,s,v)\) at two earlier peers and rows 17,18 with weights
\((0,-1,1,1)\) are consistent with the two separate copy equations
and the signed square for \(d=(0,1,0,1)\). This is only a local
pairing example, not a tableau.

This argument does not also force \(d_{18}=0\):
\((A^2R)_{18}=(\gamma/2)(AR)_{17}\ne0\), giving
\(b(d\odot A^2R)=d_{18}(A^2R)_{18}\), but this single further
test costs \(2+10=12\), outside ordinary order twelve. Every
paid product \(b(d\odot h)\), \(h\in E_9\), already vanishes on
the surviving \(k\)-line.

## The genuine grade-five lift restricts the dirty clock count

Call a clock dirty if some physical row there has \(d_i\ne0\);
zero-weight rows count. Write \(S=\{i:d_i=0\}\), the clean
physical rows. In a one-gain step \(F_5=F_4+CF_4\), if an
actual \(F_5\) column is nonzero at two distinct clean clocks,
the restriction \(F_5|_S\) has rank at least two. Otherwise
\(F_4|_S=F_5|_S\) would be one clock-invariant line, which can
be supported at only one clock.

For the fixed real suffix at \(f_4=4\), the one-gain equality
follows from the invariant-intermediate debit and \(f_5=5\).
Use \(v=Q-p(c)\in F_5\). The six paid clock moments on \(Q\)
pin its model \(p\) by the nonsingular degree-five Hilbert matrix;
the replay checks these moments. Living unit row 14 is clean by
\(BF_3\subseteq K\) and \(1\ne t\); row 17 is clean by the
paid pairing of \(d\) with \(AR\). The two coordinates of this defect are \(-\lambda,-p(t)\),
where the exact replay gives
\(t=1-a/3\) and \(p(t)=-(357+749a)/1080\ne0\) for both real
roots \(0<a<1\). Thus the kernel of restriction from \(F_5\)
to clean rows has rank at most three.

The genuine product \(d\odot E_3\) belongs to that kernel.
It contains \(dP_3(c)\), so the number \(m\) of dirty labels
is at most three by Vandermonde. If \(m\ge2\), the actual
\(f_3=2\) gives \(F_3=dP_1(c)\). Hence
\[
 d\odot E_3=dP_3(c)+d^{\odot2}P_1(c),\qquad
 \dim(d\odot E_3)=m+\min(2,\nu),
\]
where \(\nu\) counts dirty labels with nonconstant \(d_i\)
among their dirty physical rows. Indeed \(dP_3(c)\) already
contains the separate \(m\) localized \(d\)-lines. Modulo
these, \(d^{\odot2}\) contributes exactly at the \(\nu\)
nonuniform labels, and its two marks evaluate \(P_1\) there.
Thus at three dirty labels all are uniform, and at two dirty
labels at most one is nonuniform. These trace arguments are
field algebra under their hypotheses; the application is only
to the fixed real suffix.
Run the fixture and the numerical premises with `python3 -B replay.py`
from this directory. The written argument is not a Lean certificate.

## At quartic rank three only one dirty clock remains

For the fixed physical ERK12 suffix, a genuine completion with
\(f_4=3\) cannot have four dirty clock labels. In fact it can have
only one. A dirty label counts any physical row with
\(d=Ac-c^{\odot2}/2\) nonzero, including zero-weight rows.
This is not an exclusion of arbitrary zero-reflected-clock suffixes.

### The saturated four-dirty boundary

Use the fixed-suffix notation above:
\(T=e_{19}\), \(Q=\rho e_{12}+\lambda T\in E_5\), \(v=Q-p(c)\),
\(P=\rho e_{12}\), \(G=AQ/\delta\), and \(t=c_{17}=c_{18}\).
Living unit 14 is clean by \(BF_3\subset K\); the paid raw-clock
calculation gives clean 17, with an earlier physical clean peer
at \(t\). The evaluations at the two distinct clean clocks of \(v\) are nonzero, since
\(p(1)=\lambda\) and \(p(t)=-(357+749a)/1080\ne0\).
The six paid ordinary clock
moments on genuine \(Q\) identify the replay's model \(p\)
by Hilbert separation. The clock spread \(V=F_5+CF_5\) has rank
at most six: rank seven would make it all of \(F_6\), whereas
the [full-spread exclusion](../erk12-nineteen-aligned-five-seven-full-spread-fourth-rank/README.md)
forces \(\dim L_4=3\) there and the fixed suffix restriction of \(L_4\)
already has rank four. Since \(v,Cv\) give two independent clean
traces, \(V\) has at most four dirty-supported dimensions.
It contains \(dP_4(c)\), so there are at most four dirty labels.

If there are exactly four, \(F_3=dP_1(c)\), \(F_4=dP_2(c)\) and
\(F_5=U+\mathbb R v\), \(U=dP_3(c)\), by ranks and the clean coordinates.
The product \(d^{\odot2}\in F_4\) gives \(d_i=D(c_i)\) at each
dirty row for a quadratic \(D\). Thus \(U\) is exactly the four
localized dirty lines. All dirty-only ordinary pools vanish, as
\(Bd\in K\) has vanishing clock pools and \(D\) is nonzero on dirt.

The rank-five \(W=\operatorname{Ann}(E_6)\) restriction to 12–19
makes the \(E_6\) kernel on rows 1–11 exactly
\(\langle P,T,G\rangle\). These three known columns are independent
by their suffix coordinates. The genuine sixth adjoint
\(\ell_6=b^{\mathsf T}\!(I-C)^5A-b^{\mathsf T}\!(I-C)^6/6\) annihilates \(E_5\); the replay
gives \(\ell_6(G)=-1/115200\ne0\), and \(\ell_6(P)=\ell_6(T)=0\).
From \((C-I/2)Q=(\lambda/2)T\) and \(p=(\lambda/2)XD_5/(X-1/2)\),
\(T\) has the genuine model \(XD_5\) of exact degree six. Thus
the corresponding \(E_5\) kernel is exactly \(\mathbb RQ\), and its prefix rank is
ten. On rows 1–11, \(v=-p(c)\), so \(E_5\) restricts to scalar
degree at most five plus \(U\). Rank ten demands that all four
dirty labels have appeared, and that the scalar rank modulo
\(U\) is six. Indeed, all values on dirty rows of any scalar polynomial
can be cleared by \(U\) since \(D\) is constant along the dirty
part of each fibre. Thus at least six distinct clean labels
already occur there; there are at most seven physical clean
rows. The earlier clean labels include 0 and \(t\), the latter
by the earlier clean peer forced by the advance of the second adjoint. These
are physical labels, so the earlier peer at \(t\) is included
even if its ordinary weight is zero.

### Two small scalar eliminations

Let \(\Lambda\) be Lebesgue integration minus the fixed clean
suffix outputs. On polynomials multiplied by \(X(X-t)\) it is
equivalent to subtracting **all** fixed suffix weights: the
only possibly dirty suffix row 18 is at \(t\). All dirty-only
pools vanish, so the monic nodal \(N=X(X-t)q\) of all earlier
clean physical labels satisfies \(\Lambda(Ns)=0\) for
\(\deg s\le11-\deg N\): every earlier weighted clean term
vanishes, whether or not each nodal root carries nonzero weight.

Work in \(\mathbb Q(a)\), \(5a^2-5a+1=0\), at the localization
of \(\mathbb Z_{(19)}[a]\) for the specialization \(a\mapsto9\)
in \(\mathbb F_{19}\). All exact suffix weights and moments
used have denominators prime to 19. For six labels, the
first four equations for the monic quartic \(q\) have determinant
4 modulo 19. Their actual real solution is the unique
Cramer solution in \(\mathbb Q(a)\) and is integral at this place;
the next required equation has residual 8 modulo 19, impossible.
For seven labels, the five equations for the monic quintic
\(q\) have determinant 13, so the same Cramer argument applies.
The monic hull \(M=(X-t)q\) of the
nonzero earlier clean labels then has ascending coefficients
\[
                         M\equiv[1,9,13,1,12,13,1]\pmod {19}.
\]

The [uniform first-eight proof](../erk12-three-layer-uniform-first-eight/README.md)
through its evaluation at physical row 7 uses only the above spaces through
grade five, four distinct dirty labels, and \(D(0)\ne0\);
its later fifth-dirty step is not used. The intercept guard
here is simple: if \(D(0)=0\), then \(D(c)-d\) and its clock
mark vanish strictly before the first nonzero clean clock
\(\sigma\). Their primitive discrepancies are in \(F_3,F_4\),
so \(JD(\sigma)=J(XD)(\sigma)=0\). For
\(D=X(u+vX)\) and \(\sigma\ne0\), these two equations give
\(u=v=0\), impossible. Literal incoming-row duplicates are
excluded by the [real width-eighteen lower bound](../erk12-eighteen-last-minimum-complete/README.md).

The cited proof now gives distinct nonzero clean
\(x=c_5,y=c_7\) with
\(v_7/v_5=(y/x)^3(6(y/x)^2-15(y/x)+10)\), and \(v_5\ne0\).
Since \(v_i=-p(c_i)\) on the prefix, the polynomial
\[
 B(X,Y)=\frac{X^5p(Y)-Y^3(6Y^2-15XY+10X^2)p(X)}{Y-X}
\]
must vanish at the pair \((x,y)\) of roots of \(M\).
The [small exact replay](quartic_rank_three.py) computes determinant 3
modulo 19 for multiplication by \(B\) on the 36-dimensional
quotient by \(M(X),M(Y)\). The division by \(Y-X\) is a
monic polynomial division with zero remainder (the numerator
vanishes on the diagonal); no nonunit scalar is divided.
As \(M\) is monic, the quotient has the integral basis
\(X^iY^j\), \(0\le i,j<6\); hence the reduced determinant
really is the specialization of the original determinant.
Thus \(B\) is a unit over \(\mathbb Q(a)\) in that quotient,
and cannot vanish at any such pair. This excludes four dirty
labels in both real orientations; no real roots of the residual hull were fitted.

Finally \(d\ne0\) by explicitness. Two dirty labels would make
\(F_3=dP_1(c)\) invariant, and three would make
\(F_4=dP_2(c)\) invariant. Both violate the gain-one
[invariant-intermediate debit](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
at grade four. Hence only a single dirty label remains at \(f_4=3\).

Run `python3 -B quartic_rank_three.py`. It reuses the existing
fixture and generates no new tableau.

## The remaining single-dirty quartic-rank-three case is impossible

The preceding reduction leaves one dirty clock \(\theta=c_2\)
if \(f_4=3\). Here \(c_2\ne0\), since otherwise row 2 duplicates
the zero first row. Put \(u=Ad\) and retain \(v=Q-p(c)\);
a row is **core-clean** if both \(d,u\) vanish there.
We exclude this case only for the fixed real physical suffix.

### An invariant four-dimensional two-layer core

The nonzero \(d\) has one constant amplitude \(d_2=-\theta^2/2\)
on its dirty support, as proved above. Row 3 cannot be dirty at
\(\theta\) or clean at zero: \(Ac=0\) in either case would kill
\(A_{32}\) and make it a literal duplicate. Thus \(s=c_3\ne0\),
\(d_3=0\), and \(u_3=-\theta s^2/4\ne0\).
Consequently \(F_3=\langle d,u\rangle\) and
\(F_4=\langle d,u,Cu\rangle\) by the grade-four invariant debit.
That debit also makes \(F_4\) noninvariant, so
\(U=d\mathbb R+uP_2(c)\) has rank four in \(F_5\).
At living off-\(t\) rows 13 and 14, \(U\) vanishes by
\(BF_3\subseteq K\), whereas \(v\) is nonzero at both (distinct)
clocks. Thus \(F_5=U+\mathbb Rv\), and \(U\) is invariant:
otherwise \(U+CU\) would give five dimensions in \(F_5+CF_5\)
and \(v,Cv\) would add two, contradicting the rank-six spread.

There is just one more dimension in \(F_6\). It is supplied by
\(g=G-Jp(c)/\delta\), where \(J\) is primitive from zero:
at living off-\(t\) row 12, \(U,v,Cv\) vanish and
\(g_{12}=-231/256\ne0\). Thus \(F_6=U+vP_1(c)+\mathbb Rg\).
The true product \(du\in F_5\) lies in \(U\) by its zero coordinate
at row 14. The true square \(u^2\in F_6\) also lies in \(U\):
the coordinate at 12 removes \(g\) and the coordinates at 13 and 14 remove the
affine \(v\)-factor. On every clock this makes all nonzero
\(u\)-values on quadratically clean rows equal. Moreover \(du\)
is supported at \(\theta\), so in \(U\) it is a combination of
\(d\) and the \(\theta\)-piece of \(u\). Row 2 removes the
\(d\)-coefficient. Thus if \(du\ne0\), no quadratically clean
row at \(\theta\) can have \(u\ne0\).

### The first two nonzero core-clean clocks

The low actual primitives here are those in the
[first-six calculation](../erk12-nineteen-nonneutral-four-three-first-six/README.md#1-the-actual-primitive-inlet-and-physical-fourth-row):
\[
 Ac^2=c^3/3+(2\theta/3)d+\beta u,\qquad
 Ac^3=c^4/4+(\theta^2/2)d+L(c)u,\qquad
 Au=\mu(C-sI)u,
\]
where \(\beta=(4s-6\theta)/(3\theta)\) and \(L\) is affine.
These follow from \(F_3,F_4\) and the literal first rows.
Before making any disjointness assumption, a dirty row 4
would be a duplicate of row 2: its quadratic and cubic
primitive reads reduce to
\(\theta A_{42}+s A_{43}=0\) and
\(2s\theta A_{42}/3+s^2 A_{43}=0\).
Nor can a clean row 4 have \(A_{43}=0\), which by these same
two equations gives a duplicate of 1 or 3. Thus \(u_4\ne0\)
from \(Au\), and with \(R=c_4/s\) the cited calculation gives
\(R\ne0,1\), \(\Delta=3-2R\ne0\),
\(u_4/u_3=R^2\Delta\) and \(\mu=1/\Delta\).

A dirty row 5 with \(u_5=0\) would again duplicate row 2.
For a dirty row 5 with \(W=u_5/u_3\ne0\), put \(S=\theta/s\).
Use the same four primitive equations of the cited proof,
but the nominal quadratic, cubic and quartic contributions
at the dirty row cancel against its \(d\)-terms. In the notation
\(Y=A_{53}/s,\ Z=c_4A_{54}/s^2\), the resulting first two
equations give \(Y+Z=-W/2,\ (R-1)Z=W/6\).
The \(Au\) equation then gives
\((S-1)/\Delta=-(R+1)/3\).
The quartic equation is \(Y+R^2 Z=W M(S)\), with the same
already calibrated \(M(S)=-1/4-(R-1)(S-1)/(4\Delta)\).
It now states \((R-2)/6=(R^2-4)/12\), so \(R=2\) and
\(S=2\). Thus row 4 would be clean with \(u_4\ne0\) at the
same \(\theta\) where \(d_5u_5\ne0\), contrary to the
one-clock product relation above. Row 5 is therefore clean.
The cited clean-row equations give
\(c_4=c_5=2s,\ u_4=-4u_3,\ u_5\ne u_4\), and
\(Au=(sI-C)u\). The clean square restriction at this repeated
clock then gives \(u_5=0\).

For a hypothetical dirty row 6 with \(u_6\ne0\), use \(S=\theta/s\),
\(W=u_6/u_3\), and \(Z=2(A_{64}+A_{65})/s\) in the same
cubic and quartic equations. Now \(Y+Z=-W/2,\ Z=W/6\), so
\(0=Y+4Z=W(S-2)/4\). Again \(\theta=2s\) is impossible when
\(du\ne0\). The dirty case with \(u_6=0\) duplicates row 2
by the quadratic, cubic and \(Au\) reads (the two \(2s\)-peers
have different \(u\)-values). Thus row 6 is clean. The
[cited sixth-row calculation](../erk12-nineteen-nonneutral-four-three-first-six/README.md#3-a-pure-fifth-grade-accessory-and-the-sixth-row-advance)
then gives \(r=c_6/s\notin\{0,1,2\}\) and
\(u_6/u_3=r^2(2-r)\ne0\). For its repeated-\(2s\) veto the
true square in \(U\) used here already provides the requisite
two amplitudes \(0,u_4\).

The three \(u\)-labels \(s,2s,rs\) already contribute three
localized lines of \(U\) independent of \(d\), by their nonzero
clean reads. If \(du\ne0\), its label \(\theta\) is different
from all three, and \(u_\theta\) is independent of \(d\) by
its zero coordinate at row 2, exceeding rank four. Hence \(du=0\).
It follows that \(U\) is the sum of four disjoint indicator
lines: one \(d\)-block and three constant-amplitude \(u\)-blocks.

The restriction of \(E_4\) to the first six rows is onto:
scalar cubics separate clocks \(0,s,2s,rs\), \(u\) separates
4 from 5, and \(d\) separates row 2. Any matched row 7
(same clock and same indicator profile as an old row) would
read identically on \(A E_4\): their primitive models, \(U\)
reads, and \(v=-p(c)\) agree. The padded incoming rows would
then be identical. Thus row 7 is a new nonzero core-clean
row, not at \(2s\).

To identify it, use \(X=c/s\) and the normalized primitive
\(A/s\). Form the two scalar
polynomials
\[
 P_1=X(X-2)(X-1)(X-r),\qquad P_2=X(X-2)[r-(r-1)X].
\]
For each \(i\), the actual grade-four input
\(P_i(X)-P_i(\theta/s)d/d_2+P_i(1)(X-2)u/u_3\)
vanishes on rows 1–6 by the established inlet.
At the two core-clean rows 5,7 its advance is zero and the
scalar primitive discrepancy is proportional to \(v\).
Direct integration gives \(JP_2(2)=-4/3\ne0\) and
\[
 JP_2(2)JP_1(X)-JP_1(2)JP_2(X)
                 =\tfrac4{15}X^2(X-2)^2(r-X).
\]
Thus row 7 has clock \(rs\), and its \(v\)-ratio to row 5 is
\(JP_2(r)/JP_2(2)=r^3(3r^2-15r+20)/16\). Equivalently,
for \(x=c_5=2s,\ y=c_7=rs\), the same polynomial \(B(x,y)\)
from the four-dirty certificate must vanish.

### The same residual test with a second possible fixed node

The prefix \(E_5\) rank ten proved above depends only on the
fixed suffix, not on the dirty count. Here it again restricts
to degree-five polynomials and the invariant \(U\): \(v=-p(c)\)
on rows 1–11. Its four indicator blocks must already have
appeared, and at least six distinct core-clean physical labels
have appeared (at most seven core-clean rows), including 0.
The ordinary output kills each indicator, so the scalar
quadrature is entirely on core-clean rows.

At raw clock \(t\), the restriction of \(E_6\) consists of a
constant and these indicator reads: \(v,Cv,g\) are all constant
on that fibre since \(Q,G\) vanish there. It is an algebra.
Thus multiplying a raw row in \(K\) by \(d\) or \(u\) stays
in \(K\) (the product kills \(E_6\) and is clock-local).
Using the two separate late pivots of \(\ell_2,\ell_2 A\), a
core-clean late raw row therefore requires a core-clean earlier
peer at \(t\), independently of that peer's weight.

If an earlier core-clean label is \(t\), the preceding six/seven
label modular certificate is unchanged: the factor \(X(X-t)\)
kills either late raw contribution regardless of its status,
and \(B(x,y)=0\) is the identical gate. Otherwise neither raw
row is core-clean. Row 17 is already quadratically clean, so
\(u_{17}\ne0\) and \(t\) is one of \(s,2s,rs\). The latter two
are earlier core-clean at 5 and 7, so necessarily \(t=s\),
and now \(x=2t\) is a known earlier core-clean label.

In this last case subtract only late rows 12–16 and 19 from
Lebesgue. The nodal polynomial of the earlier core-clean labels
is \(X(X-2t)q\). At the same mod-19 place as above, the six-label
quartic system has determinant 7 and next residual 11; the
seven-label monic quintic system has determinant 1, with
\(q=[13,13,13,18,17,1]\) (ascending coefficients).
In the latter case \(y\ne0,x\) is a root of \(q\), with \(x=2t\)
known. The multiplication determinant of
\(x^5p(Y)-Y^3(6Y^2-15xY+10x^2)p(x)\) modulo \(q(Y)\) is
4 modulo 19, excluding that root. The same monic-basis and
local Cramer transfer as above applies. This excludes the
remaining single-dirty case and hence \(f_4=3\) for this fixed
suffix; the \(f_4=4\) alternative is not excluded.

## At quartic rank four and three dirty labels, eight early clean labels are forced

This is a necessary condition on the fixed real suffix. The three
physical dirty labels have uniform dirty amplitudes by the
clean-restriction argument above. Put \(U=dP_2(c)\); it consists
of their three disjoint localized indicator lines. Then
\[
 F_4=U+\mathbb Rw,\qquad F_5=U+wP_1(c),\qquad v=Q-p(c)\in F_5.
\]
The grade-five gain-one step was proved above.

### The one forced resolvent

At rows 13–16 the four nonzero entries \(r_i=b_i v_i\) are
known. As \(Bw,BCw\in W\), both \(b_iw_i\) and \(b_ic_iw_i\)
sum to zero across these four rows. The exact numerator
\[
 N(X)=\sum_{i=13}^{16}r_i\!\prod_{\substack{13\le j\le16\\j\ne i}}(X-c_j)
       =(5054X^2-7434X+2541)/10240
\]
has nonzero quadratic coefficient, which is \(\sum_i c_i r_i\).
Thus \(v\) does not have a constant \(w\)-multiplier: rescale
\(w\) so \(v=u_0+(C-\gamma I)w\) for \(u_0\in U\).
The four nonzero reads give \(\gamma\ne c_{13},\ldots,c_{16}\),
and the zero sum of \(Bw\) gives \(N(\gamma)=0\).
The clean row 17 with \(v_{17}\ne0\) also gives \(\gamma\ne t\).

Let \(p_\gamma=p(\gamma)\) and
\(H_\gamma(X)=(p(X)-p_\gamma)/(X-\gamma)\).
The exact check below establishes \(p_\gamma\ne0\).
No clean stage can then be at \(\gamma\): away from the two
supports of \(Q\), its pure read would be \(-p_\gamma\) but
the pure relation gives zero; the two supports were already
excluded by the clock guards. A dirty stage at \(\gamma\) has
zero ordinary weight since \(Bd\) is supported at \(t\).
Thus the following sums use only living stages and have no pole.

On dividing the pure relation by \(c_i-\gamma\), the weighted
\(u_0\)-sum vanishes fibre by fibre, since \(U\) contains each
localized dirty line. Also \(bw=0\). Ordinary quartic
quadrature now gives the exact resolvent
\[
 {\cal R}_\gamma:=\sum_i\frac{b_i}{c_i-\gamma}
  =\frac{(1/2-\gamma)^{-1}+(5/16)(1-\gamma)^{-1}
          -\int_0^1 H_\gamma(X)\,dX}{p_\gamma}.
\]
Here \(b_{12}\rho=1,\ b_{19}\lambda=5/16\).
Thus for any polynomial \(N_0\) of degree at most twelve,
the true scalar read of \(N_0(c)/(c-\gamma)\) is the integral
of its polynomial quotient plus \(N_0(\gamma){\cal R}_\gamma\).
This is rational quadrature, not an integral through the pole.

### Prefix census, moments, and remaining pencil

The same exact suffix rank test above gives prefix \(E_5\)
rank ten on 1–11: its only suffix-supported kernel is \(Q\).
On that prefix \(v=-p(c)\), so the restriction is spanned by
degree-five polynomials, \(U\), and \(w\). Therefore all three
dirty labels must occur there and the scalar rank modulo \(U\)
is six. Uniform dirty amplitudes let \(U\) clear all dirty
scalar reads, so there are at least six clean labels and at
most eight clean physical rows on the prefix. The clean nodes
include \(0,t\), whether or not the earlier clean raw peer has
nonzero weight. All dirty-only pools vanish.

For six or seven clean labels the ordinary nodal argument
above uses the same residual after subtracting the fixed suffix
outputs and multiplying by \(X(X-t)\). It does not depend on
whether row 18 is clean. Six is already excluded by the
mod-19 quartic test. At seven, the nodal \(N_0=X(X-t)q_5\)
is fixed by the ordinary quintic block. The additional
necessary rational residual read is
\[
 \int_0^1\frac{N_0(X)-N_0(\gamma)}{X-\gamma}\,dX
 +N_0(\gamma){\cal R}_\gamma
 -\sum_{i=12}^{19}\frac{b_i N_0(c_i)}{c_i-\gamma}=0.
\]
Again the factor \(X-t\) removes either raw suffix contribution
and all earlier weighted clean reads vanish by nodality.

For the [exact check](quartic_rank_three.py) reduce at
\(31,\ a\mapsto3,\ \gamma\mapsto11\). The discriminant of the
quadratic for \(\gamma\) is \(70^2\cdot795\); its field and
\(\mathbb Q(a)=\mathbb Q(\sqrt5)\) are distinct quadratic fields,
so the joint monic basis over the local ring has rank four.
Both leading coefficients are units at 31, and the two residue
roots define a specialization (hence a nonzero reduced value
also excludes the other real orientations). In this specialization
\(p_\gamma=6\), all suffix denominators \(c_i-\gamma\) are
units, and \({\cal R}_\gamma=6\). The ordinary quintic block
has determinant 18, so Cramer's rule applies at this place.
The required rational residual is 22 rather than zero.
Thus all eight earlier physical clean rows are distinct
and exactly three earlier dirty rows occur, one per label.

For the remaining monic degree-six \(q\), with \(N_0=X(X-t)q\),
there are four independent ordinary residual equations (the
quartic block already gives independence) and one independent
rational equation. Independence of the latter follows since it
reads the monic \(q_5\) above nonzero, while that polynomial
kills the four ordinary rows. These five linear constraints
leave an affine pencil. By themselves these equations do not exclude the eight-label case.

The third dirty label appears before the second nonzero clean clock.
Otherwise let \(x_1,x_2\) be those first two clocks and
\(H=X(X-x_1)\). Clean predecessors of the receiving row at \(x_2\)
have only clocks \(0,x_1\). For every \(q\in P_1\), an actual
correction in \(dP_1(c)=F_3\) clears the scalar \(Hq\) on the
at most two earlier dirty labels, using their uniform nonzero
amplitudes. The resulting genuine grade-three inputs are zero
before \(x_2\), so their advances are zero at \(x_1,x_2\).
The original grade-four discrepancies there would therefore
supply the values of \(J(Hq)\) from the single clean trace line
of \(F_4=U+\mathbb Rw\). But those two model reads are
independent: a kernel polynomial has degree at most four,
zeros at \(0,x_1,x_2\), and derivative zeros at \(0,x_1\).
Thus all three dirty rows occur before \(x_2\). Row 2 is
dirty, and a clean nonzero row 3 would have \((Ad)_3=0\),
forcing \(A_{32}=0\) and then \((Ac)_3=0\). Since the eight
earlier clean labels are distinct, the only possible order
through row 6 is \(0,d,d,d,\mathrm{clean},\mathrm{clean}\) or
\(0,d,d,\mathrm{clean},d,\mathrm{clean}\); rows 6–11 are clean.

The pencil is not obstructed merely by real-rootedness. With
\(a=(1-1/\sqrt5)/2\), \(\gamma=(3717+35\sqrt{795})/5054\), fixing
\([X^5]q=-7/2\) in the five residual equations gives exact
endpoint sign pairs \(+-,-+,+-,-+,+-,-+\) on the intervals with
hundredth endpoints \((8,9),(25,26),(59,60),(67,68),(88,89),(99,100)\).
They certify six distinct real roots, none at \(0,t,\gamma\).
This is only a scalar nodal hull, not a tableau.

## The shared obstruction for an invariant three-dimensional dirty space

At quartic rank four in the fixed suffix, suppose \(F_5\)
contains a clock-invariant three-dimensional space \(U\)
supported on the physical dirty rows. Then \(U\subseteq F_4\):
otherwise \(F_5=F_4+U\) would be clock invariant, contrary to
the grade-six invariant debit for a gain of two.
Thus \(F_4=U+\mathbb Rw,\ F_5=U+wP_1(c)\), as in the
three-dirty-label pencil above; that case supplies \(U=dP_2(c)\).

The resolvent and census extend to this \(U\) without a dirty
clock-count hypothesis. All dirty-only pools vanish: if
\(Bd=0\) this is immediate; otherwise \(Bd\) is a multiple of
\(\ell_2\), so every living dirty row lies at \(t\) and has the
same nonzero \(d_{18}\), and \(bd=0\) cancels their weight sum.
Each clock localization of an invariant pure \(u_0\in U\)
is itself pure, so its weighted resolvent contribution vanishes
fibre by fibre. The measured clean clock guards and the same
rational read therefore apply.

The suffix gives prefix rank ten on \(E_5\), and \(v=-p(c)\)
there makes the restriction spanned by scalar degree five,
\(w\), and \(U\). Thus \(U\) has prefix rank three and there
are at least three physical dirty rows on 1–11.
The prefix clean labels include \(0,t\) (regardless of weight).
If there were fewer than six, pad their monic nodal to degree
six with dummy linear factors: the paid moment equations still
hold since all clean physical reads vanish on the nodal.
The ordinary six-label and rational seven-label tests just
proved therefore force exactly eight distinct clean physical
rows and exactly three physical dirty rows on the prefix.
The rank-three prefix restriction of \(U\) is now onto those
three dirty coordinates, even if some share a clock. The
before-second chronology specific to three dirty labels is
not needed for the following pair proof.

The five pencil equations are the residual rational
reads of \(X(X-t)q\,P_4\). If \(\Lambda_\gamma\) is the rational
residual and \(\Lambda\) the ordinary one, then
\(\Lambda_\gamma((X-\gamma)f)=\Lambda(f)\). Dividing a monomial
test by \(X-\gamma\) therefore makes these exactly the four
ordinary rows and the single rational row proved above.
The nodal factor \(X-t\) removes the dependence on whether
the raw suffix row 18 is dirty.

### Two conditions on the same first clean pair

Let \(x,y,z\) be the first three nonzero clean clocks in the
physical prefix. They are distinct and are roots of
\(M_\tau=(X-t)q_\tau\). Set \(H=X(X-x)(X-y)\).
For the two scalar inputs \(H,XH\), genuine \(U\)-corrections
clear the dirty rows before \(z\). Their advances are zero on
the first three clean rows, so \(JH,J(XH)\) at \(x,y,z\) belong
to the clean \(F_5\) plane spanned by \(w,Xw\).
The first two primitive coordinates have determinant
\(x^3y^3(x-y)^3/120\ne0\); in particular \(w_x,w_y\ne0\).
On these clean rows \(w=-p/(X-\gamma)\).

There is also a third genuine grade-four direction. For any
\(F\in HP_2\), put \(h=-F(\gamma)/p(\gamma)\) and
\(f=(F+hp)/(X-\gamma)\), of degree at most four. The actual
\(f(c)+hw\), corrected by \(U\), vanishes before the clean read
at \(z\): there are only three physical dirty rows
to clear, and the preceding clean clocks are \(0,x,y\).
The primitive read of \(f\) thus lies in the same two-dimensional
plane. As \(p(x),p(y)\ne0\), the map \(F\mapsto f\) is injective.
A nontrivial kernel of the three primitive reads satisfies
\(Jf\propto X^2(X-x)(X-y)(X-z)\), using \(f(0)=0\).
Reading \((X-\gamma)f=hp\) at \(x,y\) gives
\[
 A_x(x-z)+A_y(y-z)=0,\quad
 A_x=x^2(x-\gamma)p(y),\quad A_y=y^2(y-\gamma)p(x).
\]

For clarity the other equation follows from the two primitive
minors. With
\(K_x=3xy-2xz-5y^2+4yz\), \(K_y=5x^2-3xy-4xz+2yz\), the
\(x,z\) and \(y,z\) minors are respectively
\(x^3z^2(x-z)^2K_x/120\) and
\(-y^3z^2(y-z)^2K_y/120\). Comparing them with the common
multiple of the \((w,Xw)\) minors and eliminating \(w_z\) gives
\[
 x A_x(z-x)K_x+y A_y(z-y)K_y=0.
\]
The preceding kernel identity and the nonzero factors
\(A_x,A_y,z-x,z-y\) reduce this to \(xK_x=yK_y\).
Consequently, writing \(n=-xy(x+y)\) and
\(d_0=x^2-4xy+y^2\), one has \(z=n/d_0\).
Indeed \(d_0=0\) would also give \(x+y=0\), impossible.
Substituting back and cancelling \(x-y\) gives a symmetric
polynomial gate
\[
 J_2(X,Y)=
 \frac{X^3(X-\gamma)(X-2Y)p(Y)+Y^3(Y-\gamma)(2X-Y)p(X)}
      {XY(X-Y)}.
\]
The divisions are polynomial: \(p(0)=0\) and the numerator
is alternating. The actual pair also passes the symmetric gate
\(J_3(X,Y)=d_0^7 M_\tau(n/d_0)\), since \(z\) is a root.

### Degree-preserved modular coprimality

In the tensor square of the monic hull algebra
\(k[\tau,X]/(M_\tau)\), each symmetric gate acts on the
alternating space, free on the 21 pairs \(X^i\wedge X^j\),
\(0\le i<j\le6\). The two determinants \(D_2,D_3\) are polynomial
in \(\tau\). For a squarefree hull each is the product of the
gate on its unordered root pairs. This identity extends to
repeated roots counted with their multiplicities by polynomial
continuity. Actual distinct \(x,y\) give a nonzero evaluation functional on the
alternating space, so a common zero of the gates forces both
determinants to vanish.

The needed characteristic-zero degree bounds are much smaller
than a coefficient-count bound. The hull is
\(M_\tau=(X-t)(A+\tau B)\) with \(A,B\) monic of degrees 6,5.
As \(|\tau|\to\infty\), five roots of \(A+\tau B\) stay bounded
(Rouché on a fixed circle enclosing the roots of \(B\)), and
the remaining root is \(O(|\tau|)\) by the monic root bound.
Together with \(t\), there are fifteen bounded pairs and six
one-large pairs. Since \(J_2\) has degree at most four in each
variable, \(\deg D_2\le24\). For \(J_3\) a bounded pair gives
\(O(|\tau|)\); on a one-large pair \(n,d_0=O(|\tau|^2)\) so
the homogeneous degree-seven expression is \(O(|\tau|^{15})\).
Thus \(\deg D_3\le15+6\cdot15=105\).

Reduce at \(499,\ a\mapsto245,\gamma\mapsto180\).
The two independent quadratic equations both admit these
specializations with unit leading coefficients. The existing
rational moment formulas have unit \(p(\gamma)\) and unit suffix
denominators there. The five-column coefficient block for
fixing \([X^5]q_\tau=\tau\) has determinant 280, so its Cramer
coefficients and both polynomial determinants are integral at
the place. The [exact probe](rank_four_pairs.py) interpolates the two
modular determinants within their proved bounds. Their degrees
are exactly 24 and 105 and their gcd is 1 modulo 499.
The degrees are therefore preserved and the genuine univariate
resultant has nonzero specialization. This excludes any common
characteristic-zero parameter, with no assumption that the real
parameter itself is integral or has a specified reduction.

Run the [small exact probe](rank_four_pairs.py) with
`python3 -B rank_four_pairs.py`. It imports the existing suffix
and moment tests, uses NumPy matrices of bounded signed 64-bit integers
for the modular arithmetic (not floating point), and builds no
tableau.

In particular, three dirty labels are excluded. With two dirty
labels, one nonuniform label would give the invariant rank-three
space \(dP_3(c)+d^{\odot2}P_1(c)\), so both labels must have
uniform dirty amplitudes. With one dirty label,
\(d\odot E_3\) is clock invariant, so it cannot have rank three.
These are remaining alternatives for the fixed real suffix
at \(f_4=4\), not claims of existence or unrestricted bounds.

## The maximal rank-two dirty core is impossible

In the fixed real suffix at \(f_4=4\), suppose the **maximal**
clock-invariant part \(U\) of \(F_5\) has rank two and is
supported on physical rows with \(d\ne0\). We exclude it
without assuming \(U=F_3\) or distinct dirty prefix clocks.

### The genuine quadratic marker and its paid square

Grade-five gain one gives \(F_5=F_4+CF_4\). The grade-six
invariant debit forces \(U\subset F_4\); otherwise \(F_4+U=F_5\)
would be invariant. In the quotient by \(U\) the grade-four
room has dimension two and its clock spread dimension three.
The clock map to the one-dimensional increment has a nonzero
kernel. A kernel vector and its first mark are independent:
an eigenline would lift to a larger invariant subspace of
\(F_5\). Taking its genuine grade-four lift \(w\) gives
\(F_4=U+wP_1(c)\), \(F_5=U+wP_2(c)\).

On clean 13–16 the genuine \(Bw,BCw,BC^2w\in W\) give three
zero-sum tests, so the four entries of \(Bw\) are a nonzero
multiple of the barycentric row. It is nonzero because
\(v=Q-p(c)\in F_5\) has nonzero reads there. Interpolation
of its multiplier of \(w\) therefore gives, up to scale,
the same measured quadratic Cauchy numerator as above.
Normalize \(w\) so that
\[
 v=u_0+\Delta(C)w,\qquad
 \Delta(X)=X^2-(531/361)X+363/722,\qquad u_0\in U.
\]
Both roots of \(\Delta\) are genuine, distinct and real with
\(p\ne0\) there, by the pinned quadratic and the previous
guard. They differ from \(1/2,1,t\) by the nonzero reads of
\(v\) at true clean 13,14,17. At any other clean row \(Q=0\),
so \(\Delta(c)=0\) would contradict \(v=-p(c)\) and the pure
relation. No living dirty row is at either root, since any
living dirty row has clock \(t\).

The square \(w^{\odot2}\) is genuine pure grade eight. For
\(j=0,\ldots,3\), pay \(bC^j(w^{\odot2})=0\).
On any dirty fibre with living rows, \(Q=0\) and
\(w=-(p(c)+u_0)/\Delta(c)\). All three terms of the weighted
square cancel there: the dirty-only pool is zero, and the
clock-local component of \(u_0\) is a genuine grade-four
pure by invariance of \(U\); its square is genuine pure grade
eight. Both have zero ordinary read. At clean rows 12 and 19
one has \(Q=p(c)\); at all other clean rows \(Q=0\).
Consequently the paid square gives
\[
 \sum_i b_i\,\frac{c_i^j p(c_i)^2}{\Delta(c_i)^2}
 =\frac{b_{12}(1/2)^j\rho^2}{\Delta(1/2)^2}
  +\frac{b_{19}\lambda^2}{\Delta(1)^2},\qquad 0\le j\le3 .
\]
Rational sums only use nonzero weights. Divide the four
numerators by \(\Delta^2\); their polynomial quotients are
paid, and their remainders span the four-dimensional residue
room because \(p^2\) is a unit modulo \(\Delta^2\).
This fixes the scalar rational reads with denominator
\(\Delta^2\) through numerator degree fifteen, by ordinary
division. No integral through a pole is used.

### The unique clean hull and a four-clock primitive determinant

The fixed-suffix prefix \(E_5\) rank is ten, and \(v=-p(c)\)
on rows 1–11, so it is spanned there by scalar degree five,
\(U\), and \(w,Cw\). Hence \(U\) has prefix rank two and at
least two physical dirty rows occur; there are at most nine
clean labels. They include \(0,t\), the latter by the
earlier physical clean raw peer even if its weight is zero.

In the rational residual after subtracting the suffix, the
prefix clean nodal has factor \(X(X-t)\). Multiplication by
that factor kills either raw suffix contribution regardless
of row 18's status; all dirty-only pools vanish. If there
were at most eight clean labels, pad to a degree-eight
monic nodal with fresh real dummy roots: all earlier weighted
clean reads still vanish. At \(29,\ a\mapsto11\), the four
square-moment equations have determinant 23 and suffix
denominators are units. The monic degree-six block after
\(X(X-t)\) has determinant 27 and its next paid residual is
11, impossible. With nine labels the monic degree-seven
block has determinant 7 and hence a unique solution over
\(\mathbb Q(a)\); its ascending coefficients reduce to
\[
                     q_7\equiv[10,5,28,18,1,27,27,1].
\]
The determinant and Cramer transfers use the same monic
localized-place argument as the earlier residual tests.
Thus the prefix has exactly nine distinct clean rows and
two physical dirty rows, and the rank-two restriction of
\(U\) clears arbitrary reads on those two coordinates.

Let \(x,y,z,q\) be the first four nonzero clean clocks in
physical order, and \(H=X(X-x)(X-y)(X-z)\). Correct \(H(c)\)
by a genuine \(U\) column to clear the two dirty prefix rows.
The genuine grade-four input is zero before the read at
\(q\); no assumption about the onset of the dirty rows is
needed. Its primitive therefore reads zero on all four
clean rows. The original grade-five discrepancy there is
in the span of \(w,Cw,C^2w\), and \(w=-p/\Delta\) there.
It follows that the determinant with rows
\[
 [\,p(r),\,r p(r),\,r^2p(r),\,
       \Delta(r)(12r^5-15s_1r^4+20s_2r^3-30s_3r^2)\,],
 \qquad r=x,y,z,q,
\]
vanishes, where \(s_1,s_2,s_3\) are the elementary symmetric
functions of \(x,y,z\). The last column uses \(60JH\).
This argument does not divide by \(p\) or require \(U=F_3\).

In the monic degree-eight hull \(M=(X-t)q_7\), take the
product over four-root subsets with fourth root designated.
It is a symmetric polynomial of its roots: a relabeling
changes each row-order sign four times for its subset.
The [small exact replay](rank_two_core.py) evaluates it
modulo 29 in the tensor quotient of the cubic and quartic
factors of \(q_7\), checking the monic splitting and all
280 determinants. The product is the constant \(7\ne0\).
Thus the original product cannot vanish in either real
orientation. This excludes the maximal dirty-supported
rank-two core of this fixed suffix.

With two uniform dirty labels \(F_3=dP_1(c)\) is already
such a dirty-supported invariant space of rank two, so a
maximal core of rank two is impossible. The same result
applies at one dirty label whenever that maximal rank-two
core is physically dirty-supported. No other core or
unrestricted stage bound is settled here.

Run the [shared exact probe](rank_two_core.py) with
`python3 -B rank_two_core.py`. It reuses the fixed suffix and
does not construct another tableau.

## The invariant core must contain the raw-fibre indicator

In the same fixed real suffix at \(f_4=4\), let \(U\) be the maximal
\(C\)-invariant part of \(F_5\). A genuine completion would have
\(\mathbf1_t=\mathbf1_{\{i:c_i=t\}}\in U\).
Here *core-clean* means every read of \(U\) is zero at that physical
row, not just \(d=0\).

### Cyclic quotient and raw evaluation algebra

The known gain-one identity is \(F_5=F_4+CF_4\). The grade-six debit
forces \(U\subset F_4\), since otherwise \(F_4+U=F_5\) is invariant.
Also \(F_4\) is noninvariant, so \(r=\dim U\le3\). In the ambient
quotient by \(U\), the room \(P=F_4/U\) has a one-dimensional clock
increment and no invariant subspace. The consecutive-stay spaces
\(P_j=\{x:C^i x\in P,\ 0\le i\le j\}\) drop by one until zero:
the first drop is one, each next is at most the preceding by
\(CP_j\subset P_{j-1}\), and a positive plateau is invariant.
A vector in the last nonzero \(P_j\) has independent marks in \(P\),
since a first dependence would span an invariant subspace. Lifting it
gives \(w\in F_4\) with
\[
 F_4=U+wP_{3-r}(c),\qquad F_5=U+wP_{4-r}(c).
\]
Here \(BU\subset K\), since \(BU\) is invariant and contained in \(W\).
Living rows 12–16 and 19 are therefore core-clean. If \(r\le1\), the
four paid \(BC^j w\in W\), \(j=0,\ldots,3\), give four zero-sum
moments on the distinct clocks at 13–16. They kill all four \(Bw\)
reads, contrary to the nonzero \(v=Q-p(c)\) reads there. Thus
\(r=2\) or \(3\). The same four measured rows give
\(v=u_0+L(C)w\), \(u_0\in U\), with the monic marker \(L=\Delta\)
at rank two or \(L=X-\gamma\) at rank three as above. Its roots have
\(p\ne0\), avoid the measured clocks and avoid \(t\), since
\(10240N(t)=(2191-14840a)/45\ne0\).
No core-clean row is a pole: a root of \(L\) outside the two
supports of \(Q\) would give \(0=v_i=-p(c_i)\), and the supports have
guarded clocks \(1/2,1\). On 1–11, \(v=-p(c)\) eliminates the highest
\(w\)-mark from \(E_5\); its rank ten forces \(U\) to have prefix rank
\(r\), since the other generators number six scalar plus \(4-r\) marks.

Let \(U_t\) be the \(t\)-localization of \(U\), and \(k=\dim U_t\).
On this whole physical fibre \(Q=G=0\) and \(w\equiv-p(t)/L(t)\)
modulo \(U_t\) as a constant read. The known six-dimensional spread
\(V=F_5+CF_5=U+wP_{5-r}(c)\) vanishes at row 12 by \(v_{12}=0\),
\(U_{12}=0\), \(L(1/2)\ne0\). The genuine
\(g=G-Jp(c)/\delta\in F_6\), with \(g_{12}=-231/256\), completes
\(V\) to \(F_6\) and is constant on the raw fibre. Thus
\[
 E_6|_t=\mathcal A_t=\operatorname{span}(\mathbf1,U_t).
\]
The annihilator here is exactly \(K\): extend a local annihilating
row by zero to get an eigenrow in \(W\), hence in \(K\); the converse
holds by its support. As \(K\) kills \(E_8\), the \(E_6,E_8\) raw
restrictions agree. Products of localized \(U\)-columns have genuine
grade at most eight, so \(\mathcal A_t\) is a unital coordinate algebra.
Its phases are the sets of equal \(U\)-reads; it contains their
indicators by products of affine rescalings of separating reads.
The separate pivots of \(K\) at 17 and 18 give a bijection of
\(\mathcal A_t=K^\perp\) onto the earlier raw coordinates: every
earlier vector has a unique pair of late coordinates solving the two
equations. Consequently each phase has exactly one earlier physical
peer, by surjectivity and injectivity. For any phase on which some
\(u\in U_t\) has common value \(h\ne0\), pair \(Bu\in W\) with an
\(E_6\) lift of its indicator; \(h\sum_{i\text{ in phase}}b_i=0\).
Thus each such phase has zero ordinary pool, while off \(t\) any
core-unclean physical row has zero individual weight by \(BU\subset K\).

### Saturated effective prefix when the raw indicator is absent

The scalar residuals above are unchanged. All living denominators are
nonzero: off \(t\) living rows are core-clean, and \(L(t)\ne0\).
At rank three, divide \(v=u_0+(C-\gamma)w\) by the marker and use
\(bw=0\) and the paid zero read of each localized \(u_0\).
At rank two expand \(bC^j w^{\odot2}=0\), \(0\le j\le3\).
At the supports of \(Q\) the \(u_0\)-read is zero. Terms linear
and quadratic in \(u_0\) cancel clock by clock because localized
\(u_0\) and its square have genuine pure grades at most four and
eight. This leaves exactly the preceding \(p^2/\Delta^2\) moments.

Assume \(\mathbf1_t\notin U\). There are \(k+1\) phases and \(k+1\)
earlier raw rows. Take the off-raw core-clean prefix clocks and add
\(t\) once, whether or not \(t\) has a core-clean phase. These effective
labels contain 0 and cover every nonzero prefix output pool.
A nodal with the factor \(X(X-t)\) gives the very same residuals:
it kills both fixed raw outputs regardless of their phases.
At rank three the six-label ordinary test (with padding if needed)
and seven-label rational test force at least eight distinct effective
labels. At rank two the degree-eight padded square-resolvent test
forces at least nine. On the other hand if \(M\) is the number of
off-raw core-unclean prefix rows, prefix injection gives \(M\ge r-k\).
There are \(11-(k+1)-M\) off-raw core-clean rows, so the effective
label count is at most \(11-k-M\le11-r\). Equality holds throughout:
the core-clean off-raw clocks are distinct, \(M=r-k\), and the off-raw
part of \(U\) clears arbitrary reads on those \(M\) coordinates.
The effective labels thus give exactly the same octic pencil or the
unique nonic nodal, respectively.

### Strict primitives at the effective raw read

Give each off-raw effective label its physical index. Place \(t\) at
the first physical raw index \(j_t\le11\) where the constant \(1\)
on the raw prefix no longer fits \(U_t\). This failure exists since
the earlier raw reads see all phases and \(\mathbf1_t\notin U\).
Put \(I=\{i<j_t:c_i=t\}\). Evaluation at \(j_t\) on \(U_t\)
factors through restriction to \(I\): otherwise a column vanishing
on \(I\) but nonzero at \(j_t\) would repair a match of the constant
on \(I\), contradicting failure. Extend the factored functional to
a row \(\eta\) on \(I\). Then \(\eta\mathbf1_I\ne1\), and the row
\[
 \ell=\frac{e_{j_t}^{\mathsf T}-\sum_{i\in I}\eta_i e_i^{\mathsf T}}
            {1-\eta\mathbf1_I}
\]
is supported on actual raw rows through \(j_t\), kills \(U\) and
reads constants as themselves. For \(I\) empty it is the coordinate
read at \(j_t\). If a core-clean raw phase exists, \(j_t\) is its
peer: the other \(k\) earlier phase coordinates are free for \(U_t\).

For an effective receiving index \(j\) take a genuine grade-four
input \(f(c)+h(C)w\), with \(f\in P_4,\ h\in P_{3-r}\). Suppose
\(Lf-ph\) vanishes at all strictly preceding effective labels.
A genuine \(U\)-correction makes the input zero at **every physical
index \(i<j\)**. At off-raw core-clean predecessors this is the marker
relation; other off-raw coordinates are clearable by saturation.
On the raw fibre the input is a \(U_t\)-read plus the constant
\(a_t=f(t)-h(t)p(t)/L(t)\). If \(j_t<j\), the preceding effective
zero at \(t\) makes \(a_t=0\); if \(j_t\ge j\), the constant fits
\(U_t\) on the strict raw prefix by minimality of \(j_t\).
The independent clock pieces of \(U\) combine these corrections.

Strict triangularity gives a zero advance **at every physical row
\(i\le j\)**: each uses only inputs at indices \(<i\). In particular
\(\ell\) reads it as zero whenever \(j_t\le j\), even if \(t\) is
the receiving index or precedes the first nonzero off-raw clean row.
The primitive defect, after subtracting \(Jf(c)\), is genuine \(F_5\).
At each selected effective clock \(s\) the detector kills \(U\),
evaluates scalar polynomials at \(s\), and reads \(w=-p(s)/L(s)\);
for \(t\) these follow from the same-clock support and normalization
of \(\ell\). Thus the actual primitive equations are the preceding
clean-trace equations. At rank three use \(H,XH\) and the third
input with \(Lf-ph\in HP_2\), at the first three nonzero effective
reads; the same pair gates yield the degree-preserved resultant
contradiction. At rank two use \(H=X(X-x)(X-y)(X-z)\) at the
first four nonzero effective reads; the same determinant and its
mod-29 product yield the contradiction. This forces \(\mathbf1_t\in U\)
without a new arithmetic test.

### Raw phase weights and surviving cases

With \(\mathbf1_t\in U\), the raw algebra equals \(U_t\).
Every phase has pool zero and its unique earlier peer has weight
minus the number of rows from \(\{17,18\}\) in that phase (both late
weights are one). This conclusion is independent of \(d\) on the phase.

Two uniform quadratic-dirty labels supply \(F_3=dP_1(c)\subset U\).
Since \(d_{17}=0\), the raw indicator is independent of \(F_3\).
Thus \(r=3\) and \(U=F_3+\mathbb R\mathbf1_t\). If \(t\) is not
dirty there is one earlier raw peer, of weight \(-2\); if \(t\)
is dirty there are two earlier raw peers, one per quadratic phase.
With one quadratic-dirty label, \(d,d^{\odot2}\) are localized pure
columns in \(U\); their span has zero row-17 read. Rank two therefore
means \(U=\langle d,\mathbf1_t\rangle\) and uniform nonzero dirty
amplitude. Rank three adds one localized direction, necessarily
supplied by \(d^{\odot2}\) if the amplitude is nonuniform. No case
containing the raw indicator is excluded by this transfer, and the
unrestricted real nineteen-stage interval is unchanged.

## The pure raw indicator excludes the remaining rank-two core

Suppose the maximal core \(U\) has rank two. By the preceding result
it contains \(\mathbf1_t\); the remaining dirty-label cases then force
one dirty label, uniform nonzero amplitudes, and
\(U=\langle d,\mathbf1_t\rangle\). The fixed order-twelve chart and
the genuine square-resolvent payment are unchanged.

Subtract only the fixed **off-raw** suffix rows from the rational read
with denominator \(\Delta^2\), calling the resulting numerator
functional \(\Lambda_{\rm off}\). The full raw output pool is zero.
Count the distinct clocks of living off-raw prefix rows, adjoining
\(0\) if necessary. Any monic nodal on this set has zero residual
reads through numerator degree fifteen. There are at most nine
counted labels: \(U\) has prefix rank two, every living off-raw prefix
row is core-clean, and physical row 1 is core-clean at zero.
If there are at most seven labels, adjoin \(t\), pad to degree eight
and apply the preceding rank-two residual with factor \(X(X-t)\).
If there are eight, adjoining \(t\) gives the preceding unique nonic
\(X(X-t)q_7\), so the original octic must be \(Xq_7\). But the
[shared check](rank_two_core.py) gives
\(\Lambda_{\rm off}(Xq_7)=23\bmod29\), impossible. The monic Cramer
solution and the residual are integral at the same place as above.
Thus there are nine distinct core-clean physical prefix rows, each
living except possibly the physical origin, and \(U\) clears the other
two coordinates.

Let \(\theta=c_2\ne0\); otherwise row 2 duplicates the core-clean
origin, violating the distinct census. Then \(d_2=-\theta^2/2\).
If row 3 were dirty, uniformity would give \(c_3=\theta\) and
\(d_3=d_2\), so its two \(U=\langle d,\mathbf1_t\rangle\) reads
would agree with row 2, contrary to surjectivity onto the two
core-unclean reads. Also \(d_3=c_3=0\) repeats the core-clean clock
zero. Thus
\(d_3=0\), \(c_3\ne0\) and \((Ad)_3=-\theta c_3^2/4\ne0\).
If \(c_3\ne t\), this row is core-clean but has \(b_3=0\) by
\(BF_3\subset K\), contradicting saturation. Hence \(c_3=t\);
rows 2 and 3 exhaust the two core-unclean prefix rows.

At row 4 all genuine cubic defects vanish, since it is living off \(t\).
Thus \(0=(Ad)_4=A_{42}d_2\), and \(A_{42}=0\). The actual primitive
reads \((Ac)_4=c_4^2/2\) and \((Ac^{\odot2})_4=c_4^3/3\) now use
only one nonzero contributing clock \(c_3=t\). Since \(c_4\ne0\),
they give \(x=c_4=3t/2\).

The nonic nodal \(X(X-x)\widetilde q_7\) is now fixed by its seven
\(\Lambda_{\rm off}\) equations. At the same mod-29 place \(x=25\),
the coefficient determinant is 13, and the unique monic solution is
\(\widetilde q_7=[3,26,8,24,15,4,0,1]\) modulo 29 (ascending).
The same genuine grade-four input and four-core-clean-read determinant
apply: \(U\) is onto the two core-unclean prefix coordinates and can
clear them before the fourth read. The nonzero hull
\((X-x)\widetilde q_7\) reduces to the four linear roots \(25,28,16,14\)
and \(X^4+13X^2-6X-4\). The [same product test](rank_two_core.py) on
all 280 designated-fourth determinants gives \(24\ne0\bmod29\).
Thus the fixed real suffix cannot have maximal invariant core of
rank two. Rank three with the actual raw indicator remains; this
does not exclude the whole fixed suffix or change the unrestricted bound.

## The remaining maximal rank-three core is impossible

The remaining maximal core has rank three and contains \(\mathbf1_t\).
Use the same single-resolvent read with marker \(X-\gamma\), but
subtract only the fixed **off-raw** suffix. All raw output pools
are zero. Count distinct living off-raw prefix labels and adjoin
the origin even if its weight is zero. There are at most eight,
by prefix rank three of \(U\). If there are at most six, adjoining
\(t\) and padding gives one of the preceding six- or seven-label
residual contradictions. If there are exactly seven, their nodal
\(Xq_6\) satisfies the six single-resolvent residual equations with
numerator multipliers \(1,X,\ldots,X^5\).

The exact residual for this last test is in \(\mathbb Q(\gamma)\):
the only \(a\)-dependent off-raw clocks have the same weight
\(5/12\) and are exchanged by conjugation, with sum \(3/2\) and
product \(11/20\). The [shared replay](quartic_rank_three.py) solves
the six-by-six system using the monic marker equation for \(\gamma\).
The coefficient determinant has nonzero norm. For the resulting
monic \(q_6\) its discriminant has negative trace and positive norm,
so it is negative at both real embeddings. This contradicts the
six distinct real nonzero roots of \(q_6\). Thus all eight actual
core-clean prefix rows are distinct and living except possibly
the physical origin; \(U\) is onto the other three physical reads.

### The one missing cubic read and its timing

In this saturated prefix \(F_3\subset U\). Its reads vanish on
all core-clean prefix rows by \(BF_3\subset K\) (or by the origin
at row 1). Match its other three reads by \(U\); the difference
is genuine pure and in the prefix kernel \(\mathbb RQ\), hence zero.
Let \(I\) be the three core-unclean physical indices and \(\ell\) any
nonzero row on \(I\) killing \(F_3|_I\); its kernel is exactly \(F_3|_I\).

Physical rows 2 and 3 are core-unclean. If \(c_2=0\), row 2
duplicates the core-clean origin. Thus \(d_2=-c_2^2/2\ne0\).
A core-clean row 3 would be living off \(t\), with \(c_3\ne0\) and
\(d_3=0\), but then \((Ad)_3=-c_2c_3^2/4\ne0\).
Moreover \(F_3\) has rank two on rows 2 and 3: if \(A_{32}\ne0\),
use \(d,Ad\). If \(A_{32}=0\), the two clocks must be nonzero
and distinct, since otherwise row 3 duplicates the origin or
row 2, contrary to its core-unclean status or the independent
\(U\)-reads. Then \(d,Cd\) separate these rows.

Let \(x,y,z\) be the first three nonzero core-clean clocks in physical
order. If the third core-unclean row were after \(y\), both genuine
grade-three inputs \(H,XH\), \(H=X(X-x)\), could be corrected by
\(F_3\) on rows 2 and 3 and would vanish at every strict predecessor
of \(y\). Their primitive reads at \(x,y\) would lie in the single
\(F_4\) clean trace line, but their determinant is
\(-x^3 y^2(x-y)^2/24\ne0\). Thus \(I\) consists of rows 2, 3 and
one of 4 or 5, and \(y,z\) occur at 6, 7.

### A cubic kernel that cannot live only at the raw clock

The grade-four inputs in the preceding rank-three pair proof are
valid on these same \(x,y,z\), because \(U\) clears all three
core-unclean reads. In particular, with \(w_s=-p(s)/(s-\gamma)\)
on these clocks, that proof gives \(w_x,w_y\ne0\) and
\[
 x^2w_y(x-z)+y^2w_x(y-z)=0,\qquad
 z=\frac{-xy(x+y)}{D},\qquad D=x^2-4xy+y^2\ne0 .
\]

For \(f\in HP_1\) with \(\ell f(c)=0\), a genuine \(F_3\) correction
clears all of \(I\). The advance vanishes on \(x,y\), so \(Jf\) on
these clocks is in the \(F_4\) clean trace line \((w_x,w_y)\).
For \(f=H(X-s)\), the line test, after eliminating \(w_y/w_x\)
with the preceding relation, is
\[
 (x-z)\bigl(3y^2-4xy+s(6x-4y)\bigr)+x(y-z)(2s-x)=0.
\]
Substituting \(z=-xy(x+y)/D\), its left hand side is
\(6x(x-y)^3(s-y)/D\). Thus the line test is nonzero on
\(HP_1\) and its kernel is \(\mathbb R\,H(X-y)\). The kernel of
\(f\mapsto\ell f(c)\) on that two-dimensional room is contained
in this line, so it equals it. In particular
\[
 \ell\,H(c)\ne0,\qquad \ell\bigl(X(X-x)(X-y)\bigr)(c)=0 .
\]
If all nonzero clock pools of \(\ell\) lie at \(t\), this is impossible:
then either \(\ell\) vanishes on all scalars, or the second read is
a nonzero multiple of \(t(t-x)(t-y)\).

### The fourth clean read closes the core

Keep the saturated rank-three notation. The clean \(F_5\) trace is
\(wP_1(c)\), not the quadratic trace of rank two, because
\(F_5=U+wP_1(c)\) and \(U\) vanishes at the selected reads. Write
\(q=c_8\) for the fourth nonzero core-clean clock, immediately
after \(z=c_7\), and set \(H_3=X(X-x)(X-y)\).
The cubic kernel supplies an actual grade-three input \(Z_3\),
of model \(H_3\), by correcting \(H_3(c)\) using \(F_3\) on \(I\).
It is zero at every physical index before \(z\), and
\((Z_3)_z=H_3(z)\ne0\). Thus \(AZ_3\) is zero through \(z\),
and \(A^2 Z_3\) is zero through \(q\). The resulting double
primitive \(J^2 H_3\) belongs to the clean \(F_5\) trace on
\(x,y,z,q\). Also \(H_3(X-z)\) is a genuine degree-four scalar
input whose \(U\)-correction is zero before \(q\), so its primitive
belongs to that trace. Adding the two and integrating by parts
puts \((X-z)JH_3\) in \(wP_1\) on these four reads.

Let \(\kappa=JH_3(x)/w_x\). The grade-four actual defect
\(AZ_3-JH_3(c)\) has clean trace \(-\kappa w\), by its zero
advance at \(x\). If \(w_z\ne0\), the affine multiplier of
\((X-z)JH_3\) vanishes at \(z\) and evaluates to
\((x-z)\kappa\) at \(x\), so it equals \((X-z)\kappa\). At
\(q\) this gives \(JH_3(q)=\kappa w_q\), hence \((AZ_3)_q=0\).
Strictness and the consecutiveness of \(z,q\) leave only the
source at \(z\), so \(A_{q,z}=0\) since \(H_3(z)\ne0\).

This conflicts with the same genuine grade-four three-read kernel
used in the pair proof. Its nonzero model \(f\) comes from
\(F\in H_3P_2\) via \(h=-F(\gamma)/p(\gamma)\),
\(f=(F+hp)/(X-\gamma)\). Choose \(u_4\in U\) so that \(Z_4=f(c)+hw+u_4\)
vanishes at all physical indices before \(z\), and taking a
nontrivial kernel of the three primitive reads gives
\(Jf=\sigma X^2(X-x)(X-y)(X-z)\), \(\sigma\ne0\).
Its \(F_5\) defect \(AZ_4-Jf(c)\) vanishes at \(x,y\), so its
affine clean multiplier is zero since \(w_x,w_y\ne0\) and \(x\ne y\).
It follows that
\((AZ_4)_q=Jf(q)=\sigma q^2(q-x)(q-y)(q-z)\ne0\),
as all four clocks are distinct and nonzero. Again the only possible
source is at \(z\), contradicting \(A_{q,z}=0\).
Thus \(w_z=0\).

The same true grade-four inputs \(H_3,XH_3\), corrected before
\(z\), then have \(JH_3(z)=J(XH_3)(z)=0\) because the clean
trace vanishes at \(z\). Divide these two scalar equalities by
\(z^2/12\) and \(z^3/60\), respectively:
\[
 3z^2-4(x+y)z+6xy=0,\qquad
 12z^2-15(x+y)z+20xy=0.
\]
Hence \(xy=3z^2/10,\ x+y=6z/5\). Also \(p(z)=0\), by the
marker relation at the genuine core-clean row \(z\). Put
\(\xi=x/z,\ \eta=y/z\) and
\[
 P(Z)=132Z^4-264Z^3+168Z^2-36Z+2,\qquad p(X)=(\lambda/2)XP(X).
\]
Thus \(P(z)=0\), \(\xi+\eta=6/5\), \(\xi\eta=3/10\).
The earlier equation \(x^2w_y(x-z)+y^2w_x(y-z)=0\), with the
genuine marker reads substituted and the nonzero factors cancelled,
now requires
\[
 G=\xi(\xi z-\gamma)(\xi-1)P(\eta z)
   +\eta(\eta z-\gamma)(\eta-1)P(\xi z)=0 .
\]
Reduce \(\xi\) by \(X^2-(6/5)X+3/10\); \(G\) is symmetric in
\(\xi,\eta\) and the remainder is \(A(z)+B(z)\gamma\).
Take its norm against the other root of \(\Delta\), and reduce
modulo the monic \(P/132\). The [same small replay](quartic_rank_three.py)
finds norm coefficients \([1,8,14,6]\) and its multiplication
determinant \(26\ne0\) modulo 29. All monic-basis coefficients
are integral at this place, so the rational norm is a unit in
\(\mathbb Q[Z]/(P/132)\). Its evaluation cannot vanish at \(z\),
contradicting \(G=0\). This transfer uses no reduction of the
unknown real clocks themselves.

This excludes the remaining maximal rank-three core and hence the
exact fixed real width-nineteen suffix under the stated chart
hypotheses. It does not exclude the general \((5,7)\) chart,
the general zero-clock alignment, or unrestricted width nineteen.
