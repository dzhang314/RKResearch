# A cubic-rank obstruction for one fixed real ERK12 suffix

**Result.** The fixed physical suffix described below cannot extend
to a real order-twelve, width-nineteen tableau with \(f_3=3\).
Every genuine completion in the indicated chart makes all living
rows off the repeated omitted clock exact through grade three.
Neither the seven-row word class nor the unrestricted nineteen-stage
case is excluded.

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
