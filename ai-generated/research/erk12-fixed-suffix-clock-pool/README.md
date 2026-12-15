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

Run the fixture and the numerical premises with `python3 -B replay.py`
from this directory. The written argument is not a Lean certificate.
