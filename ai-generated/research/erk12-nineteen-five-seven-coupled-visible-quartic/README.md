# A four-visible ERK12 phase graph forces the old raw line into true grade four

**Result.** In the strict real width-nineteen ordinary order-twelve
\((f_5,f_6)=(5,7)\) full-spread chart, take clock-invariant actual
\(K=L_2\), a nonzero two-label first residual, and the nonzero
coupled local grade-five phase. If \(\dim(BF_5)=4\) for
\(B=\operatorname{diag}b\), then necessarily
\[
  f_4=3,\qquad \dim(BF_4)=2,\qquad H_5=F_5\cap\ker B\subset F_4,
                         \qquad C H_5\subset H_5 .
\]
Thus its single pure raw line is genuinely grade four and is
supported at one actual clock. Together with the two-phase
exclusion at this living rank, this leaves only a rank-three
quartic, two true triples, and a single coupled quintic phase.
The one-phase chart is not eliminated. Real **19–21** is unchanged.

Use grade rooted size minus one, actual \(W=\operatorname{Ann}(E_6)
=L_5=K+\rho P_2(C)\), and \(L_4=K+\rho P_1(C)\), as in the
[invariant-second ingress](../erk12-nineteen-five-seven-dense-unit-prefix/README.md).
The true \(E_7=E_6+CE_6\) has rank fifteen and annihilator \(L_4\).
Let the two distinct numerical clocks be \(a,a'\), with actual
\(K\)-parts \(k_a,k_{a'}\) and supports \(D_a,D_{a'}\).
By the [exact coupled local phase graph](../erk12-nineteen-five-seven-unit-free-local-products/README.md#3-the-exact-two-clock-phase-graph-in-full-spread),
the phase of a true \(E_5\) vector means its read in
\(\mathbb R^{D_x}/\mathbb R\mathbf1\) at clock \(x\).
The joint true \(E_5\) phase is a graph with equal positive ranks
at \(a,a'\). The same is true of pure \(F_5\) since scalar
polynomials have no local phase. Every actual \(E_4\) vector
has **zero phase at both supports**, by the distinct-clock
\(C\)-mark condition of that theorem.

Put \(M=BF_5\), a rank-four subspace of the rank-five \(W\)
by the true \(5+6=11\) pairings.
The actual \(\dim H_5=1\) and \(BF_4\subset L_4\cap M\);
the latter inclusion is paid by \(4+7=11\).
We show \(\dim BF_4\le2\) in all support cases, with
no formula at raw coordinates.

## 1. Living supports

Suppose both \(D_a,D_{a'}\) have no raw physical site.
For a row \(R=\lambda_a k_a+\lambda_{a'}k_{a'}+\rho P(C)\)
in \(W\), denote by \(\kappa_x,\omega_x\) the respective
classes modulo constants of \((k_x)_i/b_i,\rho_i/b_i\) on
\(D_x\). The supported phase map of \(R/b\) on each fibre
is \(\lambda_x\kappa_x+P(x)\omega_x\).
We work in the entire quotient by constants, so individual
\(\kappa_x,\omega_x\) need not independently be true phases.
At each clock at least one of them is nonzero, because some
actual \(F_5\) lift in \(M\) has nonzero local phase there.

On \(L_4\) the four parameters
\(\lambda_a,\lambda_{a'},P(a),P(a')\), with \(P\in P_1\),
are independent by affine interpolation at the two clocks.
Thus the joint map above has rank at least two on \(L_4\),
one nonzero independent contribution at each support.
Every \(BF_4\) row lies in its kernel by actual grade-four
phase constancy. Hence \(\dim BF_4\le4-2=2\).

## 2. One residual support meets a raw coordinate

Suppose \(p\in D_a\) is raw. Its evaluation on \(W\) is
nonzero (on \(k_a\)), and kills \(M\), so \(M\) is the
kernel in \(W\) of this single genuine coordinate evaluation.
No \(D_{a'}\) coordinate can be raw: evaluation at one
of those points is independent of the first because it
is nonzero on \(k_{a'}\), which the first kills.
Thus all actual \(D_{a'}\) reads are individually living.

The single condition on \(M\) is
\(\lambda_a=-qP(a)\) with \(q=\rho_p/(k_a)_p\).
On \(L_4\cap M\) this leaves rank three, with \(\lambda_{a'}\)
and \(P(a')\) still independently available.
The supported \(a'\)-phase map on this rank-three space
is nonzero: by the nonzero actual \(F_5\) phase at \(a'\),
at least one of \(\kappa_{a'},\omega_{a'}\) is nonzero,
and the same two parameters remain free in \(P_1\).
Thus its zero-phase kernel has rank at most two.
This contains \(BF_4\) by the same actual phase constancy.
The argument makes no division on \(D_a\) and covers
the original physical origin if it is raw.

Finally
\[
          f_4-1\le \dim BF_4\le 2 .
\]
The true pure floor gives \(f_4\ge3\), so equality forces
\(f_4=3\), \(\dim BF_4=2\), and the one-dimensional raw
kernel already belongs to true \(F_4\).
Its actual mark \(C H_5\) belongs to \(F_5\) and is still raw
because \(B,C\) commute, hence is in \(H_5\). A real
one-dimensional invariant subspace of the diagonal clock
is supported on a single numerical label.
Combining with the
[living-rank-four phase bound](../erk12-nineteen-five-seven-coupled-living-four/README.md)
gives the claimed remaining chart. This is an actual
quartic rank drop, not a statement that the final
quintic phase has zero elementary contribution.

[VisibleQuarticCosts.lean](VisibleQuarticCosts.lean) checks
the genuine grade and rank dimensions on four stock releases.
The local row and invariant-raw-line argument is written.
