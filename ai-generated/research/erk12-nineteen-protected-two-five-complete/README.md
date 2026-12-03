# The complete protected real width-nineteen two/five full-spread exclusion

**Theorem (written, with exact arithmetic).** There is no real strict
nineteen-stage ordinary rooted order-twelve ERK tableau with the
original flags
\[
 \begin{gathered}
 c=A\mathbf1,\ C=\operatorname{diag}(c),\ Y=I-C,\qquad
 bA=bY,\quad(bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\\
 F_6=F_5+CF_5,\qquad
                  (\dim L_4,\dim L_5;r,q)=(4,5;2,5).
 \end{gathered}
\]
Here the true grade is rooted size minus one; \(F_g\) is its
zero-model space, \(f_g=\dim F_g\), and \(L_g\) is the
original adjoint room. For the maximal clock-invariant subspaces
\(U\subset F_6\) and \(K\subset L_5\), the quotient lengths are
\(r=\dim(F_6/U)\) and \(q=\dim(L_5/K)\).
No restriction on individual weight signs or repeated clocks is
additional to these hypotheses. This is an exclusion of these
specific original ranks and alignment, not an unrestricted
width-nineteen or end-to-end Lean result.

## The original affine marker is always available

The [terminal and forward ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four)
and [actual head ledger](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md#1-original-head-ranks-and-two-exact-rational-rows)
give \(K=0\), \(F_6=U+wP_1(C)\), and
\[
        F(c)=e_{19}+u_0+wQ(c),\qquad u_0\in U,\qquad \deg Q\le1 ,
\]
with \(F(X)=XD_5(X)\) and
\(D_5=132X^5-330X^4+300X^3-120X^2+20X-1\).
This is the genuine original marker, not a scalar ansatz for
a shorter tableau. The literal terminal has clock 1 and
\(F(1)=1\), so any common root has numerical value 0 or is one
of the five interior roots of \(D_5\).

The [lower-core proof](../erk12-nineteen-full-spread-r2-lower-core/README.md)
leaves exactly the two-layer \(d,Ad\) core and three-layer
\(d\) core. Its genuine effective-head input, when needed,
is seven in the [neutral census](../erk12-nineteen-full-spread-neutral-head-census/README.md)
and at least eight in the
[nonneutral census](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md)
for nonzero \(Q\), since \(\deg(TQ)\le5\).
The zero marker case has its own original normalization and
lower-core ingress.

## Exhaustive marker dispatch, on the original physical fibres

| Actual marker on the original tableau | Exact exclusion |
| --- | --- |
| \(Q=0\) | [Complete zero-marker dispatch](../erk12-nineteen-protected-two-five-zero-marker-complete/README.md), including the original nonneutral case. |
| \(Q\ne0\) constant | [Complete constant-marker dispatch](../erk12-nineteen-protected-two-five-constant-marker-complete/README.md). |
| Nonconstant affine \(Q\) whose root is not a root of \(F\) | [Complete affine no-shared dispatch](../erk12-nineteen-protected-two-five-affine-no-shared-complete/README.md). It includes the separate active nonfixed-pole result, inactive occupied roots, and unoccupied roots. |
| Shared fixed \(\kappa\), \(w^\kappa\in U^\kappa\), two-layer core, \(\kappa=0\) | [Inactive shared origin](../erk12-nineteen-protected-two-five-shared-inactive-origin-two-layer/README.md). |
| Shared fixed \(\kappa\), \(w^\kappa\in U^\kappa\), two-layer core, \(\kappa\ne0\) | [Inactive shared interior root](../erk12-nineteen-protected-two-five-shared-inactive-interior-two-layer/README.md). |
| Shared fixed \(\kappa\), \(w^\kappa\in U^\kappa\), three-layer core | [Inactive three-layer fixed root](../erk12-nineteen-protected-two-five-shared-inactive-fixed-three-layer/README.md), including the origin. |
| Shared fixed \(\kappa\), \(w^\kappa\notin U^\kappa\), two-layer core | [Complete active two-layer shared dispatch](../erk12-nineteen-protected-two-five-active-shared-two-layer-complete/README.md), including both true clean and dirty pair topologies and either first order. |
| Shared fixed \(\kappa\), \(w^\kappa\notin U^\kappa\), three-layer core | [Corrected-silent proof](../erk12-nineteen-protected-two-five-three-layer-active-shared-silent-complete/README.md) if \(Z_p=0\), otherwise the [nonsilent early chronology](../erk12-nineteen-protected-two-five-three-layer-active-shared-nonsilent-early/README.md) and [nonsilent late proof](../erk12-nineteen-protected-two-five-three-layer-active-shared-nonsilent-late/README.md). |

Here \(w^\kappa,U^\kappa\) are genuine local projections to
the entire numerical fibre. For an empty fibre both are zero,
so its status is inactive; the fixed occupancy proofs, rather
than this table, establish whether it can be empty. In the last
line \(Z_p\) is the read of
\(A(C^2d)-[X^2]D\,(Ac^4-c^5/5)\) at the first nonzero
clean, for \(D\) the actual quadratic fit of the genuine
dirty discrepancy \(d=Ac-c^2/2\). The dichotomy is not a
claim about the separate fifth-scalar primitive at \(p\).
The active shared proofs retain the old origin and all
physically distinct same-clock predecessors.

This joins the published exact arithmetic and the new
original early/late three-layer proofs; it adds no arithmetic
or Lean claim. The unrestricted real ERK12 interval remains
**19–20**. In particular the other head lengths, lower
adjoint ranks, loss of protection/alignment, and non-full
grade-six spreads are not established by this join.
