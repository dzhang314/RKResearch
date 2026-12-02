# The protected real width-nineteen full-spread two/three chart is impossible

**Result.** There is no real strict nineteen-stage ordinary
rooted order-twelve ERK tableau with the original flags
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad (f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5;r,q)=(4,5;2,3).
\]
Here \(C=\operatorname{diag}(A\mathbf1)\), \(Y=I-C\),
\(F_g\) denotes the actual grade-\(g\) zero-model space (grade
is rooted size minus one), \(f_g=\dim F_g\), \(L_g\) is the
original adjoint room, \(U,K\) are the maximal clock-invariant
parts of \(F_6,L_5\), and \(r=\dim(F_6/U),q=\dim(L_5/K)\).
No assertion about unprotected tableaux, other rank flags,
or a change to the unrestricted real interval **19–20** is made.

## Ordinary weights, pure pooling and the marker

Write \(B=\operatorname{diag}(b)\). When \(BF_6\subset K\)
the [neutral three-adjoint theorem](../erk12-nineteen-neutral-three-adjoint-comparison-complete/README.md)
applies. Otherwise the original terminal feature gives
\[
                 F(c)=e_{19}+U_0+wQ(c),\qquad U_0\in U,
                 \qquad F(X)=XD_5(X),\qquad \deg Q\le1 .
\]
Use the
[Cauchy classification](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md).
Its zero-marker case yields fixed ordinary Lobatto pools and
zero ordinary read on every localized pure feature; the
[pooled-neutral comparison](../erk12-nineteen-three-adjoint-pooled-neutral-transfer/README.md)
therefore rules out \(Q=0\). This argument does not promote
pooled neutrality to \(BF_6\subset K\).

**Origin scope clarification.** The Cauchy classification
forces the common-root product of \(F,TQ\) to vanish at zero,
not \(Q(0)=0\). The origin-marker proofs in the next paragraph
are used only in the actual case \(Q(0)=0\) with \(Q\ne0\),
so \(Q(X)=\lambda X\), \(\lambda\ne0\). In particular this is
a premise of the older ninth-rank, invariant-eighth and
noninvariant-eighth results. A nonzero constant marker
or a nonzero-origin affine marker does not satisfy it.

## Actual origin marker: three numerical eighth rooms

If \(Q(X)=\lambda X\), \(\lambda\ne0\), the
[ninth-rank result](../erk12-nineteen-two-head-linear-ninth-rank-exit/README.md)
gives \(E_9=\ker h\) with \(h=2bYA-bY^2\), \(h_{18}\ne0\).
There are ten genuine distinct detector labels by the
[invariant-tail detector construction](../erk12-nineteen-two-head-linear-invariant-eighth-tail/README.md#1-ten-original-detector-reads-and-the-earlier-redundancy);
its clock and fibre argument is independent of eighth rank,
as noted in the
[noninvariant inlet](../erk12-nineteen-two-head-linear-noninvariant-eighth-tail/README.md).
The exact \(L_5=K+sP_2(Y)=\operatorname{Ann}(E_6)\) gives
\[
 \operatorname{Ann}(E_6+CE_6+C^2E_6)=K+\mathbb R s.
\]
Indeed a candidate degree-at-most-two head multiplier
must have its first two marks in the same room; the
distinct active detector reads and the invariant \(K\)
force a constant multiplier. Hence \(\dim E_8\ge16\).
Also \(L_2=\mathbb R h\) by alignment. If \(L_3=L_2\),
then its \(A,Y\) marks stay there, so the next adjoint seed
would give \(\dim L_4\le2\), impossible. Thus \(\dim E_8\le17\)
since \(L_3\subseteq\operatorname{Ann}(E_8)\).
The three exact alternatives are closed by the
[rank-sixteen exit](../erk12-nineteen-two-head-linear-scored-rank-sixteen-exit/README.md),
the [invariant rank-seventeen exit](../erk12-nineteen-two-head-linear-invariant-eighth-exit/README.md)
when \(E_8=K^\perp\), and the
[noninvariant rank-seventeen exit](../erk12-nineteen-two-head-linear-noninvariant-eighth-complete/README.md)
otherwise. Each is applied with the explicit origin
marker \(Q(X)=\lambda X\), \(\lambda\ne0\).

## Nonzero-origin marker: all occupied-root alternatives

The [pole-free theorem](../erk12-nineteen-protected-two-three-pole-free/README.md)
requires a root \(\xi\) of \(Q\) at an occupied clock. This
already rules out nonzero constant \(Q\) and an affine
marker with no occupied root. Since \(Q(0)\ne0\), this
\(\xi\) is nonzero. The
[inactive-root theorem](../erk12-nineteen-protected-two-three-inactive-marker-root-complete/README.md)
requires \(w^\xi\notin U^\xi\).
The [nonfixed active-pole theorem](../erk12-nineteen-protected-two-three-nonfixed-pole-complete/README.md)
rules out \(F(\xi)\ne0\), including \(\xi=1\).
Thus \(\xi\) is a genuine shared fixed active interior root.

The [fixed active pole reduction](../erk12-nineteen-protected-two-three-fixed-active-pole-reduction/README.md)
and [Jacobi fifth cut](../erk12-nineteen-protected-two-three-fixed-active-jacobi-fifth-cut/README.md)
force the literal 12/13 arrangement, the genuine density and
the deficient first-eleven cut. The
[signed Radau proof](../erk12-nineteen-protected-two-three-fixed-active-signed-radau/README.md)
then fixes the first three nonzero clean abscissae without
moving or merging any early physical row.
The two physical core shapes are exhaustive by the
[two-head lower-core theorem](../erk12-nineteen-full-spread-r2-lower-core/README.md):
the [three-layer proof](../erk12-nineteen-protected-two-three-fixed-active-three-layer-exit/README.md)
excludes \(U=dP_4(C)\), and the
[two-layer proof](../erk12-nineteen-protected-two-three-fixed-active-two-layer-exit/README.md)
excludes \(U=\mathbb Rd+vP_3(C)\), \(v=Ad\).
This finishes exactly the protected two/three chart.

The final arithmetic replays, in dependency order, are
`replay.py` in the signed Radau, three-layer and two-layer
directories above; each independently checks all five places
at each of 479 and 1373. The tableau proof is written, not
an end-to-end native Lean theorem.
