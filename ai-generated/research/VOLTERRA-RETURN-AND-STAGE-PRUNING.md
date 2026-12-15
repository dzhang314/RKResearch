# New Volterra returns and what pruning removes

Rooted order alone cannot bound the rank lost when new commutator
images return to an earlier defect space. The example below has
\(O(p^{3/2})\) stages and that much cumulative loss, even after the
old commutator image is removed. The added stages are removable, so
the example does not rule out a bound for stage-minimal tableaux.

Write \(E_h\) for the forward word space, \(F_h\) for its vectors
with zero scalar model, \(f_h=\dim F_h\), and \(N_h=E_h\cap\ker K\), where
\(K=CA-AC-A^2\). Rooted grade is tree order minus one. For
\(h\ge2\) with \(2h+1\le p\), paid moment separation gives
\(\dim E_h=f_h+h+1\). The commutator costs two grades, so its
new image already landing in old defects is
\[
 J_h=(K E_h\cap F_h)/K E_{h-2}.
\]
Rank-nullity modulo the older image gives
\[
 f_{h+2}-f_h\ge (f_h-f_{h-2})+2
       -(\dim N_h-\dim N_{h-2})-\dim J_h.
\]
If one discounts \(K F_h\) as well as \(K E_{h-2}\), the remaining
image is a quotient of \(E_h/(F_h+E_{h-2})\cong\mathcal P_h/\mathcal
P_{h-2}\). Thus the new scalar contribution alone is at most two
per two-grade step, or \(O(p)\) over disjoint steps.

## A removable block with genuinely new returns

Start with a rational ERK tableau of order at least \(p\) and size
\(s_0\). Append an independent explicit block: a zero-row anchor,
\(m\ge3\) donors \(D_j\) using only that anchor with distinct nonzero
coefficients \(d_j\), and two layers indexed by \(j\) and
\(r=1,\ldots,p+1\). Row \(T_{j,r}\) takes coefficient \(r\) on
\(D_j\); row \(V_{j,r}\) takes coefficient one on \(T_{j,r}\) and
\(r\) on the anchor. Their clocks are \(r,r+1\). Give both layers
weight \((-1)^{r-1}\binom{p}{r-1}\) at \((j,r)\); give the anchor
and donors zero weight.

For every rooted tree of order \(n\), its profile on either layer
is polynomial in \(r\) of degree at most \(n-1\): each branch
factor is \(r\) times a donor value at T, or a T value plus \(r\)
times an anchor value at V. The finite difference therefore
annihilates every output from the added block through order \(p\). The
order-\((p+1)\), grade-\(p\) bush does change: both \(r^p\) and
\((r+1)^p\) give the same nonzero \(p\)th difference.

For \(a\ge0,\ 1\le b\le m-2\) use the word combination
\[
 u_{ab}=(C^{a+1}AC^b-C^aAC^{b+1}-C^aAC^b)\mathbf1,
 \qquad \text{grade}\le a+b+2 .
\]
It vanishes on the anchor, donors and V, and reads
\(r^{a+1}d^b(r-d-1)\) on T. Let \(U_g\) be the span through
grade \(g\le\lfloor(p-3)/2\rfloor\), and \(L_g\) the kernel of its
restriction to the base stages. T evaluation is injective on
these polynomials (\(r\)-degree below \(p+1\), \(d\)-degree below
\(m\)); their grade-\(g\) leading terms are independent by removing
the common factor \(r-d\). Thus \(\dim(U_g/U_{g-1})=m-2\) for
\(g\ge m+1\). The base restriction of \(u\in L_g\) is zero, so
paid Hilbert separation on the base (\(2g+1\le p\)) forces its
model to be zero: \(L_g\subset F_g\). For these T-supported
vectors, \(K u=A u\) is supported on V and reads exactly \(u_T\).
Hence \(K L_g\subset K E_{g+1}\cap F_{g+1}\), using the one-grade
primitive advance of pure defects.

For \(x\in E_{g-1}\) the evaluation on the second layer of \(K x\) is
\[
 (Kx)_V=x_T-rx_D+r(r+1)x_{\rm anchor}.
\]
The first-layer evaluation has total degree at most \(g-1\) in \((r,d)\); reduce
its \(d\)-degree by the monic donor hull without increasing total
degree. Reduce \(x_D\) by the same hull **before** multiplying by
\(r\), giving total degree at most \(m\le g-1\). The anchor term
has degree at most two. All resulting \(r\)-degrees are below
\(p+1\), so the finite grid determines these representatives.
No degree-\(g\) first-layer evaluation of \(L_g\) can therefore lie in the older
V image, and \(K L_g\cap K E_{g-1}=K L_{g-1}\). Consequently
\[
 \dim J_{g+1}\ge m-2-
   \bigl(\operatorname{rank}(U_g|_{\rm base})-
         \operatorname{rank}(U_{g-1}|_{\rm base})\bigr).
\]
Summing over \(m+1\le g\le H\), \(2H+3\le p\), gives at least
\((m-2)(H-m)-s_0\). With \(H\sim p/3\), \(s_0=O(p^{3/2})\) and a
sufficiently large constant in \(m\asymp\sqrt p\), the new
returns sum to \(\Omega(p^{3/2})\) at the same stage complexity.
One parity of \(g+1\) already has half the sum, using disjoint
two-grade intervals.

## First-hit pruning

For a deleted stage set S, order each tree's vertices parent
before child. In a weighted stage assignment, specify the first
vertex in S: force that vertex into S and all earlier vertices
into the retained set R. These are rooted output observations,
with the mask at that vertex read linearly after contracting
the other factors. If every such first-hit observation vanishes
through order \(p\), deletion preserves those conditions:
the first-hit sums partition exactly the assignments omitted
by restriction to R. The retained principal submatrix remains
strictly lower triangular.

When \(A_{R,S}=0\) (in particular for a deleted suffix), every
nonroot first hit is automatically zero: its parent is retained.
Thus the exact criterion is just
\(\langle b,\mathbf1_S\odot\Phi_\tau\rangle=0\) for all
\(|\tau|\le p\). The cloud satisfies it by finite differences,
despite its nonzero terminal weights.

This obstructs a uniform small return bound based only on rooted
order and \(O(p^{3/2})\) width, not a bound for a stage-minimal
order-at-least-\(p\) tableau: that tableau cannot contain the
removable block. The example also leaves open an accounting that
refunds the earlier primitive images \(A F_g\) instead of counting
them as loss. The absence of such a prunable set does not establish
stage minimality.
