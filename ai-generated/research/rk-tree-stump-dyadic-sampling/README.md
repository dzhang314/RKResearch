# Subquadratic explicit realization of finite-algebra tree prefixes

The previous [finite-algebra sampling construction](../rk-tree-stump-finite-algebra-lift/README.md)
used a new degree-\(q\) sampling group at every order \(q+1\).
Its triangular upper bound for a fixed algebra over an infinite
perfect field was \(O_B(p^2)\). The following construction
reduces that bound to \(O_B(p\log p)\) by reusing groups over ranges
of orders. The same tableau realizes all shorter prefixes, with
different linear output maps.

**Theorem.** Let \(B\) be a fixed finite-dimensional commutative
unital algebra over an infinite perfect field \(K\), and
\(D:B\to B\) a linear map. For every \(p\ge1\) there is an explicit
RK stage matrix of width \(O_B(p\log(p+1))\), and a linear map
from its weight vectors to \(B\), returning the algebraic evaluation
of every tree of order at most \(p\). In particular, every linear output
functional on \(B\) is realizable using this same stage matrix.
The claim holds also for DIRK and prescribed-diagonal SDIRK.

More precisely, suppose the affine-coordinate polynomial evaluation
of the algebra admits degree-\(m\) samplers of size \(N_m\).
An explicit realization for prefix order \(P\ge2\) has width at most
\[
PN_1+
\sum_{\substack{L=1,3,7,\ldots\\ L<P-1}}
 \left\lfloor\frac{P-1}{L+1}\right\rfloor
 \bigl(N_L+N_{\min(2L+1,P-1)}\bigr).
\tag{1}
\]
Thus \(N_m\le C(m+1)\) gives width at most
\(CP(2+3\lceil\log_2 P\rceil)\). If the sampling point sets are
nested, as in the directional-jet construction, the stronger bound is
\[
\boxed{s\le CP(\lceil\log_2 P\rceil+1)+2C.}
\]
For powers of two \(P\) this improves to \(CP\log_2 P+2C\).
A single stage suffices for \(P=1\).
The lower bound for nonsplit reachable observable algebras remains
linear; this theorem does not resolve that remaining logarithmic gap.

## Proof

Use the notation of the earlier sampling construction. Let \(e\)
denote evaluation of a polynomial at the chosen generators of \(B\),
and let \(d_v(X)\) be an affine polynomial, linear in the argument
\(v\in B\), satisfying \(e(d_v)=Dv\).
Write \(w_t\in B\) for the algebraic weight of a rooted tree \(t\).
Its associated polynomial is
\[
P_\bullet=1,\qquad
P_{[t_1,\ldots,t_r]}=\prod_{i=1}^r d_{w_{t_i}}.
\tag{2}
\]
This polynomial has degree at most \(r\), **not merely**
at most \(|t|-1\). In particular,
\(e(P_t)=w_t\).

For each \(m\ge1\), take a sampling map \(S_m\) and
linear reconstruction \(E_m\), and regard
\[
T_m\coloneqq E_m S_m
\tag{3}
\]
as a linear map on the entire polynomial algebra. It agrees with \(e\)
on degree at most \(m\). (The map is defined on higher degrees,
although it need not agree with \(e\) there.)

Let \(P\) be the required maximum order. Decompose \(T_{P-1}\)
by telescoping:
\[
T_1+
 \sum_{\substack{L=1,3,7,\ldots\\ L<P-1}}
       (T_{\min(2L+1,P-1)}-T_L).
\tag{4}
\]
The summand for \(L\) vanishes on every polynomial of degree
at most \(L\).

### Construct one reusable group

Suppose that the existing rows admit a linear reconstruction \(R_n\)
of \(w_t\) from the Butcher weight vector for every \(|t|\le n\).
For \(n=0\), the empty tableau and zero map suffice.

To evaluate a new sampling group, set each new row, corresponding to
a sample point \(x\), to the linear functional
\[
v\longmapsto d_{R_n v}(x)
\tag{5}
\]
on the existing rows. All entries from its own group or from later
groups are zero. Thus its weight on a tree of root degree \(r\)
is a sample of
\[
\widetilde P_{t,n}\coloneqq
 \prod_{i=1}^r d_{R_n\boldsymbol{\Phi}_{t_i}},
\tag{6}
\]
where the weight vectors in (6) are restricted to the preexisting rows.
Regardless of reconstruction errors for larger branches, this
polynomial has degree at most \(r\). If every branch has order
at most \(n\), it equals \(P_t\).

For a band \(L\), use a group of
\(N_L+N_{\min(2L+1,P-1)}\) samples and subtract the two
linear reconstructions. For every tree with
\[
|t|\le n+L+1,
\tag{7}
\]
its contribution is exactly
\((T_{\min(2L+1,P-1)}-T_L)(P_t)\).
Indeed, if \(r\le L\), both the true polynomial and (6) are annihilated.
If \(r>L\), every branch has order at most
\(|t|-r\le n\), since the other \(r-1\) branches are nonempty.
In that case (6) equals (2). This is the only additional observation
needed beyond the original sampling lemma.

A base group \(T_1\) is valid for all trees of order at most \(n+1\),
since every branch is already of order at most \(n\).

### Schedule the groups

Process \(n=0,1,\ldots,P-1\) in order. At step \(n\), the reconstruction
\(R_n\) is already known. Append a base group, and append a band
group for each threshold \(L=2^j-1<P-1\), \(j\ge1\), with \(L+1\) dividing \(n\),
excluding \(n=0\). Every row in this batch uses the reconstruction
from before the batch.

For \(p=n+1\), define the reconstruction \(R_p\) by summing:
* the new base group;
* for each threshold \(L=2^j-1<p-1\), \(j\ge1\), the group built at
  \(n_L=(L+1)\lfloor(p-1)/(L+1)\rfloor\).

The groups exist because \(1\le L+1\le n_L\le p-1\).
Moreover \(p\le n_L+L+1\), so (7) applies. Unselected
bands with \(L\ge p-1\) annihilate \(P_t\) for all \(|t|\le p\).
The selected contributions therefore sum to \(T_{P-1}(P_t)=w_t\)
by (4). This proves the reconstruction property by induction.
Each group reads only earlier stages, so the full tableau is explicit.
The stage count is (1), and the construction does not involve
the output functional.

### Share sample rows within a batch

If the sample sets are nested, every group in one batch uses a subset
of the largest group's sample rows, and all rows read the same \(R_n\).
Hence one can append only the samples of degree
\[
m_n=\min(2^{1+\nu_2(n)}-1,P-1)\quad(n>0),
\]
where \(\nu_2(n)\) is the exponent of two in \(n\). For the initial
batch use \(m_0=1\). View all smaller reconstructions as supported on
subsets of these rows. The width is at most
\[
2C+2C\sum_{n=1}^{P-1}2^{\nu_2(n)}.
\]
With \(k=\lceil\log_2 P\rceil\), the sum is bounded by
\[
(P-1)+\sum_{j=1}^{k-1}2^{j-1}
       \left\lfloor\frac{P-1}{2^j}\right\rfloor
\le (P-1)(k+1)/2.
\]
For \(P=2^k\) it equals \(Pk/2\) exactly. These give the stated
nested-sampler bounds.

For the infinite-perfect-field hypothesis, the linear-size samplers
\(N_m=O_B(m+1)\) are supplied by the earlier
directional-jet construction. On each of the fixed curves, choose all univariate interpolation nodes from one infinite sequence of distinct ground-field scalars. The sample sets are then nested. Its constant can be chosen using a
fixed basis of \(B\), independent of \(D\).
For SDIRK apply the same construction to \(D-\gamma I\) and then
add \(\gamma I\) to the stage matrix: the earlier tree-shift lemma
preserves prefix agreement after the simultaneous shift.

## Interpretation

This improves the general nonsplit triangular prefix growth upper
bound from quadratic to \(O(p\log p)\). It is not a new
upper bound for classical RK accuracy order: the complete exact-flow
elementary weights need not have a fixed finite-dimensional tree algebra.
The result does not assume that the algebra itself is split or
that \(D\) is triangular.

The essential saving is to distinguish root degree from tree order.
The difference of two sampling functionals is reusable
because it annihilates *all* low-degree polynomials, including those
obtained from incorrect reconstructions at individual branches.
High-root-degree trees then need only shorter known prefixes.

## Reproduction

The overall scheduled construction is a written proof. The local degree-band lemmas are Lean-certified; see [Lean.md](Lean.md).
The independent exact replay uses the established rational samplers,
constructs the actual chronological stage rows, and checks the
algebra-valued output on every tree of every prefix. It also
merges duplicate sample points across groups of each batch and omits rows with
zero combined reconstruction coefficient; these optional savings
are not needed for (1).
