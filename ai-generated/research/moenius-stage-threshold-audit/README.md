# Audit of Moenius's 27 December 2026 stage-threshold preprint

**Source.** Marlon Moenius, [The stage threshold for real explicit
Runge–Kutta methods of high order, with rates](https://doi.org/10.5281/zenodo.25683014),
version dated 2026-12-27. The Zenodo API metadata, PDF and source archive
were retrieved directly. The PDF and archive MD5 values agree with the
record: respectively 7d65800445ec17543f2a7711ceb829b8 and
495b3498aa3e549e5a4c265967c7de86. We do not redistribute the paper.

Theorem 1.1 states the real ERK leading constant
\(K=\sqrt2/3\), with lower remainder \(O(p^{3/2-1/15})\)
and upper remainder \(O(p^{5/4})\).
The preprint credits the earlier RKResearch uniform \(1/3\)
lower and its conditional \(\sqrt2/3\) improvement, as well
as Ketcheson's independent construction. The latter's
[pinned nonlinear proof](https://github.com/ketch/high-order-RK-AI/blob/f399ff8e83a7cedc0bdcd4ced1b50e5b10e698c3/realization/nonlinear/PROOF.md)
and [Lean theorem names](https://github.com/ketch/high-order-RK-AI/blob/f399ff8e83a7cedc0bdcd4ced1b50e5b10e698c3/lean/RKGen/Main.lean)
were independently retrieved: they state a rational upper
\(\lfloor (2/3)p^{3/2}+3p\rfloor\) for \(p\ge3\),
with a characteristic-zero field version. That improves
the older \(4/3\) upper even apart from the new preprint.
We have not rerun those Lean proofs.

## New domain extension of the lower argument

The real scalar hypothesis can be removed from the lower bound.
More precisely, **the written argument gives**
\[
 s\ge \frac{\sqrt2}{3}p^{3/2}-O(p^{3/2-1/15})
\]
uniformly for explicit tableaux of order \(p\) over *any nonzero
commutative unital ring*. It is sufficient to assume the caterpillar
word conditions used in the paper. This extension relies on the
preprint's Section 11 combinatorial counting argument; it is not yet
a Lean theorem.

The crucial changes are as follows.

1. Work over a field of characteristic zero or greater than \(p\).
   Replace the moment maps of Lemma 4.2 by the formal integral
   \(x^a\mapsto 1/(a+1)\). The square minor of size
   \(m_j=\min(j+1,p-j)\) is a Cauchy matrix
   \(1/(a+i+1)\), \(0\le a,i<m_j\). Its determinant is nonzero
   whenever the characteristic is zero or exceeds \(p\),
   since all differences and all denominators are nonzero.
   Thus polynomial representatives, the two defect flags,
   and all the letter-advance statements in Section 4 hold
   without an order on the field. Fubini in Lemma 4.2(b)
   is the identical monomial identity over this field.

2. Lemma 11.3 also has an elementary Cauchy proof in place
   of positivity. Write \(m=\min(m_j,m_{j+1})\). If the
   input polynomial has degree less than \(m\), its
   primitive has the form \(xg(x)\) with \(\deg g<m\).
   Zero moments of the primitive include its first \(m\)
   moments and give the nonsingular matrix
   \(1/(a+i+2)\), \(0\le a,i<m\).
   All denominators are at most \(2m\le p\).
   Hence the primitive, and therefore the input, vanishes.
   This is exactly the rank needed for Lemma 11.3.

3. The potential characteristic obstruction in Lemma 5.1
   can be handled without assuming the field characteristic
   exceeds the physical matrix size. Let \(X\) be diagonalizable
   and \(B\) nilpotent. If
   \([X,B^k]=kB^{k+1}\) for all \(k\ge r\), then
   \(\operatorname{ad}X\) acts on
   \(\operatorname{span}\{B^r,B^{r+1},\ldots\}\) and is
   nilpotent there. But it is diagonalizable on the full matrix
   space, hence zero on that invariant span.
   In particular \(rB^{r+1}=0\).
   Thus Lemma 5.1(a), the case \(r=1\), holds in *every*
   characteristic; part (b) holds provided only that \(r\)
   is nonzero in the field. No condition on the nilpotence index
   or ambient size is required.

4. In the proof of Lemma 5.3 the sole use of part (b) is with
   \(r=\dim U+\dim V+1\). Induction preserves its validity
   when the characteristic exceeds \(\dim U+\dim V+1\):
   every prefix, suffix and quotient reduces these dimensions,
   and the base case uses part (a). Lemma 5.2 and Lemma 7.1
   use part (a) only and need no restriction on physical size.
   Proposition 5.4 therefore has the stated conclusion when
   the characteristic exceeds \(1+\delta(A)+\delta(C)\).

5. In Section 11's staggered-window proof, Proposition 5.4
   is applied in Proposition 11.6 with
   \(\delta(A)+\delta(C)=\sum_c\phi_c\le s_0\), where
   \(s_0=\lceil2L/\eta\rceil+2=O(p^{2/15})\)
   and \(L=\lceil1/\eta\rceil,\ \eta=p^{-1/15}\).
   The charged cells are omitted and each remaining \(\phi_c\)
   is at most one. For all sufficiently large \(p\), the
   field characteristic condition \(>p\) is more than sufficient.
   All remaining ranks, marks, fee counts, averaging and
   inequalities in Section 11 are over integers or ordinary
   real scalars formed from dimensions; they make no use of
   an ordering or topology on the coefficient field.
   The constants, including the threshold for this scale
   inequality, are independent of the field.

Finally the cleared tall-tree condition makes \(p!\) a unit
in every nonzero ring admitting an order-\(p\) method.
Pass to any maximal residue field, whose characteristic is
zero or greater than \(p\). The stage count is unchanged
under reduction. The preceding uniform lower therefore gives
the ring result, including positive characteristic, with a
uniform enlargement of the implicit constant for small \(p\).

The sharp real upper does not transfer this way: it uses distinct
real roots of perturbed Chebyshev-related polynomials. Its
construction can be made over the real algebraic numbers (choose
algebraic perturbations and solve algebraic linear systems),
hence establishes the same leading upper over every real closed
field. All ordered fields inherit the lower, but need not contain
these algebraic coefficients. The preprint's lower uses strict
triangularity; it is not a DIRK lower argument as written.
The real ERK upper does of course apply to DIRK by inclusion.

## Initial proof audit

The circuit construction in Proposition 3.1 replaces the older
local solver with a width-\(w\), polynomial dimension-\(N\) circuit
using \(d(w+2d-1)\) probes for even \(d\) with \(d^2\ge N+w+d\).
The Chebyshev derivative functionals give the two monic leading
relations. Normal ordering by \(JZ=ZJ-J^2\) gives batch updates,
the last batches recover all derivatives needed for Hermite
interpolation, and the distinct spectra give a block-lower-triangular
diagonalization without disturbing strict triangularity of the
primitive matrix. In a lift, \(w=R-1\), \(N=k+2R\),
\(R\le k^{3/4}\), so the cost is \(R\sqrt k+O(k)\).
The \(O(k)\) contributions sum to \(O(p^{5/4})\); two
half-order programs and the reflected adjoint endpoint construction
give the claimed real upper. The lift uses the quadratic Taylor
remainder beyond the paid cutoff, and each linear probe is an
actual nonlinear RHS call, so the construction addresses full
rooted order, not merely linear words.

For the lower, Proposition 4.3 gives the window-to-circuit reduction;
Sections 5–7 establish the local pivot/index/path inequalities;
Sections 8–9 integrate the rank charges. The independent quantitative
version in Section 11 uses the same local index bound, but
staggered cells avoid the compactness subdivision. We read both
arguments; no gap was identified in this initial line-by-line audit.
In particular the lower allows equal and zero clocks and signed
output weights: no distinctness or positivity of weights enters
the actual flags. Section 11 involves substantial bookkeeping;
the audit and the new coefficient-domain extension remain written
arguments, not an independent formal verification.
