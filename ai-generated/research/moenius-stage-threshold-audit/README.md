# Audit of Moenius's 27 December 2026 stage-threshold preprint

**Updated status, 28 December.** The lower proof, including weak
triangularity and the coefficient-ring extension, is now fully
[Lean-certified](LEAN-SHARP-COEFFICIENT.md), with improved remainder
exponent 3/44. The initial written audit is preserved below.
The [upper proof core](../moenius-sharp-upper/README.md) verifies the
local real circuit and dense-lift algebra, but not the full upper bound.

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

## Extending the rate argument to weak triangularity (DIRK)

The strictness obstacle can be removed in the local lemmas of the
quantitative proof. The following is a **new written extension**:
it gives the same leading lower coefficient and remainder order for
lower-triangular tableaux, with no diagonal hypothesis, over all
nonzero paid rings. The real upper follows by inclusion from the
ERK construction. A separate independent audit and Lean
formalization of this extension are still needed.

The changes are confined to Lemmas 5.2, 5.3, 7.1 and the numerator
in Proposition 11.6. Work over a field, with \(B\) lower triangular,
\(X\) diagonal and \(Q=[X,B]-B^2\). Let \(P_0\) denote the spectral
projection of \(B\) onto its generalized zero-eigenspace;
it is a polynomial in \(B\). Define the zero index to be the
nilpotence index on that subspace (zero for the zero space).
For a triangular block decomposition the zero index is
subadditive, and a block on which \(B\) is invertible costs zero.
Spectral projections commute with restriction to an invariant
subspace and descent to a quotient.

### Weak replacement for Lemma 5.2

If \(\operatorname{rank}Q=q\), \(B\) has a monic annihilating
polynomial of degree at most \(3q+2\).
Select the \(q\) independent rows of \(Q\) in chronological
order and isolate each as a singleton physical block.
In each intervening consecutive block all rows of \(Q\)
are combinations of earlier selected rows, supported strictly
before the block. Thus its principal \(Q\)-block vanishes.
The principal matrices there obey the same commutator relation;
their \(B\)-diagonals vanish, so Lemma 5.1(a) gives square zero.
The at most \(q+1\) intervening blocks cost at most two degrees
each; the \(q\) singleton blocks cost one each. The product of
the diagonal-block annihilators annihilates the triangular matrix.

### Sharpness of the weak rank-only bound

The degree \(3q+2\) cannot be reduced solely under the hypotheses
of weak Lemma 5.2, even over \(\mathbb Q\) with nondecreasing
clocks. For each \(q\ge0\), interleave \(q+1\) two-row
zero-diagonal blocks with \(q\) singleton blocks of diagonal
\(\beta_k=k\), \(1\le k\le q\). All rows within a block have one
clock, with successive block clocks increasing by \(D=2q+1\).
For each singleton at position \(k'\), let \(j=k'-1\) and
\(i=k'+1\), and set
\[
 Q=\sum_{k=1}^q
 (\mathbf e_{k'}+\mathbf e_i)
 (\mathbf e_j^{\mathsf T}-\beta_k^2\mathbf e_{k'}^{\mathsf T}).
\]
Its rank is \(q\): it is a sum of \(q\) rank-one terms, and
the singleton principal minor is diagonal and nonsingular.

Prescribe the internal strict entry of each two-row block
to be 1. For every other strict entry, in increasing order of
distance from the diagonal, solve
\[
 (x_i-x_j-b_{ii}-b_{jj})b_{ij}
 = Q_{ij}+\sum_{j<a<i}b_{ia}b_{aj}.
\]
The coefficient is positive by the choice of \(D\), so these
equations determine a rational lower-triangular matrix \(B\)
with residual \([X,B]-B^2=Q\). The internal block equation is
identically zero.

Eliminate the invertible principal singleton block in \(B\)
at eigenvalue zero. The Schur complement on the \(m=2q+2\)
zero-diagonal positions is strictly lower triangular.
Its first subdiagonal entries within the two-row blocks
are 1. Across a singleton \(k'\), put
\(P=b_{ik'}b_{k'j}<0\), since the two entries have
numerators \(-\beta_k^2\) and 1 and positive denominators.
The effective entry is
\[
 b_{ij}-P/\beta_k
 =\frac{\beta_k+(\beta_k-(x_i-x_j))P}
        {\beta_k(x_i-x_j)}>0.
\]
Only the intervening singleton contributes to this entry.
Hence the Schur complement has rank \(m-1\), and
\(\dim\ker B=1\). Zero has algebraic multiplicity \(m\),
so its nilpotent primary block has size \(m\); the \(q\)
distinct nonzero eigenvalues each contribute one degree.
The minimal polynomial is exactly
\(t^{2q+2}\prod_{k=1}^q(t-k)\).

A five-row rational fixture is
\[
 X=\operatorname{diag}(0,0,2,4,4),\qquad
 B=\begin{pmatrix}
 0&0&0&0&0\\
 1&0&0&0&0\\
 1&1&1&0&0\\
 -1/4&0&-1&0&0\\
 -3/8&-1/4&-1&1&0
 \end{pmatrix}.
\]
Here the residual has rank 1, \(B^3(B-I)\ne0\), and
\(B^4(B-I)=0\). Exact independent rational checks of the
general family for \(q=0,\ldots,6\) verified the residual,
rank, and minimal polynomial degree, in addition to the
finite-field checks for \(q=0,\ldots,12\) over \(\mathbb F_{1009}\).
These examples are abstract matrix pairs, not claimed to be RK
tableaux. Reducing the V-stop allowance therefore requires
additional structure of that particular compression, not
a stronger rank-only estimate.

### Weak replacement for Lemma 5.3

**Lemma.** Suppose \(U\) is a \(B\)-invariant column space and
\(V\) a \(B\)-invariant row space with \(Q(V^\perp)\subset U\).
Put \(u=\dim U,\ v=\dim V\). If the characteristic is zero
or greater than \(u+v+1\), the zero index of \(B\) is at most
\(u+v+2\), and its nonzero generalized eigenspace has dimension
at most \(u+v\).

The second claim follows immediately: \(\operatorname{rank}Q\le u+v\),
and the nonzero diagonal entries of \(B\) give a nonsingular
principal triangular minor of \(Q\), whose diagonal is
\(-b_{ii}^2\).

For the first claim use the proof of Lemma 5.3 with the following
modifications. Let \(w_i\) (\(1\le i\le u\)) be the reduced
first-pivot basis of \(U\), with pivots \(a_i\), and \(z_j\)
(\(1\le j\le v\)) the reduced last-pivot basis of \(V\), with
pivots \(b_j\), both increasingly ordered. As in (5.1),
\[
 Q=\sum_i w_i p_i+\sum_j t_j z_j,
\]
where \(p_i\) is row \(a_i\) of \(Q\), and \(t_j\) is column \(b_j\)
after subtracting the first sum. Weak triangularity means
\(p_i\) is supported through \(a_i\) and \(t_j\) from \(b_j\).
At a zero diagonal of \(B\) these supports are strict: \(Q\)
has zero diagonal there, and the first sum has zero diagonal
there too. The hypotheses still pass to principal prefixes
and suffixes with the same pivot counts.

Induct on physical size. For \(u=v=0\), \(Q=0\) forces every
diagonal of \(B\) to vanish and then \(B^2=0\).

*Case 1: \(a_u>b_v\), or \(v=0\) and \(u>0\).* On the suffix
starting at \(a_u\), \(Q=w_u p_u\), and \(B w_u=\beta w_u\),
where \(\beta\) is the associated diagonal entry.
Let \(K\) be the span of \(X^k w_u\) for \(k\ge0\).
The identity
\(BX=XB-B^2-Q\) shows inductively that \(B\) preserves the filtration
of \(K\) by degree in \(X\), acting by \(\beta\) on each
successive quotient: \(Q\) maps the suffix into the line \(w_u\).
If \(\beta\ne0\), \(B|_K\) is invertible. If \(\beta=0\),
\(p_u\) is supported strictly before \(a_u\), so \(QK=0\).
Then the same induction starting from \(Bw_u=0\) gives \(BK=0\).
In either case the zero index on \(K\) is at most one.
The row space \(V\) annihilates \(K\). Pass to the quotient
by the \(X,B\)-invariant \(K\), retaining diagonal \(X\) by
first-pivot coordinates and lower triangular \(B\).
The hypotheses descend, with \(u\) reduced by at least one.
Induction and the additive zero-index bound finish the case.

*Case 2: \(b_1<a_1\), or \(u=0\) and \(v>0\).* Reverse the
coordinates and transpose \(X\) and \(-B\) as in the original
proof; this interchanges \(U,V\) and preserves the zero index.

*Case 3: \(u,v>0,\ a_u\le b_v,\ a_1\le b_1\).* The prefix strictly
before \(a_i\) has at most \(i-1\) pivots of \(U\) and \(v-1\)
of \(V\). Its zero index is at most \(i+v\) by induction.
If the support of \(p_i\) includes \(a_i\), that last diagonal
is nonzero, and adjoining the singleton does not increase the
zero index. Therefore \(p_i B^hP_0=0\) for \(h\ge i+v\).
The suffix strictly after \(b_j\) has at most \(u-1\) and
\(v-j\) pivots, so its zero index is at most \(u+v-j+1\).
Again the boundary singleton, if needed, has nonzero diagonal.
Consequently \(P_0B^h t_j=0\) for \(h\ge u+v-j+1\).

The span of the columns with pivots at or after \(a_i\) is
\(B\)-invariant within \(U\) and has dimension \(u-i+1\).
Hence \(P_0B^h w_i=0\) for \(h\ge u-i+1\).
Dually \(z_j B^hP_0=0\) for \(h\ge j\).
These four identities prove
\[
 P_0 B^h Q B^k P_0=0\quad(h+k\ge u+v),
 \quad QB^mP_0=P_0 B^mQ=0\quad(m\ge u+v).
\]
The last two identities are important: compression of \(X\)
to the zero spectral subspace need not be diagonalizable.
They instead imply that the two off-diagonal spectral
blocks of \([X,B^mP_0]\) vanish for \(m\ge u+v\).
For example set \(S_m=(I-P_0)XB^mP_0\).
From \(QB^mP_0=0\) follows \(S_{m+1}=B S_m\),
and \(S_m=0\) for all sufficiently large \(m\).
Invertibility on the nonzero spectral part propagates the
zero backwards to \(m\ge u+v\).
The other block follows by the same argument on rows.

Thus for \(m\ge u+v+1\) the full-space identity is
\[
 [X,(BP_0)^m]=P_0[X,B^m]P_0
              =m(BP_0)^{m+1}.
\]
The middle terms in the commutator expansion vanish by the
first of the three identities. The strengthened Lemma 5.1(b)
above, applied to the nilpotent \(BP_0\) with
\(r=u+v+1\), gives zero index at most \(u+v+2\).
This completes the induction. All appearances of \(r\)
are at most \(u+v+1\).

### Propagation through the path and rate estimates

Proposition 5.4 works with lower-triangular compressions in place
of strict ones. Apply the preceding weak lemma to the same \(U_1,V_2\).
Writing \(d=\delta(A)+\delta(C)\), the dimension estimate on
the resulting \(B\)-invariant quotient is now
\[
 \dim(C/A)\ \le\ (2+d)\dim\ker(B|_{C/A})+d .
\]
The two terms count the zero and nonzero generalized eigenspaces.
No diagonalizability of the induced \(B\) is assumed.

For Lemma 7.1(a), use \(m=3J+2\) instead of \(2J+2\).
The V-stop compression has \(\operatorname{rank}Q_0\le J\)
as before, because discarded residuals advance one grade.
By the weak Lemma 5.2 it has a monic annihilator \(f\) of
degree \(d_f\le m\). Lifting back across the compression gives
\(f(B)V_r\subset D_{r+m}\): each removed vector in \(D_r\)
is advanced at most \(m\) times. Given \(v\in V_r\cap D_{r+2}\)
and any exponent \(k\), divide \(x^k\) by \(f(x)\).
The remainder, of degree below \(d_f\), sends \(v\) into
\(D_{r+m+1}\); the multiple of \(f\) sends \(v\) into
\(D_{r+m}\) because \(V_r\) is \(B\)-invariant.
This replaces (7.1) for the required inputs.
Normal ordering and the dual D-stop argument then give the
same path bound \(r+c+m+2\), with the new value of \(m\).

Section 11 uses \(J=3\), so the path allowance increases from
10 to 13. In Lemma 11.4 replace each \(h_i-10\) by
\(h_i-13\) and the threshold 21 by 27: the middle interval
count is unchanged, so \((T-27)\phi\le N\).
Use \(T=\lceil32/\eta\rceil\) instead of \(\lceil26/\eta\rceil\)
in the choice of scales. All the displayed asymptotic scale
inequalities remain unchanged. Lemma 11.5 is already valid
for weak triangular matrices (its frame crossing arguments
do not require a zero diagonal).

Finally in Proposition 11.6 write \(d=\sum_c\phi_c\).
The window fee inequality gives \(d\le m_I\), the total
number of marks over the run in the group.
The rank comparison is unchanged, so the kernel dimension
is at most \(\kappa_{j,I}\), as in the original proof.
Apply the new dimension estimate to \(C/A\), subtracting
at most \(d\le m_I\) for its nonzero spectral part.
Replace the numerator of (11.8) and subsequent sums by
\[
 y_{j,I}\coloneqq
 \bigl(\min(n_{j,I},n_{g_0,I})-2m_I\bigr)_+.
\]
One still has \(y_{j,I}/\kappa_{j,I}\le2+d\).
The only change in the three-sum proof of Lemma 11.7 is that its
lower estimate is now \(y_{j,I}\ge n_{g_0,I}-3m_I\)
instead of a loss of \(2m_I\). Multiplying this extra loss by
the group length and dividing by \(\sqrt m\) gives another
\(O(T_0/\sqrt m)\) times its mark count, already
\(O(\eta\Sigma)\) in (11.5). Both upper estimates only improve
when \(y\) decreases. Hence Theorem 11.1 follows with the same
asymptotic coefficient and relative order of the remainder.

The characteristic requirement of the weak lemma is exactly
the one already checked for Proposition 5.4 in the ring
extension (\(d+1\le s_0+1<p\) for large \(p\)).
All other rank comparison and formal moment statements apply
unchanged to DIRK. Thus the argument gives the same lower bound
uniformly over nonzero rings admitting order \(p\); over real
closed fields the ERK upper proves matching sharp leading growth
also for unrestricted DIRK. Strict common nonzero diagonals are
not being optimized here.

### Follow-up audit (27 December 2026)

A second reader independently checked the two weak local lemmas,
including the interleaved-pivot case. The following downstream
checks were then made against the original source:

* In Proposition 5.4 the quotient by the invariant space \(A\)
  has lower-triangular \(B_1\) in first-pivot coordinates, regardless
  of its diagonal. Its commutator residual maps \(C_1\) into
  \(U_1=\pi XA\), and \(B_1U_1\subset U_1\) follows from
  \(QC\subset A\). The second restriction has diagonal \(X_2\);
  the row space of \(X_1\)-escape functionals is \(B_2\)-invariant
  by the same commutator identity. This is precisely the hypothesis
  of the weak mixed lemma. The dimension bound uses the zero
  primary part and the dimension of the complementary part, not
  the nilpotence of the whole quotient.
* In Lemma 7.1 the compression is not a genuine invariant quotient
  by \(D_r\). However, each compression error is in \(D_r\) and at
  most \(m\) subsequent letters occur in lifting the annihilating
  polynomial. Powers of arbitrary degree are then handled by
  polynomial division and the invariance of \(V_r\), not by
  propagating the compression errors an unbounded number of times.
  The normal-ordering induction and reverse-transpose duality
  consequently remain valid.
* Section 11 changes only the two stop allowances to 13, the fees
  to \(T-27\), and the numerator of the rank estimate. The middle
  interval still contributes \(2(t-1)\); its proof counts marks
  and is independent of triangular strictness. With
  \(T=\lceil32/\eta\rceil\), the scale relationships and averaged
  fee estimate retain their orders. The rank cost in Proposition
  11.6 stays at most \(m_I\); its extra spectral dimension costs
  at most another \(m_I\). The loss of one more \(m_I\) in the
  normalized lower sum is bounded by the same
  \(T_0/\sqrt m=O(\eta)\) factor. The two upper sums only decrease.
  The final Cauchy–Schwarz bound thus has the same leading
  coefficient and remainder exponent.

One reason to retain the full ambient commutator in the mixed
lemma is the following exact counterexample to spectral
compression of the clock. Take \(X=\operatorname{diag}(0,1,0)\)
and \(B\) with rows \((0,0,0),(1,1,0),(1,1,0)\). Then \(B^2=B\),
and \(P_0=I-B\). On the zero primary space, \(P_0X\) sends
\((1,-1,0)^\top\) to \((0,0,1)^\top\) and kills the latter.
It is not diagonalizable, although \(X\) is. The proof above
avoids this shortcut. A separate exact finite-field stress panel
of 10,000 small prescribed-residual instances found no violation
of the local bounds; this is supporting experimentation, not a
coverage certificate.

These checks found no gap in the written transfer. They do not
constitute Lean kernel verification, and the preprint's quantitative
counting argument remains a dependency.

### First native Lean layer

The elementary core of Lemma 5.1 is now isolated in
[DiagonalCommutatorTail.lean](../../lean/RKCert/ReviewedNative/Chronological/DiagonalCommutatorTail.lean).
It replaces diagonalizability of the commutator operator by its
literal coordinate formula: for \(X=\operatorname{diag}(x_i)\),
\[
 [X,M]_{ij}=(x_i-x_j)M_{ij}.
\]
If \([X,B^m]=mB^{m+1}\) for \(m\ge r\) and \(B\) is nilpotent,
backwards induction from an eventual zero power gives
\((x_i-x_j)(B^r)_{ij}=0\) for every \(i,j\). Hence
\(r B^{r+1}=0\). Over an integral domain the sole scalar
condition is \(r\ne0\) in the domain. This is also the direct
coordinate proof needed for the ambient zero-primary argument.

The module proves the scalar recurrence, its matrix-power
consequence, the commutator Leibniz formula, the resulting
square-zero criterion, the strict triangular power-vanishing
lemma over any commutative ring, and the square-zero criterion
for **weakly** lower triangular matrices over integral domains.
In the latter criterion the diagonal equation implies that the
diagonal of \(B\) is zero before invoking nilpotence.

The source was checked with Lean 4.34.1 and matching mathlib
(`d13f23b723b8a846827a245b89c10fc7d3f11612`), and Lean 4.36.0
and matching mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`),
and Lean 4.37.1 with matching mathlib
(`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`).
The 4.34.1 and 4.37.1 exported-module audits report only the standard
`propext`, `Classical.choice`, and `Quot.sound` axioms for
all six theorems. This is a native local lemma, not a
formalization of the mixed-pivot lemma, quantitative counting
argument, or sharp asymptotic theorem.

### Ambient primary-block layer

[PrimaryCommutator.lean](../../lean/RKCert/ReviewedNative/Chronological/PrimaryCommutator.lean)
formalizes the remaining algebra at the end of weak Lemma 5.3,
conditional only on a primary splitting and the three residual
vanishings. In an arbitrary ring let \(P^2=P\), \(P+R=1\),
\(BP=PB\), \(B^NP=0\), and \(DBR=RBD=R\). For
\(Q=[X,B]-B^2\), suppose
\[
 QB^mP=PB^mQ=0\quad(m\ge r),\qquad
 PB^hQB^kP=0\quad(h+k\ge r).
\]
The right mixed block \(S_m=RXB^mP\) then satisfies
\(S_{m+1}=BS_m\); \(D\) reverses this recurrence and
eventual nilpotence gives \(S_m=0\). The left mixed block
follows from the same theorem in the opposite ring, with
the sign of \(X\) reversed. The sandwich Leibniz identity
gives the remaining diagonal block. Thus in the **ambient**
ring,
\[
 [X,(BP)^m]=m(BP)^{m+1}\qquad(m\ge r+1).
\]
For diagonal \(X\) over an integral domain with \(r+1\ne0\),
the preceding native coordinate lemma now yields
\((BP)^{r+2}=0\).
The backwards zero-propagation lemma is shared with the
scalar proof in DiagonalCommutatorTail. No Jordan-form
or spectral theorem is used for these identities.

This establishes the algebraic exit of weak Lemma 5.3; the
construction and functoriality of the primary projection,
the induction on mixed pivots that establishes the
residual vanishings, and the rank/counting argument still
require separate formalization.

Both modules, including the shared back-propagation lemma, were
built and imported on Lean 4.34.1, 4.36.0, and 4.37.1 with
matching mathlib revisions listed above. The imported-module
audit of all thirteen public theorems reported only subsets of
the three standard axioms.

### Polynomial primary decomposition

[PrimaryProjection.lean](../../lean/RKCert/ReviewedNative/Chronological/PrimaryProjection.lean)
constructs the splitting required by the preceding theorem for
every square matrix \(B\) over a field, without assuming that all
eigenvalues lie in the field. Factor the characteristic polynomial
as \(t^a g(t)\) with \(g(0)\ne0\), taking \(a\) equal to its
least nonzero coefficient index. Bézout gives
\(u(t)t^{a+1}+v(t)g(t)=1\). Define
\[
 P\coloneqq g(B)v(B),\qquad R\coloneqq B^{a+1}u(B),
 \qquad D\coloneqq B^a u(B).
\]
Cayley–Hamilton gives \(B^{a+1}g(B)=0\). Consequently
\(P+R=I\), \(P^2=P\), \(R^2=R\), \(BD=DB=R\) and
\(B^{a+1}P=0\); the three operators are polynomials in \(B\).
The general ring lemma formalizes these identities separately.
Since these expressions are polynomial, they transport under
restriction to invariant spaces and passage to invariant
quotients; the corresponding matrix-coordinate transport
remains to be formalized in the mixed-pivot proof.

The two new public theorems were built and imported on Lean
4.34.1, 4.36.0, and 4.37.1, with the same matching mathlib
revisions and only standard axioms. The primary projection
is no longer an assumed existence result. The remaining
formal work begins with the mixed pivot and transport lemmas.

### Triangular rank and pivot-coordinate infrastructure

[TriangularPrimary.lean](../../lean/RKCert/ReviewedNative/Chronological/TriangularPrimary.lean)
formalizes the dimension estimate used in the weak replacement
of Proposition 5.4. For any polynomial in a lower triangular
matrix, lower triangularity is preserved. A nilpotent lower
triangular matrix has zero diagonal, so Cayley–Hamilton bounds
its nilpotence index by its physical dimension.

For a triangular primary split \(P+R=I\) of \(B\),
\(P\) and \(R\) have diagonal entries 1 on the zero and nonzero
diagonal positions of \(B\), respectively. Principal minors give
the corresponding lower bounds on their ranks; \(PR=0\)
and the rank inequality for products give the reverse bounds.
Thus \(\operatorname{rank}R\) is the number of nonzero
diagonal entries of \(B\). The residual
\(Q=[X,B]-B^2\) for diagonal \(X\) has diagonal \(-b_{ii}^2\),
so \(\operatorname{rank}R\le\operatorname{rank}Q\).
Every application of \(B\) loses at most its nullity in
rank. Consequently, for a matrix of size \(n\), if \(B^kP=0\),
\[
 n\le k(n-\operatorname{rank}B)+\operatorname{rank}Q.
\] Combining with the
ambient primary commutator lemma gives this estimate for \(k=r+2\)
under the three residual vanishings at threshold \(r\), provided
\(r+1\) is nonzero in the coefficient field.

[ReducedPivotFrame.lean](../../lean/RKCert/ReviewedNative/Chronological/ReducedPivotFrame.lean)
uses the existing [greedy coordinate pivots](../../lean/RKCert/ReviewedNative/Chronological/Pivots.lean)
to construct the reduced first-pivot basis and the projection
onto it. Earlier pivot values determine every earlier coordinate.
The restricted and quotient matrix representations are identified
with the literal pivot and retained-coordinate compressions.
Both preserve lower triangularity and compress an arbitrary
diagonal clock to its diagonal on the retained physical labels.
For restrictions the diagonal of the triangular operator is
also preserved.

Finally, a shared lemma in PrimaryCommutator handles a finite
residual decomposition \(\sum_i W_iL_i\): if
\(PB^hW_i=0\) at \(h\ge a_i\) and \(L_iB^kP=0\) at
\(k\ge b_i\), with \(a_i,b_i\le r\) and \(a_i+b_i\le r+1\),
then the three residual vanishings follow. This isolates the
integer pivot-count argument from construction of the basis.
The next steps in weak Lemma 5.3 are the two-sided rank-one
residual decomposition (now supplied below), its four threshold
families by induction and transport, and the separated pivot cases. The tableau flag and quantitative
counting
arguments are still external to these formal lemmas.

### The two eliminations as intrinsic linear algebra

[QuotientCommutator.lean](../../lean/RKCert/ReviewedNative/Chronological/QuotientCommutator.lean)
formalizes both algebraic eliminations of Proposition 5.4. For a
quotient map \(\pi\) with section \(\iota\) and induced primitive
\(B_1\), write \(X_1=\pi X\iota\). The residual on the quotient
is exactly
\[
 Q_1=\pi Q\iota-\pi X(B\iota-\iota B_1).
\]
If \(A\subset C\) are the two invariant spaces and
\(XA\subset C\), \(QC\subset A\), the correction lies in
the image of \(XA\). The new column space is invariant and
the quotient residual maps the image of \(C\) into it.

In the second elimination, restrict to the image of \(C\).
The rows obtained by composing annihilators of this space
with the clock, and then restricting, form an invariant row
space. On their common kernel the clock image is already in
the restricted space, so the compressed commutator equals
the actual residual restricted and projected. The resulting
two escape dimensions add to the original two boundary
dimensions, as proved by rank-nullity and duality (without
natural-subtraction bookkeeping). Together with the reduced
pivot coordinate representations, this is the algebraic
reduction required before applying the mixed lemma.
The mixed-pivot induction itself is not yet formalized.

The combined audit entry point is
[AuditMoeniusTriangularCore.lean](../../lean/AuditMoeniusTriangularCore.lean).
From the `ai-generated/lean` package, after selecting a matching
Lean/mathlib toolchain, run:
```sh
lake build RKCert.ReviewedNative.Chronological.SeparatedPivotReduction
lake env lean AuditMoeniusTriangularCore.lean
```
The expanded audit prints the axioms of 101 proof entry points, and is
not a certificate of the full asymptotic theorem.

All 101 audit entry points were imported and checked on Lean
4.34.1, 4.36.0, and 4.37.1 with matching mathlib; every proof
uses only subsets of the standard axioms. The shared diagonal
product and rank inequality include compatibility proofs for
APIs missing on the oldest tested pin.

### Canonical two-sided residual decomposition

[ResidualPivotDecomposition.lean](../../lean/RKCert/ReviewedNative/Chronological/ResidualPivotDecomposition.lean)
constructs the actual rank-one terms for the mixed lemma. Let \(U\)
be the column subspace and \(V\) the row subspace, and suppose
\(Q(V^\perp)\subset U\). The canonical reduced first-pivot basis
of \(U\) gives a column projection \(S\colon K^n\to U\).
For every column of \(Q\), its projection is determined by the
physical pivot rows of \(Q\). Thus
\[
 SQ=\sum_{i\in I}w_iQ_{i,:},\qquad T=Q-SQ,
\]
where \(I\) is the first-pivot set and \(w_i\) is the reduced
basis vector with pivot \(i\). Because \(S\) acts identically
on \(U\), \(T\) vanishes on \(V^\perp\). Every row of \(T\)
therefore belongs to \(V\) by double annihilator duality.

Apply the same greedy coordinate construction to \(V\), reading
coordinates in reverse order. For its reduced last-pivot row
basis \(z_j\), indexed by the physical last pivots \(j\in J\),
the exact decomposition is
\[
 Q=\sum_{i\in I}w_iQ_{i,:}+\sum_{j\in J}T_{:,j}z_j.
\]
There are exactly \(\dim U+\dim V\) terms. If \(Q\) is lower
triangular, then each term is lower triangular: \(w_i\) and
\(T_{:,j}\) have zero entries before their pivots; \(Q_{i,:}\)
and \(z_j\) vanish after their pivots. At a zero diagonal
entry of \(Q\), the row or column factor taken from the
residual also vanishes at the boundary itself. The proof also
gives the intrinsic estimate \(\operatorname{rank}Q\le\dim U+\dim V\).

This removes the decomposition and support hypotheses from
the next stage of the mixed-pivot proof. The threshold
bounds for primary-projected powers, separated-pivot cases,
and the quantitative flag argument still require formalization.


### Primary transport and separated-pivot reduction

[PrimaryTransport.lean](../../lean/RKCert/ReviewedNative/Chronological/PrimaryTransport.lean)
proves polynomial intertwining for rectangular matrices and
intertwining of independently chosen zero-primary projections.
The latter follows by vanishing of the two mixed blocks, using
a power of the complementary inverse to turn nilpotence into
zero. It does not assume that the two decompositions use the
same Bézout polynomials.

A useful equivalent recursive predicate is that every vector
annihilated by some power of (B) is annihilated by (B^k).
This is equivalent to (B^kP_0=0); the recursive argument now
need not transport primary projections at each quotient.

[SeparatedClockOrbit.lean](../../lean/RKCert/ReviewedNative/Chronological/SeparatedClockOrbit.lean)
formalizes the clock orbit in Case 1 of the weak mixed lemma.
There is a shorter way to obtain its local residual property
than expanding the rank-one decomposition. On the suffix
starting at the last column pivot (a), the entire suffix
annihilates (V), since every last row pivot is earlier than
(a). The residual maps the suffix into (U) and preserves
suffix support by lower triangularity. The suffix of (U)
is exactly the line of the last reduced pivot vector
(mathbf w). Thus for (eta=b_{aa}),
[
 Bmathbf w=etamathbf w,qquad
 Q(	ext{suffix})subseteq Kmathbf w.
]
If (eta=0), the residual diagonal at (a) is zero, so
the residual vanishes on the whole suffix.

Write (W_m=operatorname{span}{X^jmathbf w:0le j<m}).
The commutator relation gives
((B-eta I)W_{m+1}subseteq W_m).
Consequently ((B-eta I)^mW_m=0). On the clock orbit this
proves that (B) has zero kernel if (eta
e0); when
(eta=0), the vanishing residual instead gives (BW=0)
by direct induction. The orbit is invariant under both
operators and is annihilated by (V).

[InvariantClockQuotient.lean](../../lean/RKCert/ReviewedNative/Chronological/InvariantClockQuotient.lean)
proves the descent of the residual and of the invariant
row/column spaces under any quotient by such an invariant
kernel. The row-space dimension is unchanged, and the
column-space dimension drops strictly if a nonzero column
vector lies in that kernel.

[SeparatedPivotReduction.lean](../../lean/RKCert/ReviewedNative/Chronological/SeparatedPivotReduction.lean)
combines this with the literal chronological quotient
compression. Its main theorem supplies a lower triangular
compressed primitive, diagonal clock, preserved mixed residual
hypothesis, strictly smaller column dimension and unchanged row
dimension. It lifts a quotient nilpotent-vector threshold (k)
to the ambient threshold (k+1). A separate general lemma
gives cost zero for an injective invariant kernel, which is
also useful for the nonzero boundary singleton in Case 3.

[ReflectedPivotReduction.lean](../../lean/RKCert/ReviewedNative/Chronological/ReflectedPivotReduction.lean)
supplies both separated cases on a new literal Fin index. Reflection
reverses and transposes the primitive and **negates the clock**:
if Q = XB-BX-B², the new residual is exactly the reverse-transpose
of Q. The reversed dot-product pairing swaps the two invariant
spaces, preserves their dimensions and identifies their pivot sets.
Equality of ranks of corresponding powers transports the nilpotent
threshold. Order-preserving reindexing returns the compressed pair
to Fin, so both separated reductions strictly lower the mixed
dimension budget u+v, independently of the physical size.

[MixedSplitQuotient.lean](../../lean/RKCert/ReviewedNative/Chronological/MixedSplitQuotient.lean)
handles projection when the original row space does not annihilate
the lost coordinates. Intersect the row space with the range of the
dual projection and use the double annihilator to find an actual
lift of each projected vector killed by the full original row space.
This is not an assumption that the unprojected residual still lands
in the original column space on a larger kernel.

[MixedPrincipalPrefix.lean](../../lean/RKCert/ReviewedNative/Chronological/MixedPrincipalPrefix.lean)
instantiates that descent on each strict chronological prefix,
bounds both compressed dimensions by the literal first/last pivot
counts in that prefix, and proves that a nonzero boundary diagonal
costs no additional coordinate of a nilpotent vector whose earlier
coordinates vanish.

[InvariantPivotThreshold.lean](../../lean/RKCert/ReviewedNative/Chronological/InvariantPivotThreshold.lean)
bounds the invariant suffix dimension by its actual surviving first
pivots and uses the finite-dimensional kernel-power stabilization
theorem on that invariant subspace. Polynomial primary projection
preserves the subspace. This proves the first of the four
interleaved factor thresholds, for each canonical reduced column
basis vector, with index at most the number of first pivots at or
after its own pivot. [InterleavedPivotThreshold.lean](../../lean/RKCert/ReviewedNative/Chronological/InterleavedPivotThreshold.lean)
uses reflection of polynomial evaluation to establish the row dual,
and the strict prefix (respectively reflected prefix) descent to
establish the two complementary factor thresholds. The pivot
partition identity and a missing opposite pivot give their exact
sum bounds, so the literal rank-one decomposition yields the three
primary residual vanishings. The theorem
`mixed_nilpotent_threshold` closes the entire strong induction on
the mixed dimension budget, including both separated cases and
zero budget. Its only scalar condition is that the positive
natural integers through the budget plus one remain nonzero.

The theorem `mixed_window_rank_bound_sharp` consequently certifies
the local lower triangular estimate
\[
n\le(r+2)(n-\operatorname{rank} B)+\operatorname{rank} Q,
\]
and `mixed_window_rank_bound` replaces the final rank by the
invariant-space budget \(r\). Thus the weak version of Lemma 5.3
is fully proved without an assumed nilpotent index or residual
vanishings. The combined audit checks 163 proof entry points
on Lean 4.34.1, 4.36.0 and 4.37.1, with standard axioms only.
The separate rank-only polynomial-annihilator result, path and
flag counting and the ultimate asymptotic theorem still require
formal assembly. No new unconditional finite stage bound follows
from this local theorem alone.

### Completed chronological window estimate and rank-only annihilator

[MixedWindowElimination.lean](../../lean/RKCert/ReviewedNative/Chronological/MixedWindowElimination.lean)
now assembles weak Proposition 5.4. It identifies the actual induced
primitive with the two successive reduced-pivot representations,
uses the previously proved escape dimension identities, and applies
the complete mixed theorem to the resulting lower-triangular pair.
The intrinsic statement, `chronological_window_intrinsic_bound`,
is
\[
\dim C-\dim A\le(d+2)\bigl(\dim C-\dim(A+BC)\bigr)+d,
\]
where the two boundary dimensions sum to \(d\), and the natural
integers through \(d+1\) are nonzero in the field. The compressed
kernel dimension is identified with the displayed difference; no
arbitrary chosen basis or kernel hypothesis remains in the statement.

[RankOnlyAnnihilator.lean](../../lean/RKCert/ReviewedNative/Chronological/RankOnlyAnnihilator.lean)
proves weak Lemma 5.2 in every characteristic. Select the actual
chronological independent residual rows. Any interval between
consecutive pivots has zero principal residual, because every row
within it is a linear combination of strictly earlier pivot rows,
which vanish on those columns. Its principal primitive is therefore
square-zero. Two primitive applications traverse such a gap, and
the monic factor \(X-B_{ii}\) traverses each isolated pivot. Strong
induction on the number of remaining pivots constructs a monic
annihilator of degree at most \(3\operatorname{rank}Q+2\). It also
provides the stronger suffix-specific annihilation statement.
The degree bound matches the exact abstract sharpness family given
above; no characteristic assumption is needed for this lemma.

All 180 combined audit proof entry points are checked on Lean
4.34.1, 4.36.0, and 4.37.1, with standard axioms only. The filtered
polynomial lifting, flag/path estimates, and final asymptotic
counting remain to be joined to these local results.

### Filtered polynomial lifting and the complete V-stop theorem

[FilteredAnnihilatorLift.lean](../../lean/RKCert/ReviewedNative/Chronological/FilteredAnnihilatorLift.lean)
shows that an error of a noninvariant compression introduced at
grade \(r\) propagates through \(k\) primitive letters by at most
\(k\) grades. A polynomial of degree at most \(m\) inherits the
same estimate by summing over its support. Lift the monic compressed
annihilator, then divide arbitrary powers by it. The multiple of the
annihilator maps the invariant visible space into \(D_{r+m}\); the
remainder, on \(D_{r+2}\), maps into \(D_{r+m+1}\).

[FilteredNormalWords.lean](../../lean/RKCert/ReviewedNative/Chronological/FilteredNormalWords.lean)
replaces the normal-order inversion-count induction by an invariant
space: span all \(X^uB^q w\) with \(u\le c\), no restriction on
\(q\), and \(w\in V_r\cap D_{r+2}\). The clock maps this
space into the next cost level; the primitive preserves it, by
induction on the clock cost using the commutator identity. The
residual maps the invariant visible space into the initial defect
space. All typed arrows and their costs are represented directly,
including the free defect-to-visible clock arrow.

[VStopCompression.lean](../../lean/RKCert/ReviewedNative/Chronological/VStopCompression.lean)
assembles the literal V-stop compression (restriction followed by a
noninvariant quotient), checks the rank budget from the two-grade
error-space increment, and applies the lifted annihilator and path
lemmas. For a V stop at grade \(r\), budget \(J\), and path cost
\(c\), the result lies in the target at grade
\[
 r+c+(3J+2)+1.
\]
This is one grade stronger than the conservative weak bound used in
the written downstream audit. The theorem is stated with monotone
Nat-indexed flags; a finite interval can be extended by the full
space after its last grade. The D-stop duality and multicell path
counts are still to be formalized. The full combined audit now
checks 203 entries on Lean 4.34.1, 4.36.0 and 4.37.1, with
standard axioms only.

### Complete dual and single-cell estimates; simultaneous flag charts

[DualWindowPath.lean](../../lean/RKCert/ReviewedNative/Chronological/DualWindowPath.lean)
proves weak Lemma 7.1(b) by reversing the path and reflecting the
pairing. Reflect the primitive and negate the reflected clock.
The dual of each arrow is a nonzero scalar multiple of the reflected
arrow, so all paths preserve their costs and their reflected
annihilator implications. With the terminal grade chosen to be
\(r+1\), a D stop becomes a V stop at zero. This proves the complete
D-stop bound with the same strengthened single-grade allowance.

[CellPathBound.lean](../../lean/RKCert/ReviewedNative/Chronological/CellPathBound.lean)
assembles both stop types and the aligned-bin arithmetic to give
the full single-cell bound \(i+c+2H+(3J+2)+4\), whenever this grade
is at most \(T\). The conservative downstream allowance is retained.

[FlagCoordinates.lean](../../lean/RKCert/ReviewedNative/Chronological/FlagCoordinates.lean)
constructs the single unit lower triangular basis adapted to every
grade of a monotone flag, choosing each column at its first pivot
appearance. Its inverse reads exactly the supported labels, and
the diagonal cell blocks of both the basis and inverse give the
corresponding physical-section chart. These are actual coordinate
maps, not assumed label-basis properties. All 254 combined
audit entries pass Lean 4.34.1, 4.36.0 and 4.37.1.

### Complete multicell join

[MatrixWindowPaths.lean](../../lean/RKCert/ReviewedNative/Chronological/MatrixWindowPaths.lean)
realizes typed paths as literal lower triangular matrices. Interval
restriction commutes with their products and with the primitive
and clock residual. It checks the grade-two crossing bound and the
whole-path, same-cell cost bound in the simultaneous flag charts.

[MultiCellJoin.lean](../../lean/RKCert/ReviewedNative/Chronological/MultiCellJoin.lean)
replaces expansion over all crossing positions by induction with
a retained block-diagonal prefix. At each step, either append the
diagonal block to the prefix, or pay for a strict crossing and
restart from the identity prefix in the later cell. This keeps
entire within-cell products together. The resulting bound on
a nonzero entry from cell \(j\) to cell \(i\) is the clock cost plus
\(\text{fee}(i-j+1)+2(i-j)\).

[MulticellPathBound.lean](../../lean/RKCert/ReviewedNative/Chronological/MulticellPathBound.lean)
assembles these facts into the complete weak version of the
multicell lemma. A path of cost \(c\), starting in grade \(i\),
lands in its target flag at
\[
i+c+c_0(2H+3J+8)
\]
when that grade lies within the window. All 285 combined audit
entry points pass the three Lean pins, with standard axioms only.

### Complete weak one-window fee estimate

[PathClosureBudget.lean](../../lean/RKCert/ReviewedNative/Chronological/PathClosureBudget.lean)
constructs the two path-closure spaces with a bounded clock cost.
Their zero-cost arrows give all the required invariant-space
conditions, their clock loops give nested boundary growth, and
the sum of clock escape dimensions telescopes to the dimension
increment. It also proves the pure integer count of the middle
segment without either stop type (at least two marks per interior
step, with the two boundary losses). The complete theorem
`window_fee_bound` selects the first V stop, last earlier D stop,
and minimum candidate fee, capped at two. For J=3, it returns
\(\phi\le2\) and \((T-27)\phi\le\mathcal N\); when \(\phi<2\) it
constructs the actual pair of subspaces in the window with fee
\(\phi\). This is the weak version of Lemma 11.4, using the
conservative 13-grade reserve. All 300 combined audit entries
pass the three Lean pins. Staggered gluing and the ultimate
global counting proof remain.

[CellDirectSum.lean](../../lean/RKCert/ReviewedNative/Chronological/CellDirectSum.lean)
adds the actual finite direct-product chart for a contiguous partition,
with inverse read/assembly and exact sum of local dimensions. An
operator whose off-diagonal blocks land in the existing target
spaces has an escape dimension exactly equal to the sum of its
diagonal block escape dimensions. This gives the common gluing
algebra needed for the staggered windows. All 313 audit entries
pass the three Lean pins.

## Specialization of the sharp upper to residue rings

The algebraic real upper also establishes sharpness over infinitely
many prime fields at each fixed order. This is a specialization theorem,
not a uniform upper bound over all fields of admissible characteristic.

Fix an order \(p\) and one real algebraic explicit tableau attaining
the construction's width. Let \(L\) be the number field generated by
its finitely many coefficients. By the primitive element theorem,
after clearing a scalar denominator, write \(L=\mathbf Q(\alpha)\)
with \(\alpha\) integral and monic minimal polynomial
\(f\in\mathbf Z[X]\). There is a positive integer \(D\) such that all
tableau entries belong to
\[
 S=\mathbf Z[\alpha,1/D]
  \cong \mathbf Z[1/D][X]/(f).
\]
The cleared rooted-tree order conditions and the zero entries of
the strictly lower triangular tableau are polynomial identities in
\(S\), since \(S\) is a subring of \(L\).

Let \(\ell>p\) be a prime not dividing \(D\operatorname{disc}(f)\).
For any root of \(f\) modulo \(\ell\), there is a ring homomorphism
from \(S\) into the corresponding finite residue field; the same
tableau then satisfies the same order conditions there. In
particular, if \(f\) has a root in \(\mathbf F_\ell\), that root is
simple. Hensel lifting gives compatible roots in every
\(\mathbf Z/\ell^k\), and hence a tableau of the original width over
each of these rings. Order is preserved under all these maps
(the human-authored theorem is `RKResearch.HasOrder.map`).
The rational case \(L=\mathbf Q\) is included, with \(f\) linear.

There are infinitely many primes for which \(f\) has a root in the
prime field. Indeed, suppose the prime divisors of the nonzero
integer values of a nonconstant \(f\) formed a finite set; let \(M\)
be their product. Choose \(a\in\mathbf Z\) with \(b=f(a)\ne0\).
For integral \(t\), the integer \(f(a+bMt)/b\) is congruent to one
modulo \(M\). For sufficiently large \(t\) it has absolute value
greater than one. Any of its prime divisors divides a nonzero value
of \(f\) but does not divide \(M\), a contradiction. Discarding the
finitely many primes dividing \(p!D\operatorname{disc}(f)\) leaves
infinitely many suitable \(\ell\).

Consequently, for each \(p\), infinitely many primes \(\ell>p\)
support the same ERK upper bound as the real algebraic construction,
simultaneously over all \(\mathbf Z/\ell^k\), \(k\ge1\).
Combining this with the uniform Lean-certified lower bound, the
minimum over all admissible prime fields (or, for any fixed \(k\), over
the prime-power rings of exponent \(k\)) has sharp leading stage
coefficient \(\sqrt{2}/3\) as \(p\to\infty\), for ERK and DIRK.
This does not assert sharpness over a prescribed sequence of primes,
over all primes \(\ell>p\), or over the rationals. The argument also
gives the sharp upper over any algebraically closed field of
characteristic zero. The specialization argument is written, not a
new Lean certificate of the full upper construction.
