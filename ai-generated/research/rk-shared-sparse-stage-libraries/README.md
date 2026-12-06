# Shared-stage libraries for row-sparse Runge–Kutta profile spans

Status: mathematical proof independently reviewed; exact finite-field replay accompanies the proof. No Lean compilation. This is a stage-construction improvement for the unrestricted-stage row-support existence theorems, not a new minimum-stage lower bound. The bound is over fields; the paid-ring existence proof has a finite shared construction as well but no rank-size claim.

Let \(K\) be a field, \(k\ge0\) a strict-predecessor bound, and fix one tableau class: explicit (diagonal zero), common prescribed diagonal \(\gamma\) (zero allowed), or arbitrary varying diagonal. A feasible stage profile through grade \(g\) is the column
\[
              v_i=(\Phi_t(A)_i)_{|t|-1\le g}
\]
for a physical stage of some finite lower triangular tableau in this class with at most \(k\) strict predecessor nonzeros in each row. Output weights play no role. Let
\[
                  V_g\coloneqq\operatorname{span}_K
                       \{\text{all feasible profiles through grade }g\},
                 \qquad r_g=\dim_K V_g .
\tag{1}
\]
All profiles use the usual finite list of rooted trees, so \(r_g\) is finite.

**Theorem.** There exists one finite tableau matrix in the same class, with exactly \(r_g\) stages, whose actual stage profiles through grade \(g\) form a basis of \(V_g\). It can be built by appending rows in increasing grade budget, never duplicating predecessor blocks. Consequently any list of elementary weights in \(V_g\) is realized on this **same** matrix by a suitable output vector. The class's common diagonal and strict row support bound are preserved. The number \(r_g\) is minimal for a single library that spans every feasible profile, not necessarily for realizing any one order or output vector.

## 1. The key multilinear row map

At a new stage, fix its diagonal \(\gamma_0\) and \(k\) strict-entry coefficients \(a_1,\ldots,a_k\), allowing zeros and padding missing predecessors. Its Butcher weight at a tree with root children \(u\) is given recursively by
\[
             \Phi_t^{\rm new}
               =\prod_{u\text{ at root}}
                  \left(\gamma_0\Phi_u^{\rm new}
                            +\sum_{\alpha=1}^k a_\alpha
                                              \Phi_u^{(\alpha)}\right),
\tag{2}
\]
where \(\Phi_u^{(\alpha)}\) is the predecessor profile in slot \(\alpha\). The self-stage child has lower grade, so this is an ordinary finite tree recursion.

Fully expand the self terms in (2). For a tree through grade \(g>0\), every product of predecessor weights in any one slot then has total grade at most \(g-1\). For a root child of grade \(d\), either the predecessor term has grade \(d\), or its recursive self expansion uses predecessor grades no larger than \(d\). Sum over the positive number of root children to get the bound. Rooted sum replaces a product of weights in a predecessor slot by the weight of a single tree with that total grade. If a slot is absent in a term, insert its constant leaf weight \(1\) instead; this holds on every actual profile. Thus every component can be written as a sum of terms with exactly one coordinate from each slot (possibly the leaf coordinate) and a scalar factor depending on the fixed row coefficients.

Consequently (2) defines on actual predecessor profiles a map that is the restriction of a **multilinear map** on the full lower-profile coordinate spaces:
\[
 T_{a,\gamma_0}:
       \left(K^{\mathcal T_{g-1}}\right)^k
                    \longrightarrow K^{\mathcal T_g}.
\tag{3}
\]
The point is that it is multilinear in the *full lower-grade tree profile* of each predecessor, not in its individual independent tree factors. For \(k=0\), it is simply a constant vector for the chosen diagonal. The inserted leaf coordinate is essential: it makes the constant parts compatible with linear combinations of actual profiles.

This statement holds also over arbitrary commutative rings with modules in place of vector spaces, since it uses only finite expansion, rooted-sum multiplication and the leaf identity.

## 2. Causal library basis over a field

The only grade-zero profile is the constant leaf one. Take one stage with its allowed diagonal; its profile spans \(V_0\).

Inductively suppose we have already built a single tableau with \(r_{g-1}\) actual stages whose profiles through grade \(g-1\) are a basis of \(V_{g-1}\). Consider its profiles through the larger grade \(g\); they are still linearly independent, because projection onto the lower grades takes them to that basis.

Take any feasible profile through grade \(g\) from any tableau in the fixed class. Its strict predecessor profiles through grade \(g-1\) belong to \(V_{g-1}\), hence each is a linear combination of the existing library's actual stage profiles. Fix that row's allowed diagonal and its strict coefficients. Apply the multilinear map (3) to these linear combinations and expand one slot at a time. The desired new profile is now a linear combination of profiles obtained by using **only actual stages of the already constructed library** in each predecessor slot, with the same row coefficients and diagonal.

Every term of this combination is feasible as one appended new row. If several slots select the same stage, aggregate their coefficients on that column; this cannot increase the strict support. Its predecessors are all in the earlier library. Thus the set of all possible such appended rows, together with the existing stage columns, spans \(V_g\). Select exactly enough of these candidate rows to extend the existing independent grade-\(g\) columns to a basis of \(V_g\), namely \(r_g-r_{g-1}\) additional rows. Append them, using only the **old** library as their inputs. All earlier stage profiles are unaffected by appending later rows, and these selected profiles are exactly their candidate vectors. We obtain \(r_g\) stages with the required basis. This proves the induction.

The elementary weights from an output vector \(\mathbf b\) are exactly the linear combination \(\sum_i b_i v_i\); varying that vector on this fixed matrix realizes every target in \(V_g\). A matrix with fewer than \(r_g\) stages cannot span \(V_g\) because it has fewer columns. No such argument bounds the number of stages needed for just one special target.

This is a *shared* library: a later row may reuse an earlier stage many times across different rows. A column-use or fixed-bandwidth restriction is not preserved by this construction in general.

## 3. Finite search and the paid-ring version

In a paid field, one can make the candidate search finite. For each ordered tuple of \(k\) existing stage indices, the candidate profile is a polynomial of degree at most \(g\) in its strict row coefficients and, for the varying-diagonal class, its new diagonal. Each tree edge contributes one row coefficient; expanding self recursion obeys the same total degree bound. If the integers through \(g\) are units, evaluations on the integer grid \(\{0,\ldots,g\}\) in these parameters span all of their evaluations by the unit Vandermonde interpolation theorem. Thus one can enumerate these grid rows, accept a row exactly when its new full profile increases rank, and build the library basis by ordinary exact elimination. For characteristic-zero fields the candidates can all use such integer coefficients (and the prescribed \(\gamma\), if fixed). Exact linear systems supply the output weights afterward. In particular, over an ordered field all selected strict entries can be nonnegative, and the grid for a varying diagonal is nonnegative as well. In the strict common-diagonal case the usual positive \(\gamma\) at the row ceiling preserves nonnegativity. Thus the shared library realizes the earlier sharp row ceilings with a nonnegative matrix \(A\), although its output weights \(\mathbf b\) may need signs.

Over the universal ring \(S=\mathbb Z[1/p!]\), the same multilinear span induction works without a rank-basis selection. Start with one stage and append a finite generating list of candidate rows at each grade \(g\le p\), for example every tuple of predecessor indices and every integer-grid row. The preceding Vandermonde argument and module expansion show that the actual stage columns then span all feasible profiles at that grade over \(S\). This uses shared predecessors rather than disjoint unfolding. If \(s_{g-1}\) is the old library size, a loose finite bound is
\[
       s_g\le s_{g-1}+s_{g-1}^{\,k}(g+1)^{k+\nu},
\]
where \(\nu=1\) for varying diagonals and zero for fixed diagonals, and \(s_0=1\). All entries are in \(S\), and specialization preserves the represented elementary weights. We do **not** claim that the number of rows over a general ring is the rank of their module, or that a basis of a submodule may always be selected from its given stage generators.

## 4. Consequences for sparse order and embedded outputs

The preceding sparse-row existence theorems establish that the ordinary order targets are elements of \(V_g\) with the appropriate budget. Over any paid field, the library basis therefore realizes each target with
\[
                 s\le r_g\le|\mathcal T_g|
\tag{4}
\]
stages. At the respective sharp row ceilings, take \(g=p-1\), so this upper bound is simply the number of rooted trees through the requested order, with no extra factor from unfolding every predecessor subgraph. For an exact order below its ceiling, one may use \(g=p\) and the earlier prescribed failed-next-moment target (where available); for order at least \(p\), \(g=p-1\) suffices. This is an existence bound, not a claim of numerically useful tableaux or competitive unrestricted stage numbers.

For example, the full-profile band-two injection through grade eight gives \(r_8=486\) for two-predecessor ERK, hence a shared-library stage upper bound 486 at its maximum order nine. The fixed-diagonal two-predecessor profiles through grade nine have exactly the three universal determinant identities from the narrow-band proof and no others: those identities hold on all such row-sparse tableaux, while the narrower banded profiles already have that exact kernel. Thus \(r_9=1205-3=1202\) under the paid units and fixed diagonal, giving that field stage upper bound for strict SDIRK of order ten.

The fixed library can also support many output formulas on the same stage computations (embedded outputs). Over a paid field:
- For explicit row bound \(k\) and maximum order \(D=(k+1)^2\), the reference moment theorem gives arbitrary moment targets through grade \(D-1\). On the library at that grade, choose the usual exact moments for each desired order \(p\le D\) and zero higher moments. For \(p<D\) the next bush fails, and for \(p=D\) the ceiling is exact. Thus the same sparse matrix admits output weights of every exact order from one to \(D\).
- For varying-diagonal row bound \(k\), the same argument uses grade \(E-1\), \(E=(k+1)(k+2)\), and gives every exact order through \(E\).
- For strict common diagonal at its maximum \(D+1\), choose \(\gamma=1/(D+1)\) and the library at grade \(D\). The boundary condition on reference moment lists is \(v_D=D\gamma v_{D-1}\). It admits the order-\((D+1)\) target and every exact-order \(p<D\) target with zero higher moments. For \(k\ge1\), order \(D\) can also be made exact without changing the matrix: the grade-\(D\) profile span has strictly greater dimension than its projection through grade \(D-1\). Otherwise every degree-\(D\) tree coordinate, in particular the bush \(c^D\), would be a linear combination of lower tree coordinates on every feasible stage. On the second stage of a two-stage common-diagonal tableau with one arbitrary strict entry \(a\), the bush is \((\gamma+a)^D\), a polynomial of degree \(D\), whereas every lower coordinate has degree at most \(D-1\) in \(a\). This is impossible over the paid field (its cardinality is greater than \(D\), or it is infinite). Hence a nonzero element in the kernel of the lower-grade projection exists. Add it to the order-\((D+1)\) target: the lower weights are unchanged, but some grade-\(D\) weight differs, giving exact order \(D\). Thus for \(k\ge1\) all orders through \(D+1\) are available at that same common diagonal on the shared matrix. For \(k=0\) this embedded-order statement is excepted: a constant diagonal \(1/2\) with no predecessors has only the single midpoint profile, so consistency forces order two and cannot give exact first order.

These embedded outputs are an algebraic existence statement with arbitrary signed weights, not a proposed practical adaptive method or a claim of good stability/error estimation. They explain a useful separation: stage-profile generation depends on the row structure, while all ordinary output order choices are subsequent linear systems on the same stage library.


## 5. Nonnegative matrices with strictly ordered stage clocks

The nonnegative integer grid in §3 can be replaced by grids restricted to arbitrary open intervals of the clock \(c_i=(A\mathbf 1)_i\). More precisely, over an ordered field suppose \(k\ge1\), fix a positive upper clock bound \(B\), and in the common-diagonal case assume \(0\le\gamma<B\). In every one of the classes the library can be selected with nonnegative \(A\), strictly increasing stage clocks and all clocks below \(B\). In the varying-diagonal class all diagonals may even be positive. If \(B\) and the prescribed common diagonal are rational, the stage entries can be rational.

For the first explicit stage take clock zero; for the first common-diagonal stage take clock \(\gamma\); for the varying-diagonal class choose any diagonal strictly between zero and \(B\). As before, its leaf profile spans grade zero.

At each later rank-selection step prescribe an open interval for the new clock, lying strictly above the preceding clock and below \(B\). There is room for arbitrarily many such steps, and the procedure selects only finitely many. For each fixed tuple of predecessor indices, choose a box of strictly positive row coefficients whose sum, plus the diagonal, lies in that interval. For a prescribed diagonal this is possible because the interval lies above the initial clock \(\gamma\); for the varying-diagonal class include the diagonal as one of the positive coordinates of the box. Repetition of a predecessor index simply adds its slot coefficients and does not change their total sum.

Each positive-coordinate box contains a Cartesian grid with \(g+1\) distinct points in each coordinate. The grid Vandermonde is invertible over the field, so evaluation of the degree-\(\le g\) candidate polynomial on this grid spans all its unrestricted evaluations. Consequently the collection of candidate rows with the newly prescribed clock interval spans exactly the same extension space as the unrestricted collection. Some such row therefore increases rank whenever the current columns do not yet span \(V_g\). Select it, prescribe a still later interval, and repeat until the grade's rank is reached, keeping every predecessor index in the old library as in §2. Rational intervals and grids can be used when the earlier parameters are rational. This proves the claim.

If the fixed class has \(k=0\), all common-diagonal or explicit profiles are equal, so the one-stage library needs no clock-order assertion; the varying-diagonal case uses only the interval grid in its diagonal parameter. In particular with \(B=1\) (and with the positive common diagonal \(1/p<1\) at a strict row ceiling), the earlier ordinary-order existence results hold on a library whose nonzero clock sequence stays strictly inside the single-step time interval. The output weights remain unrestricted in sign.

## 6. Exact replay and independent review

The companion program `verify.js` uses exact modular arithmetic in \(\mathbb F_{101}\), enumerates rooted trees through the next order, and builds each library using only stages from strictly earlier grade budgets. A deterministic pseudorandom stream proposes integer-grid rows; every accepted row has a checked rank-increasing pivot. The exact counts from the earlier polynomial span theorems give stopping ranks. An independent direct tree-by-tree evaluation of the selected stage rows verifies all stored profiles. The program solves for the embedded output weights, then checks every order condition through the desired order and at least one failed condition at the next order for each output. For the boundary strict output of order \(D\), it explicitly constructs the lower-grade kernel perturbation of §4.

The checked maximum-order libraries are summarized below. Sizes are the full profile ranks over this paid field. They are not minimum-stage claims for the particular single output.

| Class | Strict row cap | Maximum order | Stage library size |
|---|---:|---:|---:|
| ERK | 0 | 1 | 1 |
| ERK | 1 | 4 | 8 |
| strict SDIRK | 1 | 5 | 16 |
| DIRK | 1 | 6 | 37 |
| ERK | 2 | 9 | 486 |
| strict SDIRK | 2 | 10 | 1202 |

Every row's clock-grid coefficients are nonnegative integer representatives (fixed diagonals represent \(1/p\)). The modular construction itself has no order relation, so its numerical representatives are not a positivity experiment. The proof in §5 applies separately over ordered fields.

The exact replay verifies the six libraries and all 35 embedded outputs, including the entire 10-output library with 1202 stages. Independent mathematical review checked the multilinear row substitution and grade budgets, exact basis extension, ring grid generation, the example rank identities, and all embedded-order conclusions. This is a mathematical proof with exact arithmetic replays, not a claim of native Lean verification.
