# Two shared arguments for RK stage bounds

Several apparently different stage bounds have the same two parts. The first controls where a new defect can appear in the physical stage order. The second counts directions that the order conditions can separate through linear functionals. The hypotheses for applying either part still have to come from the tableau.

## 1. Where a defect first becomes visible

Let \(E_j\) be the span of Butcher weight vectors for trees with at most \(j+1\) vertices, and \(F_j\) the span of differences of equal-order normalized weight vectors. Here a normalized weight vector is \(t!\boldsymbol\Phi_t(A)\). For a lower-triangular tableau, set
\[
 K\coloneqq CA-AC-A^2 .
 \tag{1}
\]
The scalar models for \(C\) and \(A\) are multiplication by \(x\) and integration from zero. Writing \(J\) for that integration operator, the scalar identity is \(xJf-J(xf)-J^2f=0\). Thus \(K\) sends \(E_j\) into \(F_{j+2}\) under the required order conditions. The [Lean proof](lean/RKCert/ReviewedNative/NonsingularDIRKStageFloor.lean) uses differences of equal-order trees and the units forced by the order conditions, rather than formalizing polynomial integration. The [triangular matrix proof](lean/RKCert/ReviewedNative/ChangeCoefficients.lean) is shared by the existing field pivot and the local row-kernel calculation.

Suppose \(\mathbf v\) is zero before physical stage \(i\). Lower triangularity gives \((K\mathbf v)_r=0\) for \(r<i\), and cancellation of the diagonal of \(CA-AC\) gives
\[
                  (K\mathbf v)_i=-a_{ii}^2 v_i .
 \tag{2}
\]
If evaluation at \(i\) on the relevant defect space is determined by evaluation on the earlier rows, the left-hand side vanishes. Over a field, a nonzero \(v_i\) then forces \(a_{ii}=0\). Over a commutative ring the conclusion is the product identity \(a_{ii}^2v_i=0\); one cannot in general cancel a nonzero element. Conversely, a unit diagonal entry makes a first nonzero component survive. When every diagonal entry of a prefix is a unit, the restriction of \(K\) to that prefix is invertible.

- The [hard DIRK14 proof](research/dirk14-m6-coprime-hard-two-intervening/README.md) constructs two different inputs and uses the same earlier-row evaluations to force a zero diagonal. In the [reverse visible-core argument](research/dirk14-width-twenty-marked-full-eleven-m5-m6-one-reverse-core-live-visible-anchored/README.md), the defect space already vanishes at the target row, so no five-clock interpolation is required.
- The [strict SDIRK10 prefix argument](research/sdirk-ten-fifteen-singleton-row-ten/README.md) uses the converse: the nonzero diagonal lets \(K\) embed older weight-vector directions into later defects on the prefix.
- In ERK the diagonal of \(K\) is zero. The same calculation at the *next* row gives \((K\mathbf v)_{i+1}=(c_{i+1}-c_i)a_{i+1,i}v_i\), since the first subdiagonal of \(A^2\) is zero. A [fixed ERK12 chart](research/erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-raw-seven-mixed-inlet/README.md) uses this entry to force a zero coupling between distinct clocks. An independent [eight-read rank argument](research/erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-reverse-late-double/PREFIX-CUT.md) now gives the required defect injectivity from the genuine grade-four through grade-six spaces. It does not require a fitted terminal marker.

Only the prefix implication is shared. The constructions of \(\mathbf v\) and the evaluations that determine the target entry remain specific to each proof.

The same chronology also limits pairings between the two kernels of
a triangular matrix. If lower triangular operators have zero diagonal
wherever the matrix does, nonzero right and left kernel subspaces that
are separated by the resulting family of pairings have total dimension
at most the nullity of that matrix. The proof selects one cut, then
uses a right vector supported from the cut and a left vector supported
through it. The [DIRK14 application](research/DIRK-LINEAR-WORD-BOUND.md#triangular-support-bounds-paid-pairings-in-the-terminal-one-c2-chart)
pays the nonzero pairings separately, by positivity of a scalar moment.
The [proper grade-five contact theorem](research/DIRK14-NO-PROPER-FIVE-FIVE-CONTACT.md)
instead uses the codimension of the pairing: two opposite descendants
annihilate the supported forward descendants, forcing their scalar span
to contain a fixed Jacobi polynomial. This gives a field-level obstruction
without imposing positivity or a specific clock count.
The [shared finite pairing](research/DIRK-MATCHED-FINITE-BANK.md) shows that
single-primitive tests span every paid primitive-word test at a fixed
shift. It also identifies the limit of this argument: the same scalar
conditions admit proper grade-five/grade-six contacts, without providing
a numerical tableau.
The [actual support staircase](research/DIRK-PROPER-MATCHED-GRADE-STAIRCASE.md)
applies that calculation to the physical stage order. At successive proper
matched sites of grades four through six, the forward grades increase and
the reflected grades decrease, so at most two such sites can occur.

The same first-nonzero-coordinate argument also separates the kernel and
range of a product of an invertible lower-triangular matrix inverse and a
diagonal matrix. This lets a proof identify the part of a stage-profile
image supported on the nonzero diagonal coordinates. The
[triangular-diagonal lemma](lean/RKCert/ReviewedNative/TriangularDiagonal.lean)
formalizes this over a field, without any RK hypotheses.

An [adjoint reflection theorem](research/RK-ROOTED-REFLECTION-FROM-NUMERICAL-FILTRATIONS.md)
gives a way to reuse ordinary rooted-tree conditions in the reverse
direction. It suffices to prove equality of the numerical rooted and
reflected word spans only through grade `floor((p - 1)/2)`, together
with the stated adjoint alignment and unit assumptions. Low-grade
moments identify the models; above that grade, the order budget
allows at most one high-grade factor, so adjoint pairing handles it
without matching high-grade spans or models. This is a written
result, not yet a Lean theorem.

## 2. How many clock directions linear tests distinguish

A [relative rank-nullity lemma](lean/RKCert/ReviewedNative/SubspaceRankDebit.lean)
counts two contributions in a common finite-dimensional space: one
subspace is invisible to a restriction map, while the other supplies a
visible rank. The [SDIRK10 outsider argument](research/SDIRK10-FIVE-GAUSS-KERNEL-RANK.md#the-outside-pulse-and-the-rank-debit)
uses a nodal polynomial for the invisible contribution and the quadratic
stage defect for the visible one. Lean checks the coordinate algebra with
the two rooted inclusions as hypotheses.

The [endpoint quadrature count](lean/RKCert/ReviewedNative/EndpointQuadratureCount.lean)
formalizes another form of this idea: exact unit moments through degree
\(p-1\) require at least \(\lfloor p/2\rfloor\) distinct nonunit abscissae
with nonzero pooled weights. A nonzero individual weight at the unit
abscissa adds a distinct weighted site even when that abscissa's pooled
weight cancels. The theorem holds over ordered fields, without sign or
node-location assumptions. Its [import audit](lean/AuditEndpointQuadratureCount.lean)
passed on Lean/Mathlib 4.34.1 and 4.36.0. This is the scalar counting
step of the ERK12 argument, not a formalization of the whole case.

Let \(P_d\) be the polynomials of degree at most \(d\) over a field, let \(a\ne0\), and choose one endpoint of \([0,a]\). Evaluation at that endpoint together with the \(r\) moments against \(1,x,\ldots,x^{r-1}\) has rank \(\min(d+1,r+1)\). Use formal integration and assume the integers through \(d+r\) are units if \(r>0\); for \(r=0\) only evaluation is used.

Scale to \([0,1]\), reflecting if the chosen endpoint is \(a\). Reflection changes the moment rows by an invertible triangular matrix. A polynomial with zero endpoint value then has the form \(yh(y)\), with \(\deg h\le d-1\). The first \(n=\min(d,r)\) moment rows on the first \(n\) coefficients of \(h\) form the Cauchy matrix \((1/(i+j+2))_{0\le i,j<n}\). Its determinant is a unit under the stated hypotheses. This proves the rank; the kernel is exactly the polynomials with zero endpoint value and all \(r\) moments zero. Over commutative rings with the same units this still gives a split injection on the selected directions, without asserting field dimensions.

In an RK argument, let \(\sigma\) evaluate clock polynomials on the actual stages, and suppose the linear tests agree with the scalar tests and kill the defect space \(F\). Then \(\sigma^{-1}(F)\) is contained in the scalar kernel. Over a field,
\[
 \dim(F+\sigma(P_d))-\dim F
   =d+1-\dim \sigma^{-1}(F)\ \ge\ \min(d+1,r+1).
 \tag{3}
\]
If equality holds, \(\sigma^{-1}(F)\) is the whole scalar kernel. There is no need to assume that \(\sigma\) is injective.

- The [square ERK separator](lean/RKCert/ReviewedNative/GradedSeparation.lean) and the [rectangular ERK separator](lean/RKCert/ReviewedNative/Chronological/GradedStep.lean) share one proof using the zero stage and a Cauchy matrix at \(d=r=q\). For defects through grade \(j\), the two order budgets are \(2q\le p\) and \(j+q\le p\); the square case sets \(j=q\).
- In the [strict SDIRK10 proof](research/sdirk-ten-fifteen-singleton-row-ten/README.md), a clean receiver gives exact evaluation through grade five, which is more than vanishing quadratic defect. Its first two primitive evaluations on cubics are the integrals against \(1\) and \(a-x\), up to nonzero scale. The saturated six-stage prefix attains equality in (3) for \(d=3,r=2\). The one-dimensional scalar kernel is spanned by \((x-a)(x^2-\tfrac45 ax+\tfrac1{10}a^2)\). Hence the evaluated cubic lies in the restricted defect space directly, without first choosing a global vector in the restriction kernel.

### Paired-clock dimensions and an invisible plateau

When opposite reads have zero total at a clock with one balancing
live site, the live read is minus the sum of the dead reads. The
full zero-total opposite block restricts isomorphically to the dead
block; the pairing of these full spaces is therefore perfect. On a block of dead dimension
\(n_x\), mutually annihilating test spaces of dimensions \(u_x,v_x\)
cost \(u_x+v_x\le n_x\). An actual \(f\notin B\) gives a nonzero
evaluation on the opposite annihilator of a blockwise test span \(B\).
If \((C-\theta)f\in B\), this evaluation is an eigenfunctional,
so its kernel has codimension one and is clock-invariant.

For adjacent spaces \(S\subset T\) and a clock-equivariant readout
\(R\), rank-nullity says the gain in dimension is the sum of the
observed gain and the gain inside \(\ker R\). If the observed gain
spends the whole step and \(CS\subseteq T\), then
\(S\cap\ker R=T\cap\ker R\) is invariant. The [DIRK14 cubic
counts](research/DIRK14-SEVEN-SHARED-BOTH-SIX.md#support-counts-from-the-uniform-cubic-ingress)
pay the zero totals, local tests and clock advances separately;
the no-invariant-enlargement guard is a separate causal argument.

Together these arguments separate two jobs: use order conditions to obtain actual linear tests and defect identities, then use stage chronology and rank to turn those identities into constraints. They do not by themselves classify possible tableaux. In particular, the clean-receiver hypothesis, the weighted reversal when it is used, and the construction of new tableaux are separate problems.

The [direct-caller replay receipt](PROOF-CORE-REPLAY.json) records the shared separator and triangular helper checks on Lean 4.34.1 and 4.36.0. No earlier theorem statement changed.

## Delete a matched stage at a pure pivot

Suppose a lower-triangular tableau has ordinary rooted order at least \(p\). A stage \(k\) can be removed if, for some grade \(1\le d\le p-1\), two facts hold:

1. On \(E_{d-1}\), stage \(k\) has the same evaluation as a stage \(i<k\).
2. Some \(\mathbf v\in F_d\) vanishes strictly before \(k\) and has \(v_k\) a unit.

Any number of distinct stages meeting these conditions can be removed simultaneously. The smaller tableau retains order at least \(p\) and the original diagonal entries at every retained stage. This applies to ERK, DIRK and strict SDIRK over any nonzero commutative unital ring; no positivity or field rank is needed.

**Make the copies without losing order information.** Normalize \(v_k=1\) and set
\[
 r_k^{\mathsf T}\coloneqq\mathbf e_k^{\mathsf T}-\mathbf e_i^{\mathsf T},
 \qquad S_k\coloneqq I-\mathbf v r_k^{\mathsf T}.
 \tag{4}
\]
The map \(S_k\) changes no read before \(k\), makes the two reads equal, and fixes every vector that already satisfies the equality. On \(E_j\) its change lies in \(F_j\): it is zero if \(j<d\), and otherwise \(\mathbf v\in F_d\subseteq F_j\). Apply these maps in increasing order of the deleted indices to obtain \(S\). Later maps preserve the earlier equalities, so \(S\) projects onto the space satisfying them all. Every application preserves \(E_j\) and changes a vector there only by an element of \(F_j\).

**Build the smaller tableau.** Let \(P\) restrict to the retained indices and let \(R\) restore the copies, recursively following the earlier index until it is retained. Then \(PR=I\) and \(RPS=S\). Define
\[
 A'\coloneqq PSAR,\qquad \mathbf b'^{\mathsf T}\coloneqq\mathbf b^{\mathsf T}\!R .
 \tag{5}
\]
All maps use only current or earlier indices, so \(A'\) is lower triangular. At a retained index the diagonal contribution can only come from that same index in each factor, and both reconstruction factors have coefficient one there. Thus \(A'\) keeps each retained diagonal.

For every tree \(t\) of grade \(j\le p-1\), its new weight vector, restored by \(R\), differs from the original by an element of \(F_j\). The leaf is unchanged because \(R\) preserves \(\mathbf1\). For extension, \(RA'=SAR\), and \(A F_j\subseteq F_{j+1}\). For a rooted sum, \(R\) preserves entrywise products exactly, and \(F_g\odot E_h\subseteq F_{g+h}\) at the grades used. These two inclusions hold because extending or joining equal-size normalized trees introduces the same factorial multiplier on each side; the tall-tree condition makes \(p!\) a unit. Thus the two operations prove the claim by induction. The output \(\mathbf b^{\mathsf T}\) kills \(F_j\), so \(\mathbf b'^{\mathsf T}\) gives the original elementary weights through order \(p\).

For a single deletion, the exact advance discrepancy is
\[
 T\coloneqq PS_k,\qquad A'T-TA=-(TA\mathbf v)r_k^{\mathsf T}.
 \tag{6}
\]
It factors through one scalar and vanishes when the removed line is \(A\)-invariant. When it does not vanish, the graded argument above, not exact intertwining, supplies full ordinary order. In particular \(q\) such stages cost \(q\) beyond the minimum stage count in the same class over the same ring. This extends the [pure coordinate deletion](research/ERK11-SHARP-PREFIX-PURE-TAIL.md#zero-coefficients-causal-pure-coordinate-deletion-and-scope) to nonliteral pure directions with matching stage profiles; a general linear prediction is not used in place of a copy here.

**A sharp rational example.** The five-stage ERK tableau
\[
 A\coloneqq\begin{pmatrix}
 0&0&0&0&0\\
 1/3&0&0&0&0\\
 -1/3&1&0&0&0\\
 2/3&-1&1&0&0\\
 0&1&1&-1&0
 \end{pmatrix},\qquad
 \mathbf b^{\mathsf T}\coloneqq\tfrac18(1,3,2,1,1).
 \tag{7}
\]
has order four. Stages three and four agree through grade two, but not through grade three. With
\[
 \mathbf d\coloneqq A\mathbf c-\tfrac12\mathbf c^{\odot2},
 \qquad
 \mathbf h\coloneqq A\mathbf c^{\odot2}-\tfrac13\mathbf c^{\odot3},
 \tag{8}
\]
the grade-three pure vector \(\tfrac32[(C-I)\mathbf d+3\mathbf h]=\mathbf e_4-\mathbf e_5\) starts at stage four. All five weights are nonzero, so no literal coordinate vector is pure at a paid grade. The corrected deletion yields the classical four-stage 3/8 rule, whereas using \(PAR\) in place of \(PSAR\) gives \(1/18\) instead of \(1/12\) on the order-four condition for \(\mathbf b^{\mathsf T}\!A\mathbf c^{\odot2}\). Thus the conditional five-stage floor is attained, and the correction is necessary in this example. The [exact rational replay](research/graded-pair-cut.py) checks all eight order conditions and both reductions. This is a written theorem, not a Lean certificate or a new unrestricted bound.

## Rank gain across an invariant intermediate

Let \(F\subseteq U\subseteq H\) be finite-dimensional subspaces and
\(M\) a linear operator with \(MF\subseteq H\). The new directions
in \((H+MU)/H\) are the image of \(U/F\) under \(M\), so their
dimension is at most \(\dim U-\dim F\). If independent linear tests
force at least \(r\) new directions in \((H+MU)/U\), then
\(\dim H-\dim F\ge r\). Neither inclusion needs to be strict.

In explicit RK, the tests arise by comparing actual stage advances
with scalar primitives on the first clock blocks at which the constant
vector cannot be matched by \(U\). Invariance under the diagonal
clock matrix lets us match the earlier blocks separately. Strict
triangularity preserves the matched prefix after applying \(A\);
the unmatched blocks impose distinct zeros on the primitive in
addition to its prescribed derivative zeros. Counting multiplicities
proves the rank gain. The
[existing Lean proof](research/erk-native-clock-intermediate-gain/ERKNativeClockIntermediateGain.lean)
separates the relative image estimate from the RK hypotheses that
supply the tests. Both declarations replay on Lean 4.34.1 and
4.36.0 and use only the standard Mathlib axioms. The new
chart applications below are written deductions from the shared
argument, not separate Lean certificates.

The same estimate underlies the
[forward grade-six obstruction](research/erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
and the
[backward grade-six obstruction](research/erk12-eighteen-invariant-backward-lagged-exit/README.md#1-lagged-invariant-rank-inequality).
At grade four it
[eliminates the ERK12 two-head quartic-rank-three case](research/erk12-nineteen-minimal-sixth-r3-joint-block/README.md#9-two-low-forward-exits)
without looking at the backward spaces at all.

For the forward explicit case the debit is \(f_n-f_{n-1}\ge\lfloor n/2\rfloor\)
when \(F_{n-1}\subseteq V\subseteq F_n\), \(CV\subseteq V\), and the order
is at least \(n+1\). Indeed chronological projection \(\pi\) along \(V\)
gives a strict comparison and sends scalar primitive errors of grade
at most \(n\) into \(\pi(F_n+AV)\). This space has dimension at most
\(f_n-f_{n-1}\) by the preceding relative image estimate.
At least \(\lfloor n/2\rfloor\) distinct nonzero clocks have nonzero
pooled weights: otherwise the quadrature of \(x\) times their squared
nodal polynomial would vanish, although its integral is positive.
Their clock indicators cannot lie in \(V\) because \(bV=0\).
List the first \(\lfloor n/2\rfloor\) distinct nonzero labels with
nonzero projected constant read as \(a_1,a_2,\ldots\), in stage order.
At marker \(i\) use the primitive \(x^2\prod_{\ell<i}(x-a_\ell)^2\).
It and its derivative vanish at all previous supported clock labels.
Strictness therefore gives a primitive error first nonzero at marker
\(i\). These errors give the required independent directions.

### The invariant two-head application

Suppose a real ERK method of order at least seven has a clock-invariant
three-dimensional space \(U\), with
\[
 F_5=U\oplus\operatorname{span}\{w,Cw\},\qquad \dim F_6\le7.
\]
Then \(F_3\subseteq U\), \(f_3=2\), and \(F_4=U\oplus\mathbb Rw\),
hence \(f_4=4\).

The quadratic pure is nonzero at the first nonzero clock.
If \(f_3=1\), then \(F_2=F_3\) is invariant under \(C\),
contradicting the grade-three debit. If \(C^2w\) were in \(F_5\),
then \(F_5\) would be invariant, and the grade-six debit would force
\(f_6-f_5\ge3\). Therefore \(C^2w\notin F_5\).
Since \(CF_4\subseteq F_5\), this gives \(F_4\subseteq U+\mathbb Rw\).
In turn \(CF_3\subseteq F_4\) forces \(F_3\subseteq U\): a nonzero
\(w\)-coefficient in a grade-three column would contribute a
\(Cw\)-coefficient outside \(F_4\).
If \(f_3=3\), then \(F_3=U\), and the grade-four debit would force
\(f_4\ge5\), impossible. Thus \(f_3=2\).
If \(f_4\le3\), either \(F_3\) is invariant or
\(F_3+CF_3\subseteq F_4\cap U\) forces \(F_4=U\).
In both cases the grade-four debit forces \(f_4-f_3\ge2\).

The grade-three containment and two low-rank assumptions become redundant in the
[living-origin](research/erk12-nineteen-aligned-earlier-localized-reconstruction/TWO-HEAD-LIVING-ORIGIN.md)
and [eleven-anchored-raw](research/erk12-nineteen-aligned-earlier-localized-reconstruction/ELEVEN-ANCHORED-RAW.md)
closures. Their alignment, localization and raw/living hypotheses
do not follow from this lemma.
Two neighboring configurations use the same separation of actual and
polynomial primitive rows. A [length-three head](research/ERK12-THREE-LONG-HEAD-THIN-FOURTH.md)
with the thinnest fourth space forces a literal early repeat and a two-clock
core. A [four-dimensional invariant core](research/ERK12-FOUR-CORE-HERMITE-GATE.md)
instead forces the fourth visible receiver to satisfy a shared Hermite
identity. Both are necessary conditions, not whole-chart exclusions.

## The same primitive obstruction forward and backward

A [single four-clock lemma](research/erk12-nineteen-minimal-sixth-r3-joint-block/README.md#the-four-clock-primitive-lemma)
covers two originally separate ERK12 arguments. A chronological
projection clears a clock-invariant space. If the remaining
primitive errors have one vector factor, with affine multipliers
at one grade and quadratic multipliers at the next, their
evaluations at the first three new clocks force a polynomial
with an additional zero at the fourth. Counting root
multiplicities gives the contradiction, including repeated
clocks and rows unseen by the scalar evaluation.

The forward proof uses anchored inputs. Reversing the
comparison gives the same lemma with one fewer factor of
\(X\) in the inputs. The backward application still needs
a separate argument that a scored zero in reflected
coordinates does not enter first. In the first-surplus chart
this uses the actual terminal marker, not the degree-330
clock pencil or a fitted head.

The [native prefix construction](lean/RKCert/NodalHermiteRank.lean)
now shares the same Hermite lift for strict and
diagonal-retaining matrices. The difference is whether a
row needs its inputs matched strictly before it or through
the row itself. The two degree budgets and all prior strict
and inclusive theorem statements are preserved. The focused
strict, legacy DIRK, and native DIRK replays passed on Lean
4.34.1 and 4.36.0.

### A primitive commutator rules out a numerical invariant three-plane

The [quadratic reverse-head argument](research/erk12-nineteen-minimal-sixth-r3-joint-block/README.md#a-fourth-nonzero-clock-forces-an-earlier-zero-score-row)
turns a low-dimensional discrepancy into the exact identity
\(YT\mathbf u-TY\mathbf u=T^2\mathbf u\) on one constructed input.
The first nonzero entry and triangularity locate a possible exceptional
row before the fourth distinct clock. The localization into
\((c_i,h_i)\) classes then controls whether such a row can occur.
For the real nineteen-stage \((f_5,f_6)=(5,6)\) chart this excludes an
invariant three-plane in \(\operatorname{Ann}(E_8)\) without a clock
pencil elimination or a determinant replay. It does not close the
unrestricted order-12 bound.

### Complementary ranks across a clean stage

The [central SDIRK10 split](research/sdirk-ten-fifteen-half-clock/README.md)
pairs the earliest forward and backward pivots through the diagonal
weight and defect form. The complementary grades leave exactly three
primitive tests across the clean stage. This identifies the cross-cut
part of triangular feasibility without testing every cross-cut entry;
the tests within each half remain necessary. An [exact real relaxed fixture](research/sdirk-ten-fifteen-relaxed-half-clock/README.md) passes the cross-cut tests but fails the actual second-row relation in every ordering.

### One exact verification for all rooted order conditions

The [graded-span verifier](research/erk-signed-reverse/AUGMENTED-SPANS.md) uses
the normalized Butcher-product identity already present in the Lean
sufficient-flags proof. Adding one coordinate makes the conditions at
each order a homogeneous linear equation. Basis pairs generate the
next exact span, so the verifier checks all conditions without listing
the trees or fitting them to a proposed polynomial model. It replaces
enumeration for the projected order-16 tableaux; older replays remain
available for independent checks.

The [native augmented certificate](lean/audit/augmented-order/README.md)
proves the bilinear recurrence, sufficiency on generator pairs, and the
exact order criterion after a coefficient map. A small Lean fixture
uses the same integer tableau data to prove order at least three
modulo 25 and to disprove it modulo 125. The same integer-packet
proof now certifies the archived [ERK11](lean/audit/augmented-order/erk11/README.md),
[ERK13](lean/audit/augmented-order/erk13/README.md),
[ERK14](lean/audit/augmented-order/erk14/README.md) and
[ERK15](lean/audit/augmented-order/erk15/README.md) literals,
including exactness after coefficient change, on both Lean pins.
Their generator reproduces checked modules without storing them
or duplicating the source tableau. Other high-order Python tableaux
do not inherit Lean certification.

## Transporting coefficient hypotheses

The [shared residue-field transfer](lean/RKCert/ReviewedNative/ChangeCoefficients.lean) chooses one field image and passes its coefficient map to the proof. Strict triangularity, common-diagonal equalities, stiff accuracy, and unit diagonals can be transported explicitly. A bare nonzero ring coefficient need not remain nonzero; results requiring it keep a separate argument. The [one-gap replay](research/erk-shared-residual-stage-lower/native/one-gap/field-transfer/README.md) uses this shared transfer without importing the specialized ERKUniform module.

### A single clean-receiver argument

In the [exactly-two DIRK14 chart](research/dirk14-m6-coprime-hard-exactly-two-moments/README.md#2-recover-the-quartic-from-three-clean-moments), the input \(\mathbf v\) has grade four. Once the zero diagonals and tap have been proved, \(A\mathbf v\) vanishes before the clean receiver \(r\). Apply (2) to \(A\mathbf v\): \(KA\mathbf v\) belongs to \(F_7\), which vanishes at \(r\), and the receiver diagonal is nonzero. Thus \(A\mathbf v\) vanishes through \(r\). Lower triangularity gives the same for \(A^2\mathbf v\) and \(A^3\mathbf v\). The actual clean evaluation of these three vectors gives the three scalar moments directly, without the mixed test on \(C\mathbf v\).

The DIRK quartic and the [ERK terminal cardinal](research/erk12-nine-row-rank-five-eight-terminal-cardinal/README.md#1-determine-the-actual-terminal-model-from-paid-tests) use the same scalar reconstruction. After rescaling the interval to \([0,1]\), the model has the form \(tg(t)\), with \(\deg g\le d-1\). Both proofs annihilate its integrals against all polynomials of degree at most \(d-2\), with weight \(1\) for DIRK and \(1-t\) for the terminal ERK test. For the lower coefficients of \(g\), the first system is a square Cauchy system. In the second, the weighted equations say that the ordinary moments are consecutive and equal. Subtracting every moment from the first reduces this again to a shifted square Cauchy system. The order conditions pay for the divisions in both cases. Thus the leading coefficient fixes the model in each chart; positivity is not needed for this scalar step. The physical tests that earn the moment equations are different, and the chart conclusions still have their original scope.

### A clean-slot budget from polynomial fitting

For strict ERK of ordinary order at least twelve over any
characteristic-zero field, the [three-cut erasure theorem](research/erk12-three-erasure-cubic-rank/README.md)
gives a different kind of budget: a nonzero polynomial of degree at
most three disagrees with every \(F_3\) column at four or more literal
positions outside the removable endpoint blocks. It needs no terminal
marker and allows repeated clocks and zero weights. The proof puts
the earlier clock factors on the donor and later factors on the
weighted recipient, so strictness gives a zero pairing across \(A\);
order conditions identify it with a scalar Hankel moment test.


Take a real strict nineteen-stage tableau of ordinary order twelve
with a living terminal at clock one. For \(g=2\) or \(3\), suppose
\(v\in F_g\) and \(0\ne\varphi\in P_g\). Partition the living
positions into fitted slots with \(v_i=\varphi(c_i)\) and clean
slots with \(v_i=0\), including the terminal in the clean part.
The clean quadrature integrates \(\varphi Q\) for every
\(Q\in P_{11-g}\): subtract the true pure read \(b(Q(c)\odot v)=0\)
from ordinary quadrature. Put \(k=6-g\). The test \(Q=\varphi H^2\)
excludes fewer than \(k\) effective clean nodes, where \(H\)
is their monic hull. With exactly \(k\) nodes, an endpoint
\(e\in\{0,1\}\) is impossible by \(Q=\varphi(X)(X-e)H_{k-1}(X)^2\)
of degree at most \(11-g\): its integral has strict sign but
its numerical read vanishes. Thus the terminal requires at
least \(k+1\) living clean slots.

Suppose there are \(12+g\) fitted slots. All nineteen stages
are living, with exactly \(k+1\) clean slots. If the literal
origin is clean, these are distinct effective nodes including
both endpoints: \(k\) effective nodes would exclude both endpoints
and leave only \(k-1\) other slots. The clean hull times \(P_4\)
is paid (\(k+5=11-g\)). It makes \(\varphi\) times its \(k-1\)
inner factors orthogonal to \(P_4\) for \(X(1-X)\,dX\). This
product is nonzero and has degree at most five, so its monic
form is \(D_5/132\), where
\[
 D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1.
\]
The five weighted moments vanish by integrating the monomials.
In particular \(\deg\varphi=g\). The roots, including the inner
clean clocks, are integral over \(\mathbb Z_{(5)}\) and are units
in the resulting integral algebra, since the leading and
constant coefficients of \(D_5\) are units at 5.

If one of the first \(4-g\) nonzero clean receivers \(t\) in
physical order has literal axis in \(E_6\), choose a monic mark
\(M\) of degree \(4-g\) vanishing at 0 and all earlier clean
clocks. The true grade-four input \(M(c)(\varphi(c)-v)\) is
zero on every strict predecessor of \(t\). The grade-six axis
paired with \(F_5\) makes the grade-five read at \(t\) exact
because its ordinary weight is nonzero. Its primitive
\(\int_0^t M(X)\varphi(X)\,dX\) must therefore vanish.
Normalize \(\varphi\) to be monic in this scalar equation.
The integrand is monic quartic over the finite integral algebra
of the fixed roots. Multiplying its zero primitive by 5 and
reducing in any residue field above 5 leaves \(t^5\ne0\).
This excludes the fitted-slot equality under precisely the
clean origin and actual receiver conditions, without reducing
the tableau itself modulo 5.

### A positive Green pairing measures actual support

For ordinary order \(p\ge2d+4\) over an ordered field,
take any space \(\mathcal D\subset E_d\) of actual profiles
with scalar model rank \(r\). Write \(Y=I-C\).
Then \(L(u,v)=b[(Yu)\odot A(Cv)]\) has rank \(r\) on
\(\mathcal D\), with both kernels equal to its zero-model
subspace. Indeed the grades are \(d+1,d+2\), so with
models \(f,g\) the actual product is
\[
 L(u,v)=\int_0^1(1-x) f(x)\int_0^x s g(s)\,ds\,dx.
\]
Let \(W_g(x)=(1-x)\int_0^x sg(s)\,ds+
x\int_x^1(1-s)g(s)\,ds\). It has zero endpoint values and
\(W_g''=-g\). Formal integration by parts gives
\(L(u,v)+L(v,u)=\int_0^1 W_f'W_g'\). This is positive
definite on the model space: the ordinary polynomial
square Gram has positive rational \(LDL^t\) pivots, hence
is positive over any ordered field. A one-sided null
read can be tested against itself, proving the rank claim.

In particular, if \(I\) is the actual support of
\(C\mathcal D\) and \(O\) the actual support of
\(\operatorname{diag}(b)Y\mathcal D\), then
\(L(u,v)=(\operatorname{diag}(b)Yu)_O^t A_{O,I}(Cv)_I\).
Thus the measured block has rank at least \(r\). Strict
chronology and zero ordinary weights may be used directly
in this block; there is no positivity premise on \(b\).

### A reverse primitive for a weighted row

For ordinary rooted order \(p\) over a commutative unital ring,
write \(b\) as a row and \(Y=I-C\). Suppose a row \(\rho\) and
a polynomial \(u\) of degree at most \(d\) satisfy
\((\rho-bu(Y))E_{p-1-d}=0\). For \(\deg Q\le k\),
\[
   \big(\rho Q(Y)A-bJ[Qu](Y)\big)E_j=0
   \qquad (j+d+k+2\le p).                         \tag{R}
\]
Indeed \(Q(Y)AE_j\subseteq E_{j+k+1}\), so we may replace
\(\rho\) by \(bu(Y)\). For each monomial \(X^n\) of \(Qu\)
we need \(((n+1)bY^nA-bY^{n+1})E_j=0\), since \(j+n+2\le p\).
This is [`reflectedStageRow_treeSpace`](lean/RKCert/ReviewedNative/ReflectedMoments.lean).
The tall tree makes \(p!\), hence every \(n+1\) here, a unit.
The monomial identity is formalized; (R) is a written consequence.

In particular take \(\rho_i=b_i g_i\) if
\(\mathbf g-\varphi(\mathbf c)\in F_d\) and \(u(X)=\varphi(1-X)\)
has degree at most \(d\). The premise follows by multiplying
each normalized difference by a tree column (rooted sum);
the two resulting terms have equal elementary weights after scaling.
For a strictly lower triangular \(A\), if \(\mathbf e_i\in E_j\)
and \(\rho_l Q(1-c_l)=0\) for all \(l>i\), (R) gives
\(b_iJ[Qu](1-c_i)=0\). This uses only the support of the row.
A zero \(b_l\) need not remove input coordinate \(l\) from
\(\rho Q(Y)A\).

### A terminal pairing fixes a two-clock Lobatto lift

Assume real order \(2m\), \(m\ge2\), a zero first row, and a
unit axis \(T=e_s\) with \(c_s=1,\ b_s
e0\). If \(P\) has support at one clock \(a\ne1\),
\(bP\ne0\), and kills the terminal-zero part of \(\operatorname{Ann}(E_{m-1})\),
then \(P,T\in E_m\). The unique lift \(Q=P+\lambda T\in E_{m-1}\) has model
\[
 p(X)=(1-a)\lambda\,\frac{XD_{m-1}(X)}{X-a},
 \qquad D_{m-1}\in P_{m-1},\quad D_{m-1}(1)=1,\quad D_{m-1}\perp P_{m-2}\text{ for }X(1-X)\,dX .
\]
Thus \(a\) is zero or a proper Lobatto root and
\(XD_{m-1}(c)-T\in(C-aI)F_{m-1}\).

The annihilator condition gives a lift, with nonzero model since
\(b(I-C)Q=(1-a)bP\). Since \(a p(0)=a Q_1=0\), \(r=(X-a)p/X\) is a polynomial.
The paid \((1-X)(X-a)P_{m-2}\) tests give \(r=\kappa D_{m-1}\).
If \(\lambda=0\), testing \(P\) against \((X-a)r\) gives
\(0=\int_0^1 Xr^2>0\). This also excludes \(T\in E_{m-1}\), which would allow \(\lambda=0\).
The actual mark \((C-aI)Q=(1-a)\lambda T\) puts \(P,T\) in \(E_m\).
The \(T\odot F_{m-1}\) pairing gives \(p(1)=\lambda\), fixing \(\kappa\);
subtracting the marked scalar model gives the asserted pure difference.
The paid \(P\odot F_{m-1}\) pairing gives \(p(a)bP=b(P^{\odot2})\).

For the [marked DIRK14 weighted clean axes](research/dirk14-width-twenty-marked-c2-lobatto-clean-axis-support/README.md#1-genuine-lifted-axes-and-their-exact-scalar-profiles),
take \(P=e_i\). If \(c_i=1\), the \((1-X)p\) test makes the lift pure;
terminal-zero \(F_6\) would then force \(\lambda=0\), contrary to \(b_i\ne0\).
Otherwise \(p(c_i)=1\), giving the proper Lobatto cardinal or \(D_6\)
at the literal origin; a later zero-clock row has first read zero and
cannot carry the latter. The fixed Lobatto rule integrates \(XD_6\) and
\(p\), so \(b_s,b_i\) are its weights. Keep the zero-weight Gram argument and the
paid \(v_i\odot F_7\) test transferring terminal-zero \(F_7\) to row \(i\)
before the
[physical primitive veto](research/dirk14-width-twenty-marked-c2-lobatto-clean-axis-support/README.md#2-physical-chronology-permits-at-most-one-proper-weighted-clean-lift).

For the [DIRK14 canceled-cardinal lift](research/dirk14-m6-one-two-live-bw-formal-canceled-cardinal-lifts/README.md#2-true-grade-six-and-its-exact-head-polynomial),
the one-clock \(Z_t\) kills the terminal-zero rows by its genuine \(q\) test,
and \(b(Z_t^{\odot2})=bZ_t=\beta_t\) by the local signed calculation.
Taking \(P=Z_t\) therefore gives \(p(t)=1\), the same grade-six cardinal
and terminal correction, without the positive-space projection. The
\(q\)-test for the head polynomial and the
[physical support-overlap veto](research/dirk14-m6-one-two-live-bw-formal-canceled-cardinal-lifts/README.md#3-a-causal-consequence-for-two-proper-roots)
are unchanged.

### How much rooted data can determine an entire series?

For complete rooted data, [minimal realization](research/canonical-rk-realization/PROOF.md) uses the stage algebra generated from the all-ones vector by extension and rooted sum. [The sharp finite cutoff](research/canonical-rk-realization/SHARP-EQUIVALENCE-HORIZON.md) applies the same two operations with a paid grade. One step splits stage classes by an actual weight vector; if the dimension increases by \(k\), all the new class indicators can be found at grade at most \(k(g+1)\) from grade \(g\). Explicit tableaux built by divided differences attain the resulting bound for detecting a nonzero raw rooted series. The full-series question is different from a classical order bound, and its exact detection cutoff still grows exponentially. A [positive-output same-matrix example](research/canonical-rk-realization/POLYNOMIAL-BLIND-SPOT.md) gives identical steps on every time-dependent quadratic-in-state field, yet a cubic field and a tree of order thirteen distinguish the two seven-stage methods.

For a fixed polynomial degree in the state, the
[restricted profile space](research/canonical-rk-realization/POLYNOMIAL-QUOTIENT.md)
uses only the products allowed by that degree. It yields a smaller
actual tableau by retaining independent stage coordinates, not just
merging duplicates. The same argument identifies when quadratic tests
already determine the whole rooted series: for a pair with invertible
stage matrices, or for two explicit tableaux with every entry of the
first subdiagonal nonzero. Over rings with unit first subdiagonals,
the same argument gives a sharp cutoff: for widths \(m\ge n\),
quadratic tree weights through \(\max(m,2n-1)\) determine equality
of the full series. This is a comparison of two tableaux, not an
order certificate for a single tableau.

### Counting forward and backward in the same tableau

The [complementary kernel argument](research/DIRK-COMPLEMENTARY-ZERO-COUNT.md)
pairs forward and backward increments at complementary grades. A support cut
makes both rank losses draw from a single budget of zero diagonal sites.
One primitive clears the possible contact at the cut. Two Cauchy matrices
then separate the scalar models at a broader range of grades on both parities. This is a conditional field bound with a
residue-field transfer, not a change to the unrestricted DIRK bound.

The [balanced rank argument](research/DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends) applies the same compression to the forward weight vectors and the backward linear functionals. The polynomial pairing is the integral of the forward model against the reflected backward model. It makes each backward defect annihilate the forward span at the middle cut, so the two ranks add without counting any auxiliary coordinate.

The [sharper triangular lemma](research/ANCHORED-CHRONOLOGICAL-RANK.md) uses the first dependent coefficient after compression, not an extra independent column. Its primitive and clock errors still land in the same defect space. This simultaneous constraint saves rank at successive cuts, improving the leading lower coefficient for both ERK and DIRK. These proofs are written; the Lean certificates for the older rank estimates are unchanged.

The [sharpened ordinary DIRK bound](research/DIRK-FORWARD-REVERSE-STAGE-BOUND.md) stops the forward count early enough to leave order conditions for independent backward rows. The forward word defects and clock columns occupy a subspace of the full rooted-tree space at the cut; the backward rows annihilate that full space. Their dimensions therefore add. This uses the same backward rank argument as the low-order DIRK bounds and the same forward matrix rank inequality as the asymptotic bound, with the weaker chronology of a lower triangular matrix. The combined estimate is independently reviewed in writing.

The [Lean endpoint consolidation](research/erk-shared-residual-stage-lower/native/one-gap/endpoint-cauchy/README.md) now shares the shifted Cauchy calculation and the coordinate test. All checked legacy signatures and clients are unchanged. The exact one-gap certificate replays on Lean 4.34.1 and 4.36.0 with the single revised source.

The [shared chronological matrix lemmas](research/erk-shared-residual-stage-lower/native/one-gap/weak-chronology/README.md) now cover lower-triangular row compression without an origin row, by reusing the strict factorization after subtracting the diagonal. The adjacent-cut rank jump also uses the same proof for both triangularities; the strict-gap saving remains separate.

### Equality propagates down the same parity

The [shared nonsingular rank argument](lean/RKCert/ReviewedNative/NonsingularDIRKStageFloor.lean) has a two-grade recurrence. If a terminal grade attains the rank lower bound, every earlier grade of the same parity attains its lower bound: any surplus would propagate to the terminal grade. At each such step the paid clock directions and the Volterra image give the exact decomposition. The argument says nothing about the other parity without a separate bound on it.

The heterogeneous nonsingular DIRK proofs and the strict SDIRK proofs now call the same two lemmas instead of reproducing that backwards rank calculation. The [focused replay](research/SHARED-DIRK-PARITY-REPLAY.json) checks the preserved public interfaces on Lean 4.34.1 and 4.36.0. In particular, it does not remove the characteristic-zero assumptions on the separate Legendre arguments.

### A width estimate becomes growth of actual defect spaces

The [Lean DIRK grade step](lean/RKCert/ReviewedNative/Chronological/DIRKWindowStep.lean) uses the shared weak matrix bound on the full rooted-tree defect spaces. Paid clock tests separate the polynomial columns from the old defect space, and normalization and row restriction keep both multiplication and primitive residuals in the same space. The weak width threshold then forces the new space to grow. The strict and weak arguments use the same matrix identities; only the final triangular rank tests differ.

The weak grade step now separates the rank argument from its order conditions. It takes two adjacent defect spaces, the grade maps, and a separated clock window. The original full-order client and the new order-six word-only tests use the same proof. The [dual-version provider replay](research/DIRK-WINDOW-PROVIDER-REPLAY.json) verifies both old 871 and 874 audits unchanged as well as the new typed tests. This replay checks the provider in isolation.

The [dual-version replay](research/DIRK-GRADE-STEP-REPLAY.json) covers the new field-valued step, the tracked and projected stage certificates, and the existing parity clients. It does not yet certify the final DIRK layer sum or the 871-stage inequality.

### The ordinary DIRK layer count is now native

The [Lean stage-count theorem](lean/RKCert/ReviewedNative/DIRKWindowStageBound.lean) combines the paid weak grade step with the existing reverse rank theorem. It stops the forward count at grade \(p-15\). A nonzero quadratic stage defect gives one extra dimension before counting starts; if the quadratic defect vanishes, the first row is zero and the shifted moment test instead gives one extra independent clock column. The two cases give the same lower bound. Reducing the tableau to a residue field transfers the final inequality to every nonzero commutative unital ring; no nonzero defect is assumed to survive this reduction.

The [typed audit](lean/DIRKWindowStageBoundAudit.lean) gives 40, 41, 44 and 871 stages at orders 29, 30, 31 and 256. The [replay receipt](research/DIRK-WINDOW-STAGE-REPLAY.json) records the exact sources and kernel replays on Lean 4.34.1 and 4.36.0.

The [zero-stage argument](research/DIRK-ZERO-STAGE-ANCHOR.md) raises the order-256 DIRK bound to 874. A zero row allows one more paid moment. If no zero row has been earned, append an isolated stage; a pre-existing quadratic defect pays for that stage before the forward rank count begins. The [Lean theorem with padding](lean/RKCert/ReviewedNative/DIRKAnchoredWindowStageBound.lean) uses the same layer arithmetic at numerical parameter \(p+1\), without assuming order \(p+1\). The old 871-stage certificate remains available.

The [earlier linear word proof](research/DIRK-LINEAR-WORD-BOUND.md#earlier-one-sided-bound-verified-in-lean) gets that same bound from time-dependent linear systems alone. The forward count uses words in the stage matrix and diagonal clock matrix; integration by parts gives the reverse annihilator directly on that same word span. The same pairing recovers the exact real order-11 minimum using only those linear tests for the lower bound. The [native word-only theorem](lean/RKCert/ReviewedNative/DIRKAnchoredWindowStageBound.lean) now proves 874 at order 256 over any nonzero commutative unital ring. The full-order theorem is a specialization rather than a separate proof. The [dual-version audit](research/AC-WORD-DIRK-874-REPLAY.json) checks both old endpoints and the word-only statements.

The [shared anchored separator](lean/RKCert/ReviewedNative/GradedSeparation.lean) now takes quadrature, a zero-coordinate condition, and annihilation by the paid moment functionals. ERK and DIRK use that same Cauchy proof, and share the rank calculation for adding clock columns to a defect space. The [focused replay](research/SHARED-ANCHORED-CLOCK-REPLAY.json) preserves the public interfaces and both ordinary DIRK endpoint audits on Lean 4.34.1 and 4.36.0. This provides the shared separation argument, not the complete word-only bounds.

The [word-only zero-row separator](lean/RKCert/ReviewedNative/ACWordSeparation.lean) is now native. Its denominator-cleared input is restricted to clock and primitive words, not full order. It derives the paid quadrature and moment probes and calls the shared Cauchy lemma. The [typed replay](research/AC-WORD-SEPARATION-REPLAY.json) verifies an arbitrary zero row and polynomial degree one beyond the defect grade on both pinned compilers.

The [reflected moment identity](lean/RKCert/ReviewedNative/ACWordReflectedMoments.lean) now shares the same ordinary-moment argument between the full-order and word-only proofs. The word-only version works over a commutative ring at the exact order budget with no triangularity assumption. The [replay receipt](research/AC-WORD-REFLECTED-REPLAY.json) checks both pins, unchanged legacy statements, and the previously published six-stage SDIRK witness against the new dependency.

The [same reverse recurrence](lean/RKCert/ReviewedNative/ACWordReverseFlag.lean) now annihilates either the full tree span or the word span, with the same order budget. Only the column grade maps and the paid seed identities change. The [replay](research/AC-WORD-REVERSE-CUT-REPLAY.json) checks the exact order-eleven cutoff on both pinned compilers, without assuming triangularity. This is the annihilation statement, not the rank count.

The [word-only DIRK reverse rank budget](lean/RKCert/ReviewedNative/ACWordReverseRank.lean) now counts the annihilating rows using the same two-seed proof as full order. It retains the actual initial reverse rank. At order eleven the forward word span, the initial reverse rank, and three further directions fit within the stage space. The [dual-pin replay](research/AC-WORD-REVERSE-RANK-REPLAY.json) verifies this inequality without a full-order premise; the forward count and terminal case are separate.

The [word-only forward rank](lean/RKCert/ReviewedNative/ACWordSeparation.lean) applies the shared two-seed argument to the word defects. Multiplying by the stage matrix cancels only the source tree order; the clock map and seed memberships need no order payment. The [typed replay](research/AC-WORD-FORWARD-RANK-REPLAY.json) checks growth at order five and grade five, retaining the actual initial defect rank and not assuming any order-six conditions.

The [word-only midpoint and endpoint lemmas](lean/RKCert/ReviewedNative/ACWordMidpointMoments.lean) share the old Cauchy arguments. One separates clocks from word defects without assuming a zero row. The other excludes the terminal coordinate from the clock-plus-defect sum, not from the whole word span. Both [exact order-eleven tests](research/AC-WORD-MIDPOINT-REPLAY.json) passed on the two pinned Lean versions.

The [native word-only DIRK theorem](lean/RKCert/ReviewedNative/ACWordDIRKUniform.lean) combines these pieces over any nonzero commutative unital ring. The forward and reverse ranks already give the uniform floor unless both initial defect spaces vanish. In that case, the terminal coordinate contributes the last dimension: the Cauchy moments separate it from the forward space, and the reverse rows vanish there. The bound is \(p+\lfloor(p-1)/2\rfloor-3\) for \(p\ge5\), giving 13 stages at order eleven from linear tests alone. The [dual-version replay](research/AC-WORD-DIRK-UNIFORM-REPLAY.json) records the exact theorem and typed checks.

The [native word-only window step](lean/RKCert/ReviewedNative/ACWordDIRKWindowStep.lean) uses the shared weak-window rank argument: a physical zero row pays one fewer clock moment, and the input consists solely of word conditions. The same module preserves the word conditions under isolated zero-stage padding. The [replay](research/AC-WORD-DIRK-WINDOW-STEP-REPLAY.json) checks the step, padding, and midpoint inclusion on both Lean versions while preserving the uniform theorem. The word-only 874-stage proof calls this same window step.

The [same linear word span for ERK](research/DIRK-LINEAR-WORD-BOUND.md#strict-triangularity-gives-the-erk-bound) recovers the uniform explicit stage floor. Strict triangularity reduces the forward and reverse rank arguments from two seed defects to one. The [weighted five-stage proof](lower-bounds/erk-weighted-five-stage-barrier.md#linear-test-problems-suffice) gets the simpler \(p+1\) floor directly from those same tests.

For [strict SDIRK at order nine](research/DIRK-LINEAR-WORD-BOUND.md#invertible-diagonals-give-the-sharp-order-nine-sdirk-bound), the same linear tests force the sharp 13-stage lower bound. The shared commutator is now invertible, so its image carries the entire preceding word span into the next defect space.

The [six-stage strict SDIRK example](research/sdirk6-linear-order-witness/README.md) identifies a limit of the linear-test framework: it suffices for linear order six, whereas ordinary order six requires seven stages. The missing order-five equation is genuinely nonlinear. The [Lean witness](lean/RKCert/ReviewedNative/SDIRK6ACWordWitness.lean) reuses the six-coordinate arithmetic checker and separates arithmetic from real root existence.

At order eight the [ERK quadratic test argument](research/ERK8-QUADRATIC-TEST-BOUND.md) shows that ten stages would force the quadratic defects to coincide with the linear word defects. The five missing cubic equations then follow from the quadratic tests. This recovers the sharp eleven-stage minimum without testing any cubic-in-state ODE.

The [one-quadratic-tree ERK proof](research/ERK-ONE-QUADRATIC-SEED-BOUND.md) recovers the entire paid grade-five bound from the linear words and extensions of a single square tree. The only product of defects needed in that proof is the square of the quadratic stage defect. Chronological restriction preserves that square, and the reverse count uses the same linear functionals as the full proof. At ordinary order ten this gives the all-ring lower bound of fourteen, not the full real lower bound of fifteen.

The [order-nine quadratic proof](research/ERK9-QUADRATIC-TEST-BOUND.md) adds one ingredient: a remaining cubic residual would force a nine-dimensional invariant word space. Retaining independent stage coordinates in chronological order gives a smaller explicit tableau with the same linear word weights, contradicting the word-only stage floor. Thus quadratic tests through order nine already give the thirteen-stage lower bound over ordered fields.

The [order-seven strict SDIRK proof](research/SDIRK7-QUADRATIC-TEST-BOUND.md) recovers the only cubic equation from quadratic testing. The invertible commutator produces a split eight-column basis, so the squared stage column can be read with the quadratic conditions even over rings with unit diagonal entries.

The [eight-stage SDIRK7 example](research/sdirk7-linear-order-witness/README.md) attains the linear-test minimum at order seven. It fails the quadratic order-five fork. Thus the nine-stage bound genuinely requires more than linear tests, both at order six and at order seven.

The [ten-stage strict SDIRK8 witness](research/sdirk8-linear-order-witness/README.md) attains the minimum on linear tests, with positive common diagonal and increasing abscissae. The [native word-only commutator proof](lean/RKCert/ReviewedNative/NonsingularACWordStageFloor.lean) gives ten stages already on those tests (and thirteen at order nine). It also works over nonzero commutative rings with unit stage diagonals. An exact degree-28 algebraic tableau attains the bound and fails the order-five quadratic fork. The [reflected certificate](research/sdirk8-packed-seed-proof/WORD-ORDER-REPLAY.md) now proves the real affine minimum in Lean using the six-generator pairing. The same overlay proves ordinary order four using a separate modular nonvanishing certificate for the fifth-order fork.

The [word-to-rooted order-four theorem](lean/RKCert/ReviewedNative/ACWordOrderFourCore.lean) is independent of the stage class and holds over any commutative semiring. Eight of the nine binary tree expressions through order four are word trees; swapping two children in the remaining expression preserves the factorial and Butcher weight vector. The [dual-version audit](research/AC-WORD-ORDER-FOUR-REPLAY.json) checks the implication without any tableau-specific numerical replay. The standalone proof now imports the [word-order predicate](lean/RKCert/ReviewedNative/ACWordOrder.lean) without the rank machinery. Its isolated check loads six first-party modules including the audit, instead of twenty. Lean 4.34.1 and 4.36.0 both replay the standalone proof in the kernel. On both versions the [original import path](lean/RKCert/ReviewedNative/ACWordOrderFour.lean) still gives byte-identical typed audit output, including the quadrature lemmas. The historical replay remains pinned to the original revision.

The [rational residue checker](lean/RKCert/ReviewedNative/RationalListResidue.lean) reuses the integer polynomial reduction. It clears denominators per operation and checks a supplied inverse by multiplication, so one checked product can provide several reciprocals. The [degree-28 fixture](lean/RationalListResidueDegree28Fixture.lean) uses the SDIRK8 selector polynomial and [passes both Lean versions](research/RATIONAL-LIST-RESIDUE-REPLAY.json). It checks the arithmetic, not the full tableau.

The [order-eight strict SDIRK proof](research/SDIRK8-SINGLE-QUADRATIC-TEST-BOUND.md) uses the same split-basis decoder twice. At ten stages, testing systems with only one quadratic component forces full order eight. It recovers the five cubic trees and the one tree with two quadratic vertices; the last recovery uses a linear identity on the word span, checked by just the zeroth and third clock moments.

The [limit of the matrix window argument](research/RK-DISPLACEMENT-WINDOW-LIMITS.md) is sharp for cut ranks and the displacement rank alone, even with cyclic nilpotence. The sharp example fails the primitive residual budget. In a genuine band the two residuals already constrain the number of nonzero retained diagonals; the sharper triangular lemma uses that shared structure and the next coefficient. The counterexample to using only the cut ranks and displacement still applies.

## Order-preserving causal rank-one perturbations

A rank-one change can preserve every rooted order condition while making a direction invisible to the output. This gives a support restriction whenever the order and width force the backward word span to be full.

**Theorem.** Let \(A,\mathbf b\) have order at least \(p\) over a commutative ring. The order conditions make \(p!\) a unit. Let \(E_j\) be the span of its original Butcher weight vectors of stage grade at most \(j\), with stage grade \(|t|-1\). Suppose \(1\le j\le p-1\), \(0\ne\mathbf v\in E_j\), \(C\mathbf v=\lambda\mathbf v\), \(\mathbf b^\top\mathbf v=0\), and a row \(\boldsymbol r^\top\) annihilates \(E_{j-1}\) with \(\boldsymbol r^\top\mathbf v=1\). For any scalar \(a\), define
\begin{equation}
 \mathbf d\coloneqq(A-aI)\mathbf v,\qquad
 A'\coloneqq A-\mathbf d\boldsymbol r^\top .
\end{equation}
Then \(A'\) has the same clocks, and \(A',\mathbf b\) still has order at least \(p\). Moreover \(A'\mathbf v=a\mathbf v\). If the correction is lower triangular, it preserves lower triangularity; if it is strictly lower triangular, it also preserves the original diagonal.

The [nonreduced audit](lean/AuditRootedCausalRefundNonreduced.lean) checks a nonzero RK4 edit over \(\mathbb Z/25\mathbb Z\). The causal prefix consequence below still assumes a field.

**Proof.** First show that the original output annihilates every one-hole context on \(\mathbf d\) whose additional cost is at most \(p-j-2\). A context is built by applying \(A\) or multiplying entrywise by original Butcher weight vectors; the cost counts one per application of \(A\) and adds the stage grades of the side vectors. Choose any representation of \(\mathbf v\) by trees through grade \(j\), and let \(P\) be its scalar model. Transpose the scalar operations in a context \(\mathcal T\) of cost \(k\) against the test polynomial \(1\): multiplication transposes unchanged and the lower primitive transposes to \(q\mapsto\int_x^1 q(t)\,dt\). This gives a polynomial \(Q\) of degree at most \(k\), with
\[
 \mathbf b^\top\mathcal T(\mathbf v)
 = \int_0^1 P(x)Q(x)\,dx
 = \mathbf b^\top Q(C)\mathbf v
 \qquad (j+k\le p-1).
\]
The first equality uses order on the filled context; the second uses order on the products with the bushy-tree weight vectors. Both use the same linear combination of original trees, so no uniqueness of the scalar model is needed. The transpose identities are monomial identities with denominators at most \(p\) in the stated grade range. These are units by the original order; the native proof clears them before cancellation. Inserting \(\mathbf d\) instead of \(\mathbf v\) adds one inner advance in the first summand and subtracts \(a\) times the old context. The corresponding polynomial still evaluates to zero on \(\mathbf v\) after weighting, since \(C\mathbf v=\lambda\mathbf v\) and \(\mathbf b^\top\mathbf v=0\).

Next show that every change in a weight vector of grade \(g\) is a linear combination of these contexts on \(\mathbf d\), with cost at most \(g-j-1\). First, by induction the edited vectors of grade \(g\) still belong to the original \(E_g\). Products add grades. When \(A'\) acts on an edited child \(\mathbf u'\in E_{g-1}\), its correction vanishes for \(g-1<j\); otherwise \(\mathbf d\in E_{j+1}\subseteq E_g\). In particular \(A'\mathbf1=A\mathbf1\).

Now induct on the difference of the new and old weight vectors. In a product, telescope the difference, taking one changed factor at a time. Every possibly edited side factor can be expanded in original weight vectors by the first induction. For a single advance use
\[
 A'\mathbf u'-A\mathbf u=A(\mathbf u'-\mathbf u)-\mathbf d(\boldsymbol r^\top\mathbf u').
\]
The first term extends an original context; the second inserts \(\mathbf d\) at cost zero, and vanishes if that stage grade is less than \(j+1\). Thus the induction allows both nested changes and changes on multiple branches. The first part annihilates the entire difference through grade \(p-1\), giving the order claim. The two eigenvector identities follow directly. \(\square\)

**Causal consequence.** Suppose the class containing the edited tableau cannot have a nonzero common eigenvector of \(A',C\) killed by \(\mathbf b^\top\), for example because every tableau in that class has full reflected word span. Then \(\mathbf d\ne0\). If \(h\) is its first nonzero coordinate, the restriction of \(\mathbf v\) to the first \(h\) coordinates belongs to the corresponding restriction of \(E_{j-1}\) in the DIRK case. Otherwise a separating row supported there makes the correction lower triangular. In the strictly explicit case the corresponding prefix ends at \(h-1\), so the correction is strictly lower triangular. This conclusion needs fullness for the **edited** class, not just the original tableau. See the [real DIRK14 support application](research/DIRK-EVEN-TIGHT-BORDERS.md#causal-support-of-the-reflected-cubic). The [Lean module](lean/RKCert/ReviewedNative/RootedCausalRefund.lean) certifies order and clock preservation, the eigenvector identity, and the triangularity implications; the [Lean prefix theorem](lean/RKCert/ReviewedNative/RootedCausalPrefix.lean) also certifies the generic support consequence conditional on absence of an invisible mode in the edited class. The specific DIRK14 application still relies on the written full reflected-rank theorem. The [audit](lean/AuditRootedCausalRefund.lean) checks an actual nonzero edit of RK4 over the field of five elements, including a changed diagonal and a changed tall-tree weight vector. Both source modules were checked with Lean 4.34.1 and 4.36.0.


## Refund a strict unit column by paid contexts

For a real strictly explicit ordinary order-twelve tableau with
\(bA=bY\), \(Y=I-C\), let \(L_j\) be the genuine backward rooms
built from \(\ell_i=bY^{i-1}A-bY^i/i\) and right \(A,Y\)-marks.
Here \(L_1=0\) by alignment. Take \(2\le j\le5\), \(0\le k\le3\),
\(r\in L_j\) with \(rE_{9-k}=0\), and a clock-local column \(v\) with
\(Yv=\eta v,\ bYv=0,\ rv=1,\ L_{j-1}v=0\). Put \(D=Av\) and suppose \(Dr\)
is strictly lower triangular. A context on \(D\) is a sequence of
original advances and componentwise products with original rooted
profiles, charging one grade for each advance and the profile's
grade for each product. If \(b\) kills all such contexts of cost at
most \(k\) (including the empty context), then \(A'=A-Dr\) preserves
alignment and order twelve and lowers \(\dim L_5\) by at least one.
At the numerical unit (\(\eta=0\)) there is no condition on \(bv\);
at any other clock the column must be ordinary-neutral (\(bv=0\)).

Indeed \(r\mathbf1=0\) keeps the clocks, and \(bD=bYv=0\) gives
\(bA'=bA\). The unchanged profiles extend through grade \(10-k\)
because \(r\) kills the original inputs through grade \(9-k\).
For a later unary extension use
\(A'f'-Af=A(f'-f)-D(rf')\): each new \(D\)-term first costs at
least \(11-k\ge8\). In a rooted product of grade at most eleven
only one factor can change. Thus every changed profile is a sum of
original contexts on \(D\) with at most \(k\) further grades; the
assumed tests kill all changes in the output.

The primitive seed change is \(-(bY^{i-1}D)r\), and a right
advance of a row \(R\) changes by \(-(RD)r\). As \(bY^iv=0\) for
\(i\ge1\), for \(i<j\) we have \(bY^{i-1}D=\ell_i v=0\); also
\(RD=0\) on \(L_{i-1}\) since
\(L_{i-1}A\subset L_i\) and \(L_{j-1}v=0\). Earlier rooms are
unchanged. From grade \(j\) on these changes lie in the original
\(L_j\), giving \(L'_5\subseteq L_5\) by the graded recursion.
The new seeds kill \(v\) since \(A'v=0\) and \(bY^iv=0\) for \(i\ge1\);
right marks preserve this since \(A'v=0\) and \(Yv=\eta v\).
The old \(r\in L_5\) reads \(v\) nontrivially, so the rank drops.
In real width nineteen an aligned rank-five \(L_5\) is therefore
impossible under these guards by the [rank floor and aligned
minimum-rank exclusion](research/erk12-nineteen-aligned-minimum-small-labels/README.md).

For the default budget \(k=j-2\), genuine \(v\in E_{12-j}\) pays
the guards on the early rooms and contexts. Pairing gives
\(L_{j-1}v=0\). On the scalar model of \(v\), transpose each
original primitive as an upper-end primitive and each product as
multiplication by the side model. The inner \(Av\) makes the last
transposed operation an upper-end primitive. Its test polynomial
\(H\) has \(H(1)=0\), \(\deg H\le k+1=j-1\); both pairings are
paid through grade eleven. The numerical test is
\(bH(C)v=H(1-\eta)bv=0\), using \(H(1)=0\) at unit and \(bv=0\)
elsewhere. The model need not be unique.

Literal \(v=e_p\) needs only that \(r\) be supported through \(p\)
for strictness. In the weaker moment tests, \(k=0\) needs nothing
beyond alignment, and \(k=1\) needs just \(\ell_2v=bYD=0\), since
\(bAD=bYD\) and \(bCD=bD-bYD\). For \(k=2\), \(L_3v=0\) gives
\(bYD=bY^2D=bYAD=0\) using \(\ell_2,\ell_3,\ell_2A\).
With alignment these kill all two-letter \(A,C\) contexts; the
only extra grade-two product is by \(Ac=c^2/2+d\), so one also
needs \((b\odot d)D=0\). An independently stronger annihilation
by \(r\) can lower \(k\), without changing \(j\). For the numerical-unit edit at the default grade budget,
Lean also [certifies strict loss of the actual reflected flag](lean/RKCert/ReviewedNative/RootedClockOneReverseRefund.lean) under the stated selector and strictness hypotheses. The [audit](lean/AuditRootedClockOneReverseRefund.lean) checks an actual changed reverse seed. No width-specific rank floor or broader clock or grade claim is included.

The [Lean rooted refund](lean/RKCert/ReviewedNative/RootedCausalRefund.lean)
also handles the numerical-unit case over a commutative ring. On a genuine
\(v\in E_m\) with \(Cv=v\), all clock probes of \(v\) equal \(bv\), so the
paid primitive transpose kills the probes on \(Av\) without assuming
\(bv=0\). The same graded proof preserves ordinary order and the clocks
for a selector killing \(E_{m-1}\); when \(m+2\le p\) it also gives
\(bA'=bA\). The [audit](lean/AuditRootedClockOneRefund.lean) checks a
strict edit with \(bv\ne0\), changed tall-tree reads on a live stage,
and all of these preservation claims over \(\mathbb Z/25\mathbb Z\).
It does not certify a reflected-rank drop.

## Causal averaging with one grade of pooled rather than pointwise cleanliness

**Claim.** Let an ordinary RK tableau over a field have order \(p=2r+1\) or
\(2r+2\), with \(r\ge2\), and assume every true \(F_{r-1}\) read
vanishes on all live sites. Assume every true \(F_r\) column has
zero \(b\)-pool separately at every numerical live clock; its
individual live reads need not vanish. Assume each live clock has
nonzero scalar weight pool. In the even case also assume
\(b^{\mathsf T}A=b^{\mathsf T}(I-C)\). Then concentrate the weights
at each clock to its latest original living site by a causal
clock-commuting triangular similarity. This preserves ordinary
order \(p\), and the true new \(F_r\) vanishes on the concentrated
live support. It uses no positivity or sparsity hypothesis.

For a live class with scalar weight \(\omega\ne0\), let its new row
of \(T\) be the average with coefficients \(b_i/\omega\) over that
class, keeping all other rows unchanged. The chosen pivot has its
original individual weight nonzero; thus \(T\) is invertible,
\(T\mathbf1=\mathbf1\), and \(TC=CT\).
Set \(A'=TAT^{-1},\ b'^{\mathsf T}=b^{\mathsf T}T^{-1}\).
The actual clock and lower triangularity are preserved. The new
weight at the pivot is \(\omega\), the other weights on that class
are zero, and alignment is preserved when assumed. All true
stage profiles of grade at most \(r-1\) have class-constant
original reads. A true grade-\(r\) profile splits into its scalar
model and a true pure whose \(T\)-read is zero at every pivot.

**The actual rooted products.** A root factor is the advanced profile of a child, of grade equal to the size of that child. Below grade \(2r\), at most one
root factor has grade \(r\) or greater, so each low factor is
constant on the entire averaging class. Induction on the true
rooted profiles therefore gives exactly the \(T\)-transformed
original profile throughout these grades, using conjugacy for
each primitive. In particular the asserted grade-\(r\) purity
passes to the new tableau.

At grade \(2r\), only a product of two grade-\(r\) factors can
differ from its \(T\)-image. The scalar-model terms still
commute with \(T\). For their genuine pure parts \(u,v\in F_r\)
the discrepancy is
\[
                 (Tu)\odot(Tv)-T(u\odot v).
\]
It is supported only at averaging pivots, where the first term
is zero. Pairing with \(b'\) gives \(-b^{\mathsf T}(u\odot v)=0\).
In the even case pairing with \(b'^{\mathsf T}C\) also gives zero,
by the original paid grade-\((2r+1)\) product.

Only the even case uses grade \(2r+1\). If the root is a single
factor of this grade, its advance of the grade-\(2r\) discrepancy
pairs to zero by \(b'^{\mathsf T}A'=b'^{\mathsf T}(I-C)\).
Otherwise every root factor already has its genuine \(T\)-read
by applying \(A'\) to a profile of grade at most \(2r-1\). A
discrepancy needs two high factors: either grades \(r,r\) with
one extra scalar clock factor, or grades \(r,r+1\). In the first
case the paid grade-\((2r+1)\) clock-marked square pairing just
used kills the discrepancy. In the second the same calculation
uses a true pure \(u\in F_r,\ v\in F_{r+1}\); \(Tu\) vanishes
at the pivots, and \(b^{\mathsf T}(u\odot v)=0\) is paid. Thus
every necessary rooted output follows from the original order.

## Preserve the needed diagonals in one field image

The [field-image lemma](lean/RKCert/ReviewedNative/FieldAvoidance.lean)
keeps a prescribed multiplicative set nonzero. For a tableau, it
suffices that the product of all diagonals outside the exceptional
set, times any other coefficient to be retained, is nonnilpotent.
Separate nonnilpotence is weaker: in a product of two fields,
`(1,0)` and `(0,1)` are each nonnilpotent but their product vanishes.

The [reviewed word bound](lean/RKCert/ReviewedNative/ACWordExceptionalDiagonalField.lean)
then applies in that one field image. The [typed audit](lean/audit/complementary-word/AuditACWordExceptionalDiagonalField.lean)
checks at least 51 stages at linear word order 20 with at most one
exception and a nonnilpotent product of the other diagonals. The
single-sided bound gives 46; four complementary pairs raise it to 51
under the same hypotheses. Those diagonals need not be units.
Both Lean 4.34.1 and 4.36.0 passed.

## 3. A dual rank budget for all stumps and all homogeneous defects

The [filtered stump rank theorem](lean/RKCert/ReviewedNative/FilteredStumpRank.lean)
is the dual of the [cyclic tree-column growth theorem](lean/RKCert/NearOrder/AutomaticD.lean).
It uses the same native normalized defect space as the graded-column
arguments. Let \(F_j\) be the span of all differences of normalized Butcher weight
vectors of equal order at most \(j+1\); normalization here uses the forest
factorial \(t!/|t|\). For tableaux satisfying the relevant order conditions
this defines the same space as normalization by \(t!\), since \(|t|\) is a unit.
Let \(W_k\) be the span in the dual stage space of all stump functionals
whose insertion adds at most \(k\) vertices.

**Theorem.** Over any field, if the tableau has order at least \(p\) and
\(j+k+1\le p\), then
\[
    \dim F_j+\dim W_k\le s.
\]
No triangularity, positivity, distinct abscissae, or nonzero output
weights are required. If the output row is cyclic under right
multiplication by \(A\) and \(F_j\ne0\), then the stronger inequality is
\[
    \dim F_j+\dim W_k+(p-j-1-k)\le s.
\]
In particular, \(\dim W_k+p-j-1-k\ge s\) forces \(F_j=0\).
Consequently it forces all simplifying conditions \(C(1),\dots,C(j)\).

**Proof.** For a stump \(S\), equal-order trees \(t,u\) have the same
factorial ratio after insertion:
\[
   (S[t])!\,(u!/|u|)=(S[u])!\,\(t!/|t|\).
\]
This follows by induction on the extension and rooted-sum operations:
an extension multiplies the forest factorial by the order of the
inserted tree, and a rooted sum multiplies both forest factorials by
the same fixed forest factorial. Paying the stump cost makes both
inserted trees order at most \(p\). Their order conditions therefore
force the stump functional to annihilate the normalized difference.
By linearity \(F_j\subseteq W_k^\perp\), proving the first inequality.

For the second, \(W_k\subseteq W_{k+1}\) and extending at the input gives
\(W_k A\subseteq W_{k+1}\). If consecutive spaces are equal, the common
space is invariant under right multiplication by \(A\). It contains
the output row, hence all its iterates; cyclicity forces it to be the
entire dual stage space. Thus the dimension grows by at least one
per unit of additional cost until full. At cost \(p-j-1\), the first
inequality and \(F_j\ne0\) rule out full dimension. Counting every
successive increase proves the second inequality. The zero-defect
conclusion includes all monomial stage defects via the existing
[graded defect lemmas](lean/RKCert/ReviewedNative/GradedDefects.lean).

**Explicit application.** For an explicit \(s\)-stage tableau with
nonzero full-chain elementary weight, nilpotency and the nonzero top
chain imply cyclicity of the output. The reversed-chain pairing is
triangular with the same nonzero full-chain weight along its diagonal.
The first subdiagonal is nonzero by chronological support. Hence
\(2A\mathbf c-\mathbf c^{\odot2}\ne0\) at stage two, and
\[
      \dim W_k\le s-p+k+2\qquad(k+3\le p).
\]
For example, with \(s=p\) the space of stumps of cost at most two
must have dimension at most four (when \(p\ge5\)). This is a
general criterion, not a proof that a fifth independent row is
entailed by every such tableau. It does not change an unrestricted
finite stage interval.

The [audit](lean/AuditFilteredStumpRank.lean) verifies the abstract
pairing, rank budget, cyclic growth, all monomial stage defects, and
the explicit full-chain application on Lean 4.34.1, 4.36.0 and 4.37.1.

### Operator hulls: the noncyclic version

The [common linear-filtration theorem](lean/RKCert/OperatorFiltration.lean)
now supplies both growth arguments, and also applies when neither the
constant vector nor the output is cyclic for the stage matrix.

Let \(V_0\subseteq V_1\subseteq\cdots\) be subspaces of a finite-dimensional
space, and suppose every member of a family of linear operators carries
\(V_j\) into \(V_{j+d}\), where \(d\ge1\) is a common cost bound. Denote
by \(H_j\) the smallest subspace containing \(V_j\) and invariant
under those operators (the span of all finite operator words on \(V_j\)).
Then
\[
 \dim V_{j+nd}\ \ge\ \min\{\dim H_j,\ \dim V_j+n\}.
\]
Indeed, a plateau at adjacent steps of length \(d\) contains the
entire hull of the initial space. Otherwise each step adds at least one
dimension. Taking \(d=1\) and the operators \(A,C\) on columns or their
transposes on rows is the simultaneous two-operator version of the
previous cyclic growth theorem. It is sufficient that the hull is full;
neither operator needs to be individually cyclic. The automatic
\(D(q)\) and homogeneous-defect rank triggers both use this same result.

For stumps, extension costs one vertex, and multiplication by the
weight vector of a fixed tree \(t\) costs \(|t|-1\). Using all such
multiplications with \(|t|\le d+1\), let \(H_k^{(d)}\) denote the
invariant hull of \(W_k\). Together with the paid orthogonality in
Section 3 this gives
\[
 \dim F_j+\min\{\dim H_k^{(d)},\,\dim W_k+n\}\le s,
 \qquad j+k+nd+1\le p.
\]
This inequality remains valid when the hull is proper; it is not
necessary to establish complete observability to use it.

**A sufficient criterion for the full dual hull.** Suppose the weight
vectors of trees with at most \(d+1\) vertices distinguish every pair
of stages, and for every stage at least one functional in \(W_k\) is
nonzero on its coordinate vector. The invariant hull is then the
entire dual space. The proof observes that multipliers preserving the
hull form a unital subalgebra of the coordinate algebra. Because the
specified weights distinguish all stages, the subalgebra separates
coordinates and is the full coordinate algebra by the existing
[split-coordinate theorem](lean/RKCert/ReviewedNative/SplitCoordinateAlgebra.lean).
Consequently the hull is invariant under all coordinate projections.
The support assumption gives one nonzero coordinate functional at each
stage, so the projections span the dual. Nonzero individual output
weights suffice for the support assumption, but are not necessary.

For every explicit tableau of order at least two, the \(C(2)\) residual
\(2A\mathbf c-\mathbf c^{\odot2}\) is nonzero. In fact, if it vanished,
induction on the stage index would force each \(c_i=0\), since each
earlier \(c_j=0\) implies \((A\mathbf c)_i=0\); this contradicts the
order-two condition. Combining with the hull criterion gives
\[
    \dim W_k+n<s \qquad (k+nd+3\le p).
\]
In particular, if the abscissae are distinct and the seed rows cover
every stage, \(d=1\) gives
\(\dim W_k\le s-p+k+2\) without the nonzero full-chain hypothesis
of the earlier explicit application. All statements hold over fields
of any characteristic admitting the indicated order. No unrestricted
finite stage interval changes.

The [coordinate hull proof](lean/RKCert/ReviewedNative/CoordinateStumpHull.lean)
uses only coordinate separation, linear algebra, and the existing
graded stump theorem. The [combined audit](lean/AuditOperatorFiltration.lean)
checks the new generic and RK-specific theorems; the previous
AutomaticD and FilteredStumpRank audit statements are retained.

For a concrete illustration that two-operator cyclicity is genuinely
weaker than single-operator cyclicity, consider the exact rational
order-three four-stage tableau
\[
 A=\begin{pmatrix}0&0&0&0\\1&0&0&0\\0&1&0&0\\2&0&0&0\end{pmatrix},
 \qquad \mathbf b^\mathsf T=(5/12,1/2,1/6,-1/12).
\]
Here \(A^3=0\), and the clocks are \(0,1,1,2\), so neither \(A\)
nor \(C\) individually can generate a four-dimensional cyclic
space. Nevertheless
\(\det(\mathbf1,\mathbf c,C\mathbf c,A\mathbf c)=-2\) and the determinant
of rows \(\mathbf b^\mathsf T,\mathbf b^\mathsf T A,
\mathbf b^\mathsf T C,\mathbf b^\mathsf T C^2\) is \(-5/2592\).
Thus the joint hull is full in both directions. These illustrative
determinants and the four order-three conditions were checked by
exact rational arithmetic, separately from the general Lean theorems.

### Two-sided propagation and saturation

The same operators act on the defect filtration as on the stump filtration.
Write \(F_j\) for the span of differences of equal-order weight vectors
normalized by \(t!/|t|\), up to order \(j+1\), and \(W_k\) for the span
of stump functionals of cost at most \(k\). For a positive integer \(d\)
let \(G_d\) consist of \(A\) and multiplication by all weight vectors
of trees of order at most \(d+1\). Denote their invariant hulls by
\begin{equation}
    U_j^{(d)}\coloneqq\operatorname{span}\{D_m\cdots D_1\mathbf v:
        D_i\in G_d,\ \mathbf v\in F_j\},\qquad
    H_k^{(d)}\coloneqq\operatorname{span}\{D_m^*\cdots D_1^*\ell:
        D_i\in G_d,\ \ell\in W_k\}.
\end{equation}
Empty words are included. The adjoint here is the algebraic dual, not
a choice of inner product. Provided the stated order conditions hold,
extension and rooted sum increase the grade of a normalized defect by
at most \(d\), exactly as they increase the cost of a stump. The
generic rank-growth theorem can therefore be applied in both directions:
\[
 \min\{\dim U_j^{(d)},\dim F_j+n\}
 + \min\{\dim H_k^{(e)},\dim W_k+m\}\le s,
 \qquad j+nd+k+me+1\le p.
\]
For the forward operators assume \(d+1\le p\), ensuring the required
normalizing factors are units; no characteristic-zero assumption is
needed. This is one rank bound from both ends of a pairing rather than
two separate bounds.

**Saturation is stronger than a rank count.** The space generated by
words of length at most \(n\) is the entire hull once
\(n\ge\dim(\text{hull})-\dim(\text{seed})\). Until saturation, the
word space strictly increases at every step. Consequently, for
\(j+nd+k+1\le p\), if either
\[
 \dim U_j^{(d)}-\dim F_j\le n
 \quad\text{or}\quad
 \dim H_k^{(d)}-\dim W_k\le n,
\]
then the **entire two invariant hulls are orthogonal**, even though
the original order conditions only paid for finitely many words.
Indeed, once either hull annihilates the opposite seed, every operator
can be transferred to that invariant hull by duality. Paying for
saturation on both sides is unnecessary.

In particular, if the dual hull is the whole dual and \(F_j\ne0\),
then \(\dim U_j^{(d)}>\dim F_j+n\). For an explicit tableau
every vector in \(U_j^{(d)}\) vanishes at the origin stage:
the first row of \(A\) vanishes and coordinate multiplication
preserves that zero. Hence
\[
                  s\ge\dim F_j+n+2.
\]
With distinct abscissae and joint support of the seed stump rows,
the full dual hull criterion above applies with \(d=1\), giving
\(s\ge\dim F_j+p-j-k+1\) for a nonzero defect seed.
This is conditional and does not change unrestricted stage minima.

The [generic bounded-word lemma](lean/RKCert/OperatorFiltration.lean)
and [paired operator-hull theorem](lean/RKCert/ReviewedNative/PairedOperatorHull.lean)
reuse the existing native graded product and matrix-action lemmas.
[AuditPairedOperatorHull](lean/AuditPairedOperatorHull.lean) checks
the 18 new proof entry points on Lean 4.34.1, 4.36.0 and 4.37.1.

### Graph interpretation of the defect hull

The invariant hull admits an exact combinatorial interpretation when the
weights of trees of order at most \(d+1\) separate every pair of stages.
Draw a directed edge \(i\to l\) whenever \(a_{li}\ne0\).
For any seed subspace \(U\subseteq F_j\), let \(S(U)\) consist
of the stages reachable by paths from the support of any vector in \(U\),
including paths of length zero.

The invariant hull under \(G_d\) is exactly the coordinate subspace
supported on \(S(U)\). One inclusion follows because matrix multiplication
and coordinate multiplication cannot create support outside this
forward-closed set. Conversely the separating weight functions generate
the entire coordinate algebra, so all individual coordinate projections
preserve the hull. They isolate a nonzero seed coordinate, and applying
\(A\) followed by another coordinate projection propagates it along
any nonzero edge. The hull therefore has dimension \(|S(U)|\), with
no numerical rank calculation.

Call a stage visible if it has a path to a stage with nonzero output
weight. Suppose some vector in \(U\) is nonzero at a visible stage,
\(d>0\), \(d+1\le p\), and \(j+nd+1\le p\). Then
\[
                       |S(U)|>\dim U+n.
\]
Otherwise the paid word space already equals its invariant hull. This
hull is an ideal of the coordinate algebra, stable under \(A\) and
annihilated by \(\mathbf b^\mathsf T\). The existing visibility theorem
forces every vector in such an ideal to vanish on all visible stages,
contrary to the seed hypothesis. No assumption that the *whole* dual
hull is observable is needed.

For an explicit order-\(p\) tableau let
\begin{equation}
                 \mathbf q\coloneqq 2A\mathbf c-C\mathbf c.
\end{equation}
This defect is nonzero at a visible stage whenever \(p\ge2\):
otherwise induct chronologically through the visible stages. Every
nonzero input to a visible stage comes from a visible stage, so if the
preceding visible abscissae are zero, \(q_i=0\) forces \(c_i=0\).
The order-two condition precludes zero clocks at all visible stages.

Consequently for distinct abscissae and \(p\ge3\), applying the graph
bound with \(U=\operatorname{span}\{\mathbf q\}\), \(d=1\),
\(j=2\), \(n=p-3\) gives at least \(p-1\) stages downstream
of the nonzero defect. Removing the nonvisible stages first preserves
all tree weights on the retained stages, the abscissae, the defect
vector, and the order. Thus the stronger conclusion is that **at
least \(p-1\) stages must lie on paths from a nonzero component of
the \(C(2)\) residual to a nonzero output weight**. This is a
structural restriction on sparse explicit methods even when many
stages have zero output weights, and does not improve the unrestricted
finite stage endpoints.

The [graph hull proof](lean/RKCert/ReviewedNative/CoordinateGraphHull.lean)
reuses the existing [visibility and principal pruning theorem](lean/RKCert/ReviewedNative/CanonicalVisiblePrune.lean),
rather than introducing a competing graph-reachability notion.
[AuditCoordinateGraphHull](lean/AuditCoordinateGraphHull.lean) checks
13 new entry points.

The graph count is sharp at order four. Extend the three-eighths rule
with two zero-output stages, taking only \(a_{51}=2\) and \(a_{65}=3\)
as their nonzero coefficients. The new clocks are
\((0,1/3,2/3,1,2,3)\) and the defect components are
\((0,-1/9,2/9,-1/3,-4,3)\).
The descendants are stages 2–6, but only stages 2–4 are also visible.
The eight order-four conditions and both graph closures were separately
replayed in exact rational arithmetic. The example attains exactly
\(p-1=3\) visible descendants, despite having six physical stages.

### Localizing the pairing before taking ranks

Global stage signatures need not all be distinct. Even a single
coordinate block can be isolated if the order pays for its indicator.

For \(\mathbf v\in F_j\), \(\ell\in W_k\), and \(\mathbf w\in E_d\), the
graded product rule gives
\[
                       \ell(\mathbf w\odot\mathbf v)=0
                       \qquad (j+k+d+1\le p).
\]
The vector \(\mathbf w\) can be any linear combination of weight vectors,
including a product of paid multipliers. Products cost the sum of
the grades of the factors.

For a set of stages \(S\), suppose its indicator \(1_S\) belongs
to \(E_d\). Write \(F_j|_S\) for the restrictions of the defect
vectors to \(S\), and \(W_k|_S\) for the restrictions of the
functionals to vectors supported on \(S\). They annihilate one
another because extending a restricted vector by zero is exactly
multiplication by \(1_S\). Hence
\[
                 \dim(F_j|_S)+\dim(W_k|_S)\le |S|,
                 \qquad j+k+d+1\le p.
\]
Rank excess on one block is impossible even if there is unused
dimension on other blocks.

One way to pay for the indicator is to find factors \(\mathbf w_l\in E_{d_l}\)
each constant and nonzero on \(S\), such that every coordinate outside
\(S\) is a zero of at least one factor. Dividing each factor by its
value on the block and multiplying gives the indicator at grade
\(\sum_l d_l\). A factor may eliminate many outsiders simultaneously.
For instance, if the tableau has \(m\) distinct clocks, the indicator
of any one clock costs at most \(m-1\), by the usual interpolation
product. For every clock block the preceding local rank inequality
therefore holds provided \(j+k+m\le p\), irrespective of that
block's multiplicity. The factor formulation also permits general
low-order tree signatures and mixtures of clock and nonclock factors.

**Only overlap needs to be separated.** For a particular defect
vector and stump functional, write
\begin{equation}
                   S\coloneqq\{i:v_i\ell(\mathbf e_i)\ne0\}.
\end{equation}
It suffices to isolate a target coordinate in \(S\) from the
other members of \(S\); nothing is required of the other stages.
If each competitor can be separated from the target by one weight
vector of grade at most \(d\), at most \((|S|-1)d\) grades
suffice to form a multiplier that is nonzero at the target and zero
on all competitors. The pairing identity would then force the
target coefficient to vanish. Thus whenever such a target exists,
\[
                        p<j+k+(|S|-1)d+1.
\]
More generally the sum of the grades of *any* family of factors
eliminating the competitors replaces \((|S|-1)d\). This allows
one to choose inexpensive separators, and not pay for irrelevant stage
coordinates or every pair of stages.

In the clock case \(d=1\), a single target with a unique clock
*within the overlap* implies \(|S|\ge p-j-k+1\), even if that
clock is repeated elsewhere. In particular, for an explicit method
of order \(p\ge2\), if every nonzero component of the \(C(2)\)
defect has a nonzero output weight and the clocks on its support
are distinct, then the defect itself is nonzero on at least
\(p-1\) stages. As before, the defect cannot vanish everywhere
for an explicit method. This conclusion counts the nonzero
defects themselves, not merely their descendants. It is sharp
for the three-eighths rule at order four: the three nonzero
components \(-1/9,2/9,-1/3\) all have nonzero output weights.

The [paid-coordinate pairing theorem](lean/RKCert/ReviewedNative/PaidCoordinatePairing.lean)
is based on the existing graded product rule, stump annihilator, and
coordinate restriction/extension. Its [audit](lean/AuditPaidCoordinatePairing.lean)
checks 12 proof entry points. The results are valid over any
field admitting the indicated order; they do not assert new
unrestricted finite stage minima.

### Exact dual graph interpretation

The previous forward graph theorem has an exact dual counterpart.
For any seed subspace of row functionals, take the union of the
supports of their coordinate coefficients. Its reverse reach
consists of all stages with a directed path to that union.
When the low-order tree weights separate coordinates, the
coannihilator of the dual invariant hull is precisely the
coordinate subspace vanishing on the reverse reach. This uses
the existing invisible-ideal characterization: the coannihilator
is invariant under \(A\) and every coordinate multiplier, so it
is an ideal killed by each seed row. Conversely, the vectors
vanishing on the reverse reach constitute such an invariant
subspace. Consequently the dimension of the dual hull is the
number of reverse-reachable stages, exactly dual to the forward
count.

For an actual stump space \(W_k\), the reverse reach is always
the set of output-visible stages, independently of \(k\).
Every stump row annihilates the invisible ideal, and even the
empty stump already contains the ordinary output row.
In particular, a separated tableau with no invisible stages
has full dual hull at **every** grade, including grade zero;
zero individual output weights do not matter.

Let \(S\) be the forward reach of \(F_j\) and \(T\) the reverse
reach of \(W_k\), where the stage signatures separate at
grade at most \(d\). The two invariant hulls are orthogonal
if and only if \(S\cap T=\varnothing\). By the paid saturation
result, if there is a path through a stage in the intersection,
the two rank gains remain strictly unsaturated:
\[
  |S|>\dim F_j+n,\qquad |T|>\dim W_k+n,
  \qquad j+nd+k+1\le p.
\]
Here \(d>0\) and \(d+1\le p\), as before. This is a necessary
condition on the two chronological support sets simultaneously,
without assuming either hull is full.

The [dual graph theorem](lean/RKCert/ReviewedNative/DualGraphHull.lean)
reuses the same visibility predicate and the existing invisible
ideal and coordinate-dual equivalence. The previous full-support
dual hull proof was shortened by working on its coannihilator
instead of reconstructing every row explicitly, and its separate
theorem names and signatures remain unchanged. The
[audit](lean/AuditDualGraphHull.lean) checks 11 new entry points.
No unrestricted finite stage bounds have changed.

### Repeated-signature blocks and exact linear transfers

The [block-operator theorem](lean/RKCert/ReviewedNative/BlockOperatorHull.lean)
removes the full coordinate-separation hypothesis from the common
invariant-hull framework. Group stages when all weight vectors of
tree order at most \(d+1\) have equal coordinates there. The algebra
generated by these weight vectors is precisely the algebra of
functions constant on those blocks: its canonical split-coordinate
equivalence gives their indicator masks. Write \(P_q\) for multiplication
by the indicator of block \(q\).

For any seed column space or seed row space, the invariant hull
generated by \(A\) and all those weight multipliers is exactly the
hull generated by \(A\) and just the \(P_q\) (with dual operators for
rows). Every tree multiplier is a scalar linear combination of these
projections, and every projection belongs to the generated algebra.
This is an equality of hulls, not an assertion that the projections
individually cost only \(d\) tree grades. The earlier paid rank-growth
bounds apply to the original generators and thus can use the exact
rank of this reduced hull without changing their grade budget.

Every forward hull \(H\) decomposes into the direct sum of its
block-supported slices \(P_qH\). Thus
\[
  \dim H=\sum_q\dim(P_qH).
\]
Its minimal invariant closure can be computed blockwise using only
the linear transfers \(P_qAP_r\) and the projected seed spaces.
A proposed block-decomposed space containing that seed is invariant
under \(A\) if and only if it contains all these transfers.
The coannihilator of the dual hull has the same direct-sum
decomposition, so the dual rank is the stage count minus the sum of
its coannihilator slice ranks.

This differs from simply retaining every reachable coordinate of
a repeated-clock block. For example, with
\[
 A=\begin{pmatrix}0&0&0&0\\1&0&0&0\\1&0&0&0\\0&1&1&0\end{pmatrix},
 \qquad \mathbf v=(0,1,-1,0)^\top,
\]
the clock vector is \((0,1,1,2)^\top\). For \(d=1\) the seed
\(\operatorname{span}(\mathbf v)\) is already invariant:
\(A\mathbf v=0\) and the clock multiplier fixes \(\mathbf v\).
Its hull has dimension one, even though three individual coordinates
are forward reachable from its support. In the fully separated
case all blocks are singletons and the previous graph descriptions
are recovered. No order hypothesis is used in these hull identities;
the order budget enters only in the earlier rank-growth and pairing
theorems. No unrestricted finite stage bounds change.

The [audit](lean/AuditBlockOperatorHull.lean) exposes the block
decomposition, exact two-sided hull reduction, and transfer criterion.

### Paying for all block projections by the missing rank

The previous block reduction is ungraded. Its projections also have
a simultaneous graded cost that can be much smaller than multiplying
a distinct separator for each competing block. Let \(E_j\) be the
span of Butcher weight vectors through grade \(j\) (tree order at
most \(j+1\)), and let \(m_d\) be the number of distinct signatures
through grade \(d\). For \(j\le d\), every block mask at grade \(d\)
belongs to
\[
 E_{,j+d(m_d-\dim E_j)}.
\]
Indeed, the multiplier-only invariant hull of \(E_j\) under the
grade-\(d\) tree multipliers is precisely their generated unital
algebra. The inclusion in the algebra follows because \(j\le d\);
the reverse inclusion follows because the invariant hull contains
the constant vector. By split-coordinate algebra, this hull has
dimension \(m_d\). The already established paid word-growth theorem
places the entire hull in the asserted grade after at most
\(m_d-\dim E_j\) multiplication steps, each of cost \(d\).
Consequently the existing local defect/stump rank bound applies
to **every** block with this common cost, without requiring a factor
for each other stage or any generic linear combination of clocks.

For example, classical RK4 has the repeated abscissa \(1/2\). Its
four weight columns through grade two, \(\mathbf1,\mathbf c,
\mathbf c^{\odot2},A\mathbf c\), have determinant \(-1/16\).
Thus \(m_2=\dim E_2=4\), and all individual stage indicators have
grade at most two. Directly separating each stage from the other
three using a weight of grade two would cost up to six. This is
an illustration of the algebraic saving, not an improved RK4
stage-count bound.

The six additional entry points in [BlockOperatorHull](lean/RKCert/ReviewedNative/BlockOperatorHull.lean)
formalize the exact multiplier hull, its dimension, the graded cost,
and the resulting local rank bound over any field. No unrestricted
finite stage endpoints change.

### Removing both pairing radicals before counting

A further consequence of the common operator-hull theory is best
stated on the part of the two hulls that actually pairs. Let \(U=F_j\)
and \(W=W_k\) be a defect seed and a stump seed. Let \(H\) be the
invariant column hull of \(U\) under the operators of stride \(d\),
and \(J\) the invariant row hull of \(W\) under their dual operators.
Their restricted evaluation pairing can be degenerate. Quotient
both slots by its radicals:
\[
 H'=H/(H\cap J^\perp),\qquad
 J'=J/(J\cap H^\perp).
\]
The induced pairing is nondegenerate, and both quotient dimensions
equal its rank \(r\). Let \(u,w\) be the dimensions of the images
of the two seeds in these quotients. If \(r>0\), both \(u,w\)
are positive since their invariant hulls are the respective
quotients. For \(d>0\), \(d+1\le p\), and
\(j+nd+k+md+1\le p\), the bound is
\[
 r\ \ge\ u+w+n+m.
\]

Proof: The radicals are invariant because every generating operator
on one side is adjoint to a generator on the other. The induced
operator hulls of the seed images are therefore all of \(H'\) and
\(J'\). The original bounded-word rank theorem gives ranks at least
\(\min(r,u+n)\) and \(\min(r,w+m)\) for their images of words
of lengths at most \(n\) and \(m\), respectively. They are orthogonal
by the same paid tree-stump pairing as before. Nondegeneracy bounds
the sum of their ranks by \(r\). Since both ranks are positive, neither
minimum can equal \(r\); the displayed lower bound follows.
This proof uses no additional grade budget for either quotient.

Under full low-order signature separation, the graph theorems
identify \(H\) and \(J\) with coordinate support spaces on their
forward and reverse reach sets, respectively. In this case \(r\)
is exactly the number of stages in their intersection, and \(u,w\)
are the seed ranks restricted to that intersection. The number
of stages on a defect-to-stump path, rather than either individual
reach count, must therefore be at least \(u+w+n+m\). For repeated
signatures the quotient formulation retains cancellations, and
the pairing rank decomposes by the common blocks.

The bound is already sharp in elementary examples. For classical
RK4 and the 3/8 rule, take the grade-two defect seed spanned by
\(2A\mathbf c-\mathbf c^{\odot2}\), the ordinary output row as
grade-zero stump seed, and stride one. Exact rational arithmetic
gives forward hull rank three, dual hull rank four, and interaction
rank three for both tableaux. Each observable seed rank is one.
Order four permits one paid operation, so the bound requires
exactly three interacting dimensions. This checks sharpness for
both a repeated-clock tableau and a distinct-clock tableau.

The formal proof needs no quotient operator construction. For
subspaces \(L,B\), the dimension of the image of \(L\) in the
quotient by \(B\) equals \(\dim(L+B)-\dim B\). One applies the
existing word-growth lemma to the increasing spaces obtained by
adjoining the invariant radical \(B\) to each bounded-word space,
then subtracts its fixed dimension. The orthogonality inequality
follows from the dimension formula for sums and intersections and
the rank formula for a dual annihilator. These operations avoid
division by a tableau entry or any coordinate separation assumption.

The [generic PairingFiltration theorem](lean/RKCert/PairingFiltration.lean)
and its [RK application](lean/RKCert/ReviewedNative/PairedOperatorHull.lean)
are now Lean-certified, as is the exact
[graph intersection specialization](lean/RKCert/ReviewedNative/DualGraphHull.lean).
The seed ranks in the graph specialization are the ranks of literal
coordinate restrictions, or of the duals of extension by zero. The
[audit](lean/AuditPairingFiltration.lean) checks 16 new entry points.
The direct finite-stage bounds table is unchanged.

### All explicit monomial defects generate the abscissa hull

There is no need to assume distinct abscissae, a full chain, or
nonzero individual output weights to apply the nondegenerate pairing
bound to an explicit tableau.

Let \(H\) be any subspace invariant under \(A\) and the clock
multiplier \(C\), and let \(\mathbf v\) vanish at all zero-clock
coordinates. If \(aA\mathbf v-C\mathbf v\in H\) for some scalar
\(a\), then \(\mathbf v\in H\). Indeed, the split-coordinate
stabilizer containing the clock also contains multiplication by every
scalar function of it. In particular it contains the diagonal
multiplier \(D\) which is reciprocal to the clock at nonzero
abscissae and zero at zero abscissae. Thus
\[
    (aDA-I)\mathbf v=D(aA\mathbf v-C\mathbf v)\in H.
\]
Because \(A\) is strictly lower triangular, \(aDA\) is nilpotent.
Its powers preserve \(H\); the finite geometric sum in \(aDA\)
then shows \(\mathbf v\in H\).

Taking \(\mathbf v=\mathbf c^{\odot n}\), \(a=n+1\), proves that
the invariant hull of the scaled monomial stage defect
\[
 \mathbf q_n\coloneqq (n+1)A\mathbf c^{\odot n}
             -\mathbf c^{\odot(n+1)},\qquad n\ge1,
\]
contains \(\mathbf c^{\odot n}\), and multiplication by the
appropriate function of the clock recovers \(\mathbf c\). Conversely
the hull of \(\mathbf c\) contains all these powers and all the
defects. Hence **every positive-degree monomial stage defect
generates exactly the same invariant hull as the abscissa vector**,
under any set of bounded tree operators of stride at least one.

For an order-two or higher ERK tableau, the output row evaluates
\(\mathbf c\) nontrivially. Since the grade-two defect space contains
\(\mathbf q_1\), its invariant hull is not orthogonal to any stump
hull. The preceding effective-pairing bound can therefore be applied
unconditionally for all explicit methods with defect grade
\(j\ge2\). The origin coordinate vanishes on every vector in the
forward defect hull, which bounds the interaction rank by \(s-1\).
In the earlier rank inequality, both seed ranks remain their ranks
visible to the opposing hull, rather than their potentially larger
ambient ranks.

The [ExplicitDefectHull](lean/RKCert/ReviewedNative/ExplicitDefectHull.lean)
proof and [audit](lean/AuditExplicitDefectHull.lean) use finite
nilpotence, not a choice of triangular basis in a quotient. An
independent rational replay checked equal invariant hulls for the
first five monomial defects on 30 integer explicit tableaux of
width five (150 comparisons); 21 of these tableaux had repeated
clocks. This is a structural identity, so the replay does not
require the sampled tableaux to have positive classical order.

### Two monomial defects suffice for all lower triangular tableaux

The implicit diagonal does not prevent the same conclusion if
two different monomial defects are available. Let \(H\) be invariant
under \(A,C\), with \(A\) lower triangular, and suppose
\(\mathbf q_n,\mathbf q_m\in H\), where \(n,m\ge1\) differ as
scalars in the coefficient field. Define \(D_k\) to be diagonal
with entries \(c_i^{-k}\) at nonzero clocks and zero elsewhere, and
set \(T_k=D_k A C^{k-1}\). These operators preserve \(H\), and
\[
 (k+1)T_k\mathbf c-\mathbf c=D_k\mathbf q_k\in H
 \qquad(k=n,m).
\]
Their diagonal entries agree, independently of \(k\): they are
\(A_{ii}/c_i\) where \(c_i\ne0\), and zero elsewhere. Consequently
\[
 N=\frac{(n+1)(m+1)}{m-n}(T_n-T_m)
\]
is strictly lower triangular and preserves \(H\). Eliminating the
two transport residuals gives \(N\mathbf c-\mathbf c\in H\).
The same nilpotent transport lemma as before yields
\(\mathbf c\in H\). The converse is unchanged: a common invariant
space containing \(\mathbf c\) contains every \(\mathbf q_k\).

Thus the invariant hull of any such pair of defects is exactly
the abscissa hull, for **ERK, DIRK and SDIRK**, including repeated
clocks and zero or nonunit output weights. In particular
\(n=1,m=2\) works in every field, and the effective-pairing rank
budget now applies unconditionally to every lower triangular
order-\(p\) tableau for defect grade \(j\ge3\). The grade-two
explicit result remains stronger for ERK. This distinction is
necessary in general: for \(A=\left(\begin{smallmatrix}0&0\\1&1\end{smallmatrix}\right)\),
\(\mathbf c=(0,2)^\top\) but \(\mathbf q_1=0\).
Over the rationals the output row \((3/4,1/4)\) even gives order two.

The shared [Lean certificate](lean/RKCert/ReviewedNative/ExplicitDefectHull.lean)
uses the same nilpotent transport, clock-multiplier and visibility
lemmas for both results. Independent exact rational checks reproduce
540 pair-hull equalities on 90 integer ERK/DIRK/SDIRK tableaux,
73 with repeated clocks and 67 with zero clocks. Another 2,500 pair
comparisons over the fields of cardinalities 2, 3, 5 and 7 pass,
excluding pairs with equal degrees modulo the characteristic. No
unrestricted finite stage minima change.

### Block-lower triangular tableaux: the exact clock threshold

The preceding triangular visibility result extends to coupled-stage
blocks, with a sharp threshold in terms of distinct nonzero clocks
rather than the sizes of the blocks. Suppose that the stages are
partitioned into chronologically ordered blocks, with zero entries
above the block diagonal. Let \(r\) bound the number of distinct
nonzero abscissae in each diagonal block. Over a field in which
\(1,\ldots,r+2\) are invertible, any \(A,C\)-invariant subspace
containing \(\mathbf q_1,\ldots,\mathbf q_{r+1}\) contains
\(\mathbf c\). The converse follows from the earlier monomial
defect lemma. No restriction on the signs of coefficients is needed.

Here is the underlying argument for an arbitrary tableau and an
\(A,C\)-invariant subspace \(H\). For each clock \(x\), the clock
slice of \(\mathbf c\) has entry \(c_i\) when \(c_i=x\), and zero
otherwise. Let \(S\) consist of those clocks whose slice is not in
\(H\); in particular \(0\notin S\). The split-coordinate multiplier
lemma implies two statements:

- If a polynomial vanishes at zero and on \(S\), its evaluation at
  \(\mathbf c\) belongs to \(H\).
- Conversely, if the evaluation of a polynomial at \(\mathbf c\)
  belongs to \(H\), the polynomial vanishes on \(S\).

For the first, decompose the evaluation into clock slices. For the
second, isolate a slice by multiplying by a function of the clock.

Suppose \(S\ne\varnothing\), \(|S|\le r\), and the stated monomial
defects belong to \(H\). Set
\[
 P(X)\coloneqq X\prod_{x\in S}(X-x),
 \qquad Q(X)\coloneqq\int_0^X P(t)\,\mathrm dt.
\]
The integral denotes the formal primitive with zero constant term.
Since \(P(\mathbf c)\in H\), invariance gives \(A P(\mathbf c)\in H\).
The monomial defects, extended linearly and with the indicated
integer divisors, give
\[
 A P(\mathbf c)-Q(\mathbf c)\in H.
\]
Thus \(Q(\mathbf c)\in H\). The second statement above now shows
that \(Q\) vanishes on \(S\); it also vanishes at zero. All these
roots are double because \(Q'=P\). But the nonzero polynomial
\(Q\) has degree at most \(|S|+2\) and at least
\(2(|S|+1)\) by the double-root bound. This is impossible for
\(|S|>0\).

To apply this to the block-lower triangular tableau, work by
induction over the chronological blocks. Let \(T_k\) be the
subspace supported in block \(k\) and later. Both \(A\) and \(C\)
preserve it. Initially \(\mathbf c\in H+T_0\). If
\(\mathbf c\in H+T_k\), the surviving clocks of \(H+T_{k+1}\)
must occur in block \(k\): take a representative supported in
\(T_k\) and isolate any clock absent from this block. Its slice
lies in \(H+T_{k+1}\). There are at most \(r\) surviving nonzero
clocks. The preceding polynomial argument therefore gives
\(\mathbf c\in H+T_{k+1}\). After the last block this is exactly
\(\mathbf c\in H\).

Consequently the nondegenerate defect–stump pairing rank budget is
unconditional at defect grade \(r+2\) for these block-lower
triangular tableaux, whenever the available classical order pays
the primitive divisors. The earlier two-defect DIRK result is
the \(r=1\) case; its direct nilpotence proof is stronger in that
it needs no integer divisors.

The threshold of \(r+1\) positive-degree defects is sharp even with
rational coefficients and positive classical order. Use one
explicit zero-clock donor followed by a block with \(r\) distinct
nonzero rational clocks. Each row integrates the Lagrange
polynomials at these \(r+1\) nodes (including zero) from zero to
its own clock. Thus \(\mathbf q_1,\ldots,\mathbf q_r\) vanish.
Choose output weights by interpolatory quadrature on the same
nodes; the resulting method has classical order at least
\(r+1\) by exact integration of monomials and induction on the
rooted trees. But \(\mathbf c\ne0\), so the first \(r\) defects
cannot generate its hull. The theorem proves the next defect
cannot also vanish.

The [Lean proof](lean/RKCert/ReviewedNative/BlockDefectHull.lean)
reuses the existing graded polynomial primitive and double-root
degree lemma. The [exact replay](research/rk-block-defect-observability/replay.py)
checks 100 rational block-lower tableaux and 839 rooted-tree order
conditions for the sharp construction
for \(r=1,\ldots,8\). This extends the structural theory to
block-implicit RK methods; it does not tighten the unrestricted
stage minima for ERK, DIRK or SDIRK.
