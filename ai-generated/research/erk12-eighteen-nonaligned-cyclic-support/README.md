# The cyclic nonaligned branch requires twelve residual clocks

**Scope.** A written theorem for a strict eighteen-stage ordinary order-twelve tableau over a characteristic-zero field with minimum pure F6 rank six. The first reflected adjoint row ℓ is nonzero, is not a clock eigenrow, and the actual second adjoint room is not clock invariant. Neither the signs nor the aggregation of the original ordinary weights b are prescribed. This narrows the cyclic case; it does not give another numerical stage bound or an end-to-end Lean exclusion.

Use one-based physical indices, grade = rooted size minus one, C=diag(c), and Y=I−C. Let E_j be the true numerical grade-j tree space and F_j the pure homogeneous-defect space. Let L_j be the space called back(j−1) in Lean, and define

    ℓᵀ ≔ bᵀA−bᵀY.                                           (1)

## 1. Measured cyclic rooms and full individual fibres

The checked nonaligned ranks give dim L_j=j for 1≤j≤5 and L_j=Ann(E_{11−j}). Since ℓ is not an eigenrow it and its clock mark span L2. Clock escape at L2 gives L3=L2+L2C by the exact one-dimensional rank increment. The genuine forward clock advances from E7 to E9 imply L3 and L4 escape too, by duality. Thus

    L_j = ℓᵀ P_{j−1}(c)       (1≤j≤5).                        (2)

Here P_a denotes scalar polynomials of degree at most a, and rows are multiplied entrywise by their evaluations. The existing minimum sextic annihilator escape says L5 is not clock-invariant, so at least six distinct numerical clocks carry nonzero ℓ entries. If there were at most five, all functions of their clocks could already be interpolated in P4, making (2) invariant.

No nonzero row of L5 can be supported in one numerical clock fibre. Otherwise its degree-at-most-four factor in (2) would vanish at five or more other active clocks. Therefore the restriction of E6 to the literal whole physical fibre is onto. Any functional witnessing a failure of surjectivity would extend by zero to a forbidden localized row of L5. The checked true grade-six-to-five fibre equality then gives onto restriction for E5 as well.

The genuine minimum forward head supplies a C-invariant U of dimension at most three, with

    F5 = U + w P_{r−1}(c),       F6 = U + w P_r(c),           (3)

where r=5−dim U≥2. The dimension bound is the outgoing Hermite gain of at least three into F6. There are strictly more than r+1 effective clock marks of w modulo U, so a single-clock-supported F6 vector is in U by HeadFiber.localized_mem. No assumption that U is raw is used.

## 2. Physical support and removal of the seven-clock census

Let S be the set of physical nonzero entries of ℓ, m its size, and D the set of their numerical abscissae. The constant and clock power profiles give ℓᵀc^a=0 for 0≤a≤10. The paid product of two actual E5 columns implies diag(ℓ) E5⊂Ann(E5). The latter space has dimension seven, because dim E5=11 by ordinary separation and f5=5. The rank of diag(ℓ) on E5 is the rank of restriction to S, which is at least m−7 (the physical complement has size 18−m). Thus m≤14.

For an actual grade-five numerical vector define its residual-pairing reads by

    Δ(v)_x ≔ Σ_{i:c_i=x} ℓ_i v_i     (x∈D).                  (4)

For every v∈E5, multiplying it by a clock polynomial of degree at most five stays in E10, so Δ(v) annihilates all scalar evaluations of degree at most five on D. If |D|=6, the Vandermonde matrix is invertible, forcing Δ=0. This contradicts the true onto grade-five restriction on each physical fibre and its nonzero ℓ coefficient. Hence |D|≥7.

If |D|≤11, the scalar tests against P10 force every ordinary sum of ℓ at an individual clock to be zero. Each active clock then requires at least two physical nonzero coefficients. Because m≤14, we must have exactly seven clocks, each with precisely two actual opposite ℓ entries. In this case the six paid Vandermonde tests in (4) put its image in a one-dimensional kernel. Every nonzero vector of that kernel has all seven entries nonzero: a zero entry leaves six square Vandermonde columns. The image is nonzero by onto restriction on a fibre, hence equals that line. In particular the line is not invariant under multiplication by the seven distinct clocks.

But Δ commutes with the actual clock mark. The invariant U in (3) must have zero image in this noninvariant line. Both w and Cw lie in F5 because r≥2. If Δ(w) were nonzero, it and its clock mark would belong to the same one-line, contradicting noninvariance. Hence Δ(w)=0, and all actual head powers have zero image. The scalar part of E5 also has zero image because ℓ pools are zero at every one of the seven clocks. This contradicts nonzero Δ(E5). Thus the seven-clock case does not occur.

Consequently

    12 ≤ |D| ≤ m ≤ 14,                                      (5)

and at most two physical active coefficients are repetitions beyond one per clock. There are at least twelve clocks with a nonzero sum of ℓ alone: not every sum vanishes by (5) and m≤14, and a nonzero set of at most eleven sums would be killed by the same scalar Vandermonde argument. This is a statement about the actual first adjoint ℓ, not the ordinary b weights.

For an optional exact parameterization, write H(X)=∏_{x∈D}(X−x). The pooled residual weight at x equals Q(x)/H'(x) with Q a nonzero polynomial of degree at most |D|−12. The coefficient of X^{|D|−1} in the Lagrange formula gives the paid zero sums for X^a Q, a≤10. This parametrizes the full kernel because it is injective and both dimensions are |D|−11.

The same paid product identity also gives numerical scalar traces: for 0≤j≤4, any v∈E_j restricts on S to a polynomial in c of degree at most j, because diag(ℓ)v∈Ann(E_{10−j})=ℓᵀP_j(c). Separately, for 1≤j≤5, b times a genuine f∈F_j lies in L_j=ℓᵀP_{j−1}(c), by the ordinary pure product budget. Thus every ℓ-null b-live row is pure-clean through F5, and through F6 by its exact clock step. This does not promote the grade beyond that step.

## 3. Five physical sites and the late raw exclusion

E5 restricts onto every set of at most five original physical positions. To see this, there are at most two repeated numerical fibres among these positions. Prescribe their reads using the onto individual fibre result above. With two repeat fibres, use the checked grade-five affine selector to isolate each prescribed read from the other and add the results. With one, no selector is needed. Then correct the singleton-fibre values by ordinary clock polynomial interpolation, fixing zero corrections on the already prescribed repeat fibres. The correcting polynomial has degree at most four. The method does not require the physical coordinates at different fibres to have identical local profiles.

Thus any actual F6 vector supported on at most five physical positions vanishes at every b-live coordinate: its b-weighted vector annihilates E5 by the paid pure product grade, and the restriction onto that support is full.

Suppose the last original raw position k is physical row thirteen or later and ℓ_k=0. By (2), its literal axis e_k is in E6. It has zero physical origin and all six original probes vanish because b_k=0; the native anchored pure detector at (q,j)=(6,6) puts it in F6. Being localized, e_k∈U⊂F5. Its true advance A e_k is therefore in F6, supported on at most five later rows, which are all b-live by the choice of k. The preceding paragraph gives A e_k=0, contradicting native minimum-width raw-column deletion. No diagnostic mass on the raw row or its physical column is replaced by a pooled read.

If a b-live row i at physical fourteen or later has ℓ_i=0, then e_i∈E6 and its fifth true tap is zero by strictness. The paid reflected profile identity gives b_i (1−c_i)^5=0, hence c_i=1. At most one such row exists: two live true axes at that same clock give a b-balanced pair vector in F6 by the anchored probes, while the true E5 single-fibre lifts can distinguish the two axes. Its product with such an E5 lift would have nonzero b-weight, contrary to paid purity.

## 4. A terminal alternative, not a numerical exclusion

A genuine b-live unit row k with A e_k=0 can be moved to the literal end by a simultaneous physical permutation. Strictness persists because it was never a donor. Its first residual is then zero at the literal end, and the last-row edit

    A' ≔ A − e_k ℓᵀ/b_k                                     (6)

is strict in that ordering and has unchanged clocks (ℓᵀ1=0). Because ℓ annihilates E10, the retained actual rooted profiles through size twelve are unchanged by induction on the tree. In particular (6) really aligns the ordinary order-twelve scheme with unchanged b at the same width. No rank or smallness assumption on its new reverse flags is made here.

At width eighteen the actual last physical coefficient is b-live: otherwise deleting its zero weight and unused final column would contradict the field stage floor. If the actual terminal clock is unit, that final column already supplies (6). Otherwise the first residual there is nonzero by strictness. If the literal penultimate position has zero ℓ, it cannot be raw by the last-raw result above; hence it is b-live at unit. The genuine ℓᵀA belongs to L2 and has zero read at the penultimate by (2). Its sole possible contribution there is the nonzero terminal ℓ coefficient times the terminal-to-penultimate tap, so that tap vanishes. This penultimate unit is inert and again supplies (6). Accordingly a cyclic tableau not reducible to an aligned one by (6) has nonzero original first residual at each of its two last physical positions, without asserting their abscissae are distinct.
