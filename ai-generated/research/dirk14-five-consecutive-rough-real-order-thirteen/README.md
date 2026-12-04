# A real twenty-stage DIRK of order thirteen with five consecutive terminal rough sites

The [five-rough construction](../dirk14-five-terminal-rough-genuine-clean-column/README.md) gave seven columns but neither the scalar quadrature nor a full tableau. Here a genuine real lower-triangular matrix realizes that suffix, with fourteen distinct weighted rough clocks, five weighted measured clocks, and one hidden zero-weight stage. The measured site immediately preceding the five roughs has no clock collision. All 20,299 original tree conditions through order thirteen are independently replayed. A size-fourteen defect is nonzero; this does not improve the real DIRK14 stage bound.

The most useful simplification is that order thirteen does **not** require prescribing the primitive of every size-seven input on all twenty stages. For this tilted low model, seven complete adjoint identities and **two more identities restricted to the size-seven stage space** suffice. The correction below enforces just those two restrictions while preserving the complete rows and all previously specified forward actions.

## Match global quadrature to the five-rough end

Use the beta functional μ, quartic-field numbers w,h,v, and normalized reverse coordinate x of the linked packet. Write d=(1−m)/v and c=1−dx. For the monic quartic P in the physical variable c, set P_b(x)=P(1−dx), and for any quartic F put

    K_F(z) = μ[x(F(x)−F(z))/(x−z)].

The two necessary terminal conditions on the numerator are **linear**:

    μ[xP_b(x)]=0,                 hP_b(w)+K_Pb(w)=0.                   (1)

Indeed for a four-site hull H containing 1 with μ[xH]=0, the expression K_H P_b−K_Pb H has degree at most three (expand the divided difference before applying μ). The cubic coefficient vanishes by the first equation. The free ratio of the constant and linear terms of Q_b fixes H, by the requirement K_H P_b−K_Pb H ∝ xQ_b. At the fifth site, the mark is proportional to w/(hH(w)+K_H(w)); substituting gives the second equation of (1). Conversely, given P_b,Q_b, solve H=(x−1)H₃ by interpolation at the four roots z of P_b, namely H(z)∝−zQ_b(z)/K_Pb(z). Monic-normalize. More explicitly the H thereby obtained satisfies K_H P_b−K_Pb H ∝ xQ_b: both sides have degree at most three and agree at the four z. Its cubic coefficient is a nonzero leading coefficient times μ[xH], because μ[xP_b]=0; hence μ[xH]=0. Consequently the four-site moments are proportional to μⱼ through j=5 (divide and use the four-site cardinal formula). Equation (1) then ensures precisely the fifth-site mass in the linked packet. The proportionality rescales all five marks equally and does not affect any of the compatibilities.

Choose P by x(x−s)(x−n)(x−m)(x−1)P ⟂ P₄[0,1], here x denoting the physical quadrature variable. Its first four equations give the lower four coefficients of P. The fifth and (1) give three scalar equations for (s,n,m). With θ=67/50 and the smaller real root w, their unique root in the box used by the replay obeys

    s≈0.6154491441,   n≈0.2348045339,   m≈0.04886196595.

The radius is 10⁻²⁵⁵; the preconditioned displacement is below 6.06·10⁻³¹⁷ and derivative norm below 1.10·10⁻²³⁵. The four virtual abscissae (roots of P), five measured abscissae, and their interpolatory weights are real, simple, and nonzero where needed. This gives exact scalar quadrature through degree thirteen by polynomial division. As in the [tilted fourteen-mark construction](../dirk14-tilted-fourteen-marks-seven-complete-order-thirteen/README.md), determine the genuine affine denominator Q and tilt η by the three literal Lobatto defect values at (1−u)s,us,s; use g=P/Q on the roughs and f=(C−ηI)g. On the unmarked measured sites f=g=0; the hidden singleton has its usual correction.

Fix the seventh normalized clock at a=.411. The eighth normalized clock b is the isolated zero of the ordinary three-input causality determinant, here b≈1.5932165724 (a certified sign change). This earns the original tilted six-row low trace and its two additional causal rows; the nine-input prefix matrix through the ninth row is nonsingular. No higher forward prescription is made. Let B₅ be the hull of the five early roughs, H₅ the hull of the five terminal roughs, z the four virtual sites, and ω_z their scalar weights. For κ=2.115885975562·10⁻¹⁵ form the cubic C₃ interpolating

    C₃(z) = −Q(z)³ / [ω_z P′(z) B₅(z) H₅(z)].

The remaining four intermediate roughs are the simple real roots of P+κC₃. If G is the full fourteen-site hull, the rough output weights κQ(x)³/[P(x)G′(x)] interpolate the contributions of the four virtual weights: on multiplying by P G the proper partial fraction at each z is −ω_z. Together with the five original measured weights this preserves scalar moments through thirteen. It also annihilates gP₁₀, g²P₇ and g³P₄, since their cardinal numerators are respectively polynomials Q²P₁₀, PQP₇ and P²P₄ of degree at most twelve. The hidden output weight is zero.

## Complete and restricted adjoints

Use Y=I−C, ℓ=bᵀdiag(g), dⱼ=bᵀYʲA−bᵀYʲ⁺¹/(j+1). The seven complete conditions are

    d₀=d₁=0;  d₂∈ℝℓ;  d₃,ℓA∈ℓP₁(Y);  d₄,ℓYA∈ℓP₂(Y).                (2)

They can be imposed on the last seven rows. Here are details that justify exact local compatibility even though the three interior clock roots differ from the numerical example in the five-rough packet. In reverse stage order, replace rough input coordinate k by the triangular cardinal basis Eₖ supported on the first k roughs with entries 1/(bᵢgᵢHₖ′(xᵢ)). On these basis vectors (2) requires zero error for dⱼ whenever j≤min(k,4), and zero for ℓXʲA whenever j≤min(k−3,1); d₀ and d₁ are always exact. Conversely these conditions force precisely the polynomial errors in (2), by cardinal interpolation. On one and two rough sites the scalar constraints have enough distinct columns; at k=3,4 reduce K=xL against the marked polynomials by cardinal interpolation. The two low moment functionals on L are Mⱼ, Mⱼ₊₁, and the primitive delivers Mⱼ₊₁/(j+1). For four sites compatibility is μⱼ₊₁/(j+1)=(μⱼ−μⱼ₊₁)/θ; deleting x₄=1 gives the same identity with θ+1 for three sites. At five sites there are three low moment functionals, equivalent to Mⱼ,μⱼ,μⱼ₊₁. At the clean site the admissible rough masses are a linear combination of the five-site cardinal vector and its product with x, alongside the clean diagonal and terminal mass. The two exact quartic-field span tests in the linked packet are therefore sufficient at these last two steps. In particular d₅ and ℓY²A also vanish on that clean coordinate. The separate terminal physical column is zero. With a nonzero seven-by-seven weighted suffix determinant these local solvability statements ensure the global seven-row correction is triangular. It preserves the known low forward action since each residual already vanishes on those nine scalar/marked/hidden inputs by the scalar and marked moment formulas.

The actual size-seven space is contained in

    V = P₆(c) + gP₃(c) + ℝh_hidden.

This follows directly by extension and rooted sums using the nine low inputs and their targets from the tilted construction. The displayed model has dimension twelve, and its first twelve physical coordinates form an invertible square matrix. Hence every linear form on it has a unique representative supported on those first twelve coordinates. Pick the representatives that cancel d₅ and ℓY²A on V. They already vanish on the nine low inputs. The seven complete rows together with bᵀY⁵ and ℓY² have an invertible matrix on the last nine physical stages. Correct using these nine rows, with zero corrections on (2) and the two chosen representatives for the other two. This changes only entries with output row ≥12 and input column ≤12, so the new matrix is lower triangular. It keeps the old forward action, keeps all seven full identities, and achieves

    d₅ V=0,                         ℓY²A V=0.                          (3)

It also keeps both higher identities on the late clean column, since its index is 14. The replay displays nonzero minors for the first twelve forward coordinates, the complete seven-row suffix, and the nine-row suffix.

## Why this already gives ordinary order thirteen

For a tree of size n let its exact scalar polynomial on the stages be the standard monomial cⁿ⁻¹ with its tree coefficient. If all its children have size at most six, the known low action makes their extended stage vectors exact scalar polynomials plus hidden or marked terms. The hidden coordinate has zero output weight. A factor g times cʳ in such a correction costs at least 4 for r=0,1, and at least 5,6 for r=2,3 respectively: the first defect is f=(c−η)g, and the new gK₃ term costs six. Thus replacing a scalar factor of degree k≤6 by a marked term costs at least three scalar degrees. For total grade at most twelve all product errors are covered by the three marked moment ranges above, also after multiplying by a scalar clock monomial: one mark leaves degree at most nine, two at most six, three at most three. With an extra output mark and total grade at most nine the same count fits the available marked moments.

First prove ℓYʲΦ_t=0 for |t|+j≤10, j≤3 as needed, by induction. For small children this is the preceding product calculation. A child u of size at least seven leaves at most two side vertices plus exterior clock powers. These side factors are scalar, so after expanding C=I−Y the needed rows are ℓYⁱA with i≤2. For i=0,1 the polynomial errors in (2) use strictly smaller u in the same degree budget. For i=2 the child has size seven, so (3) applies.

Next prove bᵀYʲΦ_t exact for |t|+j≤13. A child u of size at least seven leaves j plus side size k≤5. If the other branches contribute only scalar factors, expand Yʲcᵏ and transfer with dᵢ, i≤5. For i≤1 there is no error; through i=4 the errors in (2) vanish by the marked induction, and i=5 only needs the size-seven statement in (3). The transferred scalar term is exactly the usual integration identity in the opposite order. A nonscalar weighted side factor can occur only for k≥4; up to k=5 it is g times a polynomial of degree at most k−3. Its error on AΦᵤ therefore involves ℓYⁱA with i≤j+k−3≤2, within the same marked budget. A remaining hidden side term has zero output weight. This proves equality of the original order conditions, rather than deducing equality from intervals around zero.

Run `python -B replay.py` with python-flint and the two hash-pinned neighboring packets. The enumeration of all original trees gives a maximum residual below 9.30·10⁻²⁰⁰, and bᵀC⁵A c⁷−1/112 lies in (−1.31032,−1.31031)·10⁻⁸. A nonzero original size-eight minor has rank seventeen: this particular tableau cannot reach order fourteen without changing the forward stage space. It has fourteen positive weights, five negative, and one zero. This is a real existence theorem with outward numerical certificates, not a Lean-native proof.
