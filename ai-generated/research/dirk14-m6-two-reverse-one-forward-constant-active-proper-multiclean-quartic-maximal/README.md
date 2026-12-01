# Original real DIRK14 M6: no two regular proper cleans at an active proper square clock

**Two exact scoped results.** In the original real ordinary order-14 width-19 lower triangular tableau with full E11, original M6 gain E7→E8, (k,z)=(2,1), some nonzero numerical q pool, f5=3, constant forward factor, nonzero q coefficient of bw, and a genuine active e-square at a **proper** θ, the fixed cubic head case is impossible. In the remaining fixed quartic case, the first physical proper clean a is strictly after the first raw non-Q amplitude at θ; every unmasked θ amplitude before that clean is a single different nonzero value. At most seven distinct regular head labels precede this clean, counting an active numeric zero and excluding θ. These claims do not exclude every quartic timing or the proper quintic, and do not give a new unrestricted stage bound.

Use the [active e-square structure](../dirk14-m6-two-reverse-one-forward-constant-active-esquare-structure/README.md). At a proper θ the shifted-square scalar line is zero, so the genuine w agrees with a fixed divisor Q of D=L₇′/56 at every nonzero head amplitude away from θ, and is allowed at least three raw unmasked amplitudes at θ. Off θ the regular clean labels are the omitted fixed G=xD roots and the literal terminal, except that θ is not a regular clean label. The actual mask H, its clock σ, and true wP₃⊂F6, wP₄⊂F7 are retained. After rescaling the actual head, take Q=D divided by its omitted proper roots, so it has the same leading coefficient as D. The literal ordinary clean weight at each regular omitted fixed label is nonzero. At θ there are two nonzero formal ordinary amplitudes (weights at 0 and Q(θ) both nonzero in the four-moment representation), not assumed literal.

## 1. A true grade-six localized clean detector

Let O be the set of proper fixed D roots omitted from Q. It contains θ. For any a in O, take the actual input

    V_a=C ∏_{ρ in O, ρ≠a} (C−ρ) [Q(c)−w−Q(σ)H].

Its scalar model is xP_a with P_a=D/(x−a), degree six for xP_a. The factor on the head has exact degree |O|=6−deg Q≤3 and uses the actual wP₃ grade, not repeated promotion of a formal defect. The mask factor stays in U_f. Consequently V_a is **genuine E6**. If a≠θ, it is supported only at actual regular clean rows of clock a and at the literal terminal. The factor x kills all numeric-zero rows, the other omitted-root factors kill all other clean labels and the entire θ block, and the bracket kills ordinary regular heads and the mask. If a=θ, it is supported at θ and the literal terminal, and at each unmasked raw θ coordinate equals the same nonzero fixed factor times Q(θ)−w. A preterminal masked or headed numeric-one row is not the literal terminal.

Let J denote the ordinary primitive from zero. The original A V_a has scalar model T_a=J[xP_a] and pure F7 error. At any regular physical clean its value is exactly T_a at that clock. The following fixed guards are verified independently in the arithmetic below:

    T_a(b)≠0       for all ordered proper fixed roots (a,b), including b=a.

There cannot be two distinct regular proper clean labels a and b: choose a whose first actual regular clean row is later. At the earlier clean b the **whole causal input prefix** of V_a is zero, so (A V_a)_b=0, contradicting T_a(b)≠0. At deg Q=3 there are three omitted proper roots including θ and hence two true regular proper clean labels. This closes the proper cubic branch, without an F8 commutator or a terminal-zero F8 premise.

## 2. The exact early anomalous block in the quartic chart

At deg Q=4 the omitted proper roots are exactly θ and a. Let i be the earliest raw regular clean at a. The genuine A V_θ at i has the nonzero fixed value T_θ(a). Since V_θ is zero at i and supported only at θ and the terminal, some unmasked raw θ row with w≠Q(θ) is strictly before i. Meanwhile A V_a is zero on that entire earlier physical prefix. On every earlier unmasked θ row it equals T_a(θ)+w R₄(θ) for the same degree-at-most-four head-error multiplier R₄. Since T_a(θ)≠0, R₄(θ) is nonzero, and all the unmasked θ rows before i have the *same* w amplitude u≠0. The existence just proved forces u≠Q(θ). In particular the first unmasked raw θ row is of this irregular amplitude; it is not a synthetic clean.

There are at least two distinct θ amplitudes with nonzero ordinary pooled mass **after i**. Otherwise the complete raw θ amplitude measure would be supported only on u and at most one further value. Equality of its first four moments with the two nonzero formal atoms at 0,Q(θ), proved in the structural packet, would identify the two measures by Vandermonde on at most four values. As u is neither of those formal atoms, there would be at most one of the two required masses, impossible. This statement uses actual signed group masses, not positivity of all raw b. Also the diagonal at i is forced to T_a(a)/(aP_a(a))≠0: V_a is zero earlier and equals aP_a(a) at this first actual clean.

## 3. The maximum-eight regular prefix fixes a cubic late head hull

Let n count the distinct **regular** head labels with at least one raw headed row strictly before i, excluding θ and allowing the regular headed value 0. For each, the actual A V_a vanishes by causality and gives a zero of the polynomial

    F=T_a+Q R₄,     deg F≤8.

It is nonzero, since at any of the four fixed Q roots b, F(b)=T_a(b)≠0. Thus n≤8. If n=8, write K₈ for their monic hull and K₁₂ for all numeric head labels (the structural count is exactly 12, including θ). Necessarily F=κ K₈ with κ≠0. The exact ordinary residues of the structural theorem give

    K₁₂(b)=−γ/[β⁰_b Q′(b)]    for each fixed root b of Q.

As K₁₂/K₈ includes x−θ (θ was explicitly not counted among the eight), the residual monic cubic W₃ is characterized up to nonzero scalar by its four fixed values

    W₃(b) proportional to 1/[β⁰_b Q′(b)(b−θ)T_a(b)]
                     = 1/[β⁰_b P_a′(b)T_a(b)].

These four values determine one degree-at-most-three polynomial. The calibration is fixed before choosing any otherwise unknown stage abscissa. Its three roots are distinct true regular head labels, every raw head row at each is strictly after i, and their individual class masses are nonzero by the active-square ordinary residue formula. The fixed arithmetic verifies in particular that none has forward clock 1 or θ.

## 4. The actual chronological reverse suffix permits only one extra inverse label

At the anomalous θ block the local numerical trace has dimension two on unmasked rows (unit and w), with at least three raw coordinates there. If the mask shares θ its own mask direction adds one to the local trace. The local annihilator of that trace is exactly the local part of U_r, by B∞=Ann U_r. Therefore if original d is also at θ, both missing directions are local there and every off-θ binary group is already a raw singleton. If d is not there, exactly one missing direction is local at θ, and there is precisely one off-θ doubled binary group. Original d is supported on its two opposite entries, since it kills each genuine B∞ class indicator. These statements account for possible repeated masked or clean rows without treating θ as a coordinate algebra.

The three fixed tail labels all have nonzero inverse clock and maintain nonzero ordinary class mass. Hence in original reverse order the first raw y_j b_j≠0 occurs strictly after i in forward order. By actual D2 and D3 it is the first literal nonzero d pivot: D2 sets its reverse diagonal to y_j/2 there, giving d_j=y_j³ b_j/6≠0. The [actual d-only compensated reverse quotient](../dirk14-m6-two-two-saturated-zero-pool-reverse-cubic-exclusion/README.md), §§1–3, removes exactly that physical coordinate after subtracting the appropriate d multiple. This is causal in reverse order, commutes with the clock, and preserves each pooled off-θ ordinary class mass. If the d pivot removes a member of the off-θ double group, it removes its later-forward copy. Thus no off-θ regular head group already represented before i, and no earlier true clean or mask group, can contribute an extra weighted label after i in the retained bank. The earliest regular clean i itself is retained; any later copy there would have been the removed one. The clean origin already has its literal origin row earlier, and the literal terminal has inverse zero. The pure mask is silent in this reverse bank since original bH∈M3=Rd. The only possible additional weighted inverse label after i is consequently 1−θ. Actual pooled ordinary θ alone is not used to decide whether it appears.

Apply the original same-clock lower triangular scalar shear of the reverse proof, which makes at most the first nonzero retained weight at each label live without changing its first weighted debut. It does not delete the e direction. The first three distinct nonzero weighted inverse sites on the compensated bank are therefore the three fixed tail values or two of them and 1−θ, in one of their literal orders. The true projected M4 is a line and M5 exactly that line and its clock shift, since actual M4=span(d,r) and M5=span(d,r,Cr). Thus the reverse proof gives the necessary symmetric-first-two cubic

    C(x,y,z)=z(x²+y²−4xy)+xy(x+y)=0.

It is impossible in every one of these fixed cases by §5. This excludes n=8, hence n≤7. No saturation of another chart or equality E8=B8 has been used.

## 5. Two independent fixed arithmetic checks

For each of 1237, 1361, 202751, 202987, the fixed six proper roots of D split simply, leading coefficient 429 is a unit, and none is 0 or 1. The standard-library replay computes every T_a(b) for b=a and b≠a by direct synthetic quotient and primitive. For each of 30 ordered distinct (a,θ) it integrates the fixed ordinary Lobatto cardinals, cross-checks their closed weight formula, and interpolates the four prescribed W₃ values. Full degree, reflected origin avoidance (W₃(1)≠0), reflected 1−θ avoidance (W₃(θ)≠0), and squarefreeness all give units. These are fixed-only computations, independent of the input r, w or any other unconstrained tableau parameter.

The standard-library reverse check works in the monic reflected cubic algebra. Put u=1−θ and let s₁,s₂ be the first two elementary symmetric coefficients of the three roots. For any omitted root z let A=s₁−z and B=s₂−s₁ z+z², the sum and product of the other two roots. The product test for the three all-tail cubics is the norm of z(A²−6B)+AB. The case where u is third is the norm of u(A²−6B)+AB. For the other two placements up to first-pair symmetry, reduce C(u,x,y) for x+y=A and xy=B. It equals M+N x with M=A u²−5u B and N=u A+B. The two orders give product M²+MN A+N² B. Its cubic-algebra norm tests every remaining orientation. All three multiplication determinants are nonzero in every residue component. An independent optional FLINT backend reconstructs and splits the full cubic over a finite extension, examines the actual distinct roots, and multiplies all three indexed families directly; it matches the entire three norm values. No division by a cubic root or an unknown actual clock is used.

For characteristic zero, each D root is integral at any extended place since D/429 is monic there and its residue roots are distinct. All actual fixed denominators, leading coefficients and cubic checks reduce to units on all 30 ordered choices; hence all computed identities and norm nonvanishings hold on every original fixed algebraic choice. If the max-eight chart existed, its actual late cubic roots would satisfy one of the three equations, making the corresponding characteristic-zero norm vanish. A checked nonzero residue of the same norm precludes this. No inference of a real solution from a residue is made.

~~~sh
bash replay.sh           # stdlib norm replay and pinned inputs
bash replay.sh both      # optional independent python-flint split replay
sha256sum -c SHA256SUMS
~~~

The later quartic timings with n≤7 and all proper quintic timings are still open on this packet's scope. No Lean theorem is needed for the replay.
