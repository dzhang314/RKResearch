# A field-level pairing lemma for many residual clocks at even order

This is a reusable, tree-independent form of the actual width-eighteen order-twelve cyclic census. It is a written lemma, not an assertion that its hypotheses are already earned at all higher orders.

## Statement

Let K be a field, I a finite physical stage set, c:I→K the numerical abscissae, and C the diagonal linear operator multiplying coordinate i by c_i. Fix an integer q≥2. For d≥0 let P_d(c) be the subspace of actual evaluations of scalar polynomials of degree at most d. Let V⊂K^I be a numerical column space with:

1. P_{q−1}(c)⊂V and codim V≤q+1.
2. V is contained in the sum of P_{q−1}(c) and the linear span of the clock orbits of some vectors w for which both w and Cw lie in V. A C-invariant subspace of V can be included by taking each of its basis elements as another such w. It is not required that all higher orbit iterates lie in V.
3. A nonzero physical row ℓ annihilates every coordinatewise product of two vectors in V. Its weighted pairing on V is not identically zero at all individual clock fibres: at least one x has a v∈V with Σ_{i:c_i=x}ℓ_i v_i≠0.

Then at least 2q distinct numerical clocks have nonzero pooled residual Σ_{i:c_i=x}ℓ_i. The number m of nonzero physical ℓ coefficients is at most 2 codim V≤2q+2. In particular, at most two active physical coefficients are repeats beyond one per numerical clock. Assumption 3's fibre condition follows, for example, if V is onto some individual fibre having a nonzero ℓ coefficient. It does not require all individual ordinary weights to share signs.

## Proof

The weighted diagonal map diag(ℓ) sends V into its row annihilator, by the paid product hypothesis. Its rank on V is at most h=codim V, and its kernel lies in the coordinate subspace on the |I|−m zero coefficients. Hence its rank is at least dim V−(|I|−m)=m−h, giving m≤2h.

Let D be the set of numerical clocks of nonzero physical ℓ coefficients, and, for a numerical column v, put

    Δ(v)_x ≔ Σ_{i:c_i=x}ℓ_i v_i          (x∈D).              (1)

Because V contains all clock powers through q−1, their products show that the pooled residual Δ(1) annihilates scalar evaluations through degree 2q−2. Also Δ(V) annihilates scalar evaluations through degree q−1 by testing a general v∈V against these first powers. By hypothesis Δ(V) is nonzero.

Suppose |D|≤2q−1. The first finite Vandermonde argument gives Δ(1)=0 at every clock, so each active clock consumes at least two physical coefficients. Since m≤2q+2 this gives |D|≤q+1. The second finite Vandermonde argument gives |D|≥q+1 because Δ(V)≠0. Thus |D|=q+1. The kernel of these last q scalar tests is one-dimensional, and any nonzero element of it has no zero coordinate (the remaining q columns would be a square Vandermonde matrix). It follows that Δ(V) is a line of full support, and is not invariant under multiplication by these distinct clocks.

The map Δ intertwines C with that diagonal multiplier. If w and Cw are both in V, then Δ(w) and its clock mark belong to that same noninvariant line, so Δ(w)=0. Every iterated clock mark of w also has zero Δ. The scalar polynomials have zero Δ because Δ(1)=0. Assumption 2 now forces Δ(V)=0, a contradiction. Thus |D|≥2q.

Not all pooled residuals can vanish now: if so m≥2|D|≥4q>2q+2. The nonzero pool subset has at least 2q elements, by the first Vandermonde condition. This completes all the counts.

## Actual ERK use and limitations

For even ordinary order p=2q, the native first reflected adjoint residual annihilates E_{2q−2}; the product of two genuine numerical E_{q−1} columns is paid in that space. A flat clock-head decomposition often supplies assumption 2, and absence of one-clock rows in an appropriate saturated reverse annihilator can force the local condition in assumption 3. The codimension and grade costs must be checked for the actual tableau; this lemma does not infer them. In the written width-eighteen case q=6, V=E5 has dimension eleven and the flat minimum head and literal fibre lift give the remaining hypotheses. This recovers the twelve-clock support result over characteristic-zero fields without positivity. At a different order it is a candidate transfer argument only.
