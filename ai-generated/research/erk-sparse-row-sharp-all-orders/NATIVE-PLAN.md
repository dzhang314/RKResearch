# Native algebra architecture: central raw defect proof and sharp sparse-row order theorem

Status: source-only modular proof plan, no compiler lease or compilation. This targets the peer-audited all-commutative-ring mathematical results in the clock-defect and bounded-row-sparsity packets. It deliberately uses the actual reviewed `RKResearch.FiniteRootedTree` and `RKResearch.Φ` rather than a second tree syntax. The source of the human tree API and Mathlib polynomial/resultant APIs was inspected earlier; the current workspace is unavailable, so exact import paths for additional lemmas should be checked when restored. No existing public source is modified.

## A. Small native spine: raw divided powers and denominator-free recurrence

This part is independently useful even before the sparse lower construction. Keep it separate from the already native paid normalized `DefectFiltrationOrder` sufficiency.

### A1. Actual tree grade and root-branch list

Use grade `(t.order : ℕ) - 1`. The actual literal tree is `.leaf` or `base ◂ branch`, with `Φ` recursively equal to `Φ base * (A *ᵥ Φ branch)`. Define the root branches as a list:
```lean
def rootBranches : FiniteRootedTree → List FiniteRootedTree
  | .leaf => []
  | .butcherProduct u v => rootBranches u ++ [v]

def rootSumList : List FiniteRootedTree → FiniteRootedTree
  | [] => .leaf
  | t :: ts => t # rootSumList ts
```
Use ordered lists, not a commutative monoid instance on literal trees. The reviewed tree's rooted sum obeys the grade-additivity and forest-factorial identities, even though its literal syntax is not quotient by order of the children. Prove by list/tree induction:

* grade of t is the sum of the orders of its root branches;
* forestFactorial t is the product of the factorials of those branches;
* Φ t A is the coordinatewise product of A *ᵥ Φ u A over those branches;
* grade of rootSumList is the sum of the grades, its forest factorial the product, and its Φ the coordinatewise product.

The existing `FiniteRootedTree.order_rootedSum`, `forestFactorial_rootedSum`, `Φ_rootedSum`, and `Φ_tallTree` are the exact reusable identities. Nat conversions of positive order/factorial should remain local helper lemmas; do not create duplicate normalized trees.

### A2. Raw divided-power coefficients

Define the nonnegative integer multiplicity recursively:
```lean
def dividedFactor : FiniteRootedTree → ℕ
  | .leaf => 1
  | .butcherProduct u v =>
      dividedFactor u * dividedFactor v *
        Nat.choose (grade u + (v.order : ℕ)) (grade u)
```
Prove `dividedFactor t * (t.forestFactorial : ℕ) = (grade t)!` using the integer choose-factorial identity and the actual forest-factorial recursion. This avoids all coefficient inverses. Deduce extension preserves dividedFactor, and rooted sum multiplies the two dividedFactors by `Nat.choose (g+h) g`: after multiplying by the positive forest factorial, both sides are the same factorial, so cancel in **Nat**, not the arbitrary coefficient ring. In particular dividedFactor of the tall tree of grade g is one.

Define `chain A g := A^g *ᵥ 1` and
```lean
rawDefect A t = Φ t A - (dividedFactor t : R) • chain A (grade t)
rawSpace A n = Submodule.span R {v | ∃ t, grade t ≤ n ∧ v = rawDefect A t}
```
over `[CommRing R]` and finite stage index. Prove grade monotonicity, extension, and multiplication by a literal tree column using span induction. For the latter, the exact generating identity is
```text
D_t * Φ_u = D_(t#u) - d_t • D_(tallTree(g+1)#u).
```
It avoids division, normalization, and any actual integration operator law. In particular the chain product defect
```text
e_i * e_j - choose(i+j,i) • e_(i+j)
```
is the raw defect of the rooted sum of the two chain trees. Existing `GradedDefects`/`GradedProducts` may provide equivalent normalized closure only under units; reuse the underlying tree identities rather than changing those theorems.

The chain-Rota–Baxter recurrence is a two-line vector equality from distributivity and Pascal. Full order annihilates rawSpace because each paid factorial is a unit (use `HasOrder.hasQuadratureOrder` and `HasQuadratureOrder.isUnit` in the actual human OrderConditions file).

### A3. Unimodular recurrence elimination without a determinant

The key clock-defect argument needs the following **general submodule lemma**, useful independently of RK:
```lean
theorem binomial_elimination
    (U : Submodule R M) (r n : ℕ) (v : Fin (n+1) → M)
    (h : ∀ u : Fin (n+1),
      (∑ l : Fin (n+1), ((r + l.val).choose u.val : R) • v l) ∈ U) :
    ∀ l, v l ∈ U
```
over an arbitrary commutative ring and module. No inverse of a scalar or a matrix is needed. Put w_i=Σ_l choose(l,i) v_l. Integer Pascal/Vandermonde convolution gives the relation Σ_{i≤u} choose(r,u−i) w_i∈U. Ascend in u: the diagonal coefficient is one, previously earned terms are in U, and subtracting them gives w_u∈U. Then descend in i in the upper-triangular relation w_i=Σ_{l≥i} choose(l,i) v_l. Again the diagonal is one. Implement a tiny generic lower-triangular elimination lemma by strong induction on finite index value, with `Finset.sum_eq_single` or a split at the current index; use `Fin.rev` for the second elimination. The convolution identity is the standard natural binomial identity, with no rational casts.

Apply rawSpace transport to a recurrence Σ_{j=z}^r a_j e_j∈F_r. For n=r−z, D=2r−z, A^k followed by multiplication by e_(n−k) gives, modulo F_D,
Σ_l choose(r+l,n−k) a_(z+l)e_(r+l)=0. Use the generic elimination with v_l the latter weighted chain column. Thus each v_l∈F_D, and the monic case puts e_D∈F_D. This is the central denominator-free recurrence-to-defect theorem; the stage ceiling follows from the chain order condition. For clock polynomial annihilator, substitute c^j ≡ j!e_j mod F_j and apply the nonmonic version, obtaining m!e_D and c^D in F_D. Cayley–Hamilton and clock annihilator are separate adapters. All-ring nilpotence of the full defect quotient is another corollary, not a prerequisite.

## B. Sparse-row ceiling native upper proof

This is substantially shorter than the sufficiency and should be the first complete native sparse theorem.

1. At a physical stage i define the square matrix H_i of size k+1 with entries (A *ᵥ c^(r+s)) i, r,s in Fin(k+1). If the row has at most k nonzero entries, enumerate its support into Fin k; factor H_i through the corresponding k clock columns. Pad to size k+1 with a zero column and zero row, so det H_i=0 by determinant multiplicativity. For the stronger distinct-clock condition, aggregate row coefficients within equal clock fibers; use the same finite fiber-sum lemma as the earlier StageIntertwine draft. No field rank theorem.
2. Prove a generic **tree determinant readout lemma** in the commutative stage coordinate algebra (ι→R): if t_{ij} are actual literal trees of grades r_i+s_j, every determinant monomial is Φ of the rooted sum list of the chosen t_{i,π(i)}, all of grade D=Σr+Σs. Its forest factorial is the product of the entry factors. Paid order D+1 therefore evaluates its elementary weight to 1/[(D+1)∏F]. Sum determinant terms using linearity of the actual b-dot-product. The determinant of the matrix of stage columns evaluates at a coordinate i to the scalar det H_i by the coordinate evaluation ring hom and `RingHom.map_det`. This generic lemma is also useful for other sparse-pattern and local-rank arguments.
3. In this case t_{rs}=[bush(r+s)] has grade r+s+1 and forest factorial r+s+1. Hence D=(k+1)^2, and bᵀ det-column=(D+1)^−1 det((r+s+1)^−1). All integer inverses are the paid units forced by the assumed order. Implement an explicit helper `paidInv n (h : IsUnit (n:R))` via h.unit⁻¹, with cancellation simp lemmas, rather than postulating a field.
4. To show the Hilbert determinant is a unit, **avoid native expansion of the Cauchy closed form**. Prove one reusable Cauchy invertibility lemma over rings. Given x_i,y_j with all distinct differences inside each family and all x_i+y_j units, let q_j(X)=∏_{l≠j}(X+y_l). Let Q be their coefficient matrix in degrees <n, and V_x,V_{-y} the two Vandermonde evaluation matrices. Then V_{-y}Q is diagonal with entries ∏_{l≠j}(y_l−y_j), all units; V_x Q = diag(∏_l(x_i+y_l)) H for H_ij=(x_i+y_j)^−1. Both Vandermonde determinants are units by the standard product formula. Multiplicativity of determinants gives IsUnit(det H). This requires neither a field nor injectivity-implies-invertibility (false over general rings). In the sparse ceiling take x_i=i,y_j=j+1; for density moments use shifted y_j=D+j+1, and constant determinant factor. It also directly serves the saturated-clock proof.
5. Conclude contradiction with the zero determinant column. Native density corollary: the same tree determinant multiplied by c^j adds j leaves to the rooted-sum tree, producing exact moments on the support of b_i d_i. Apply the Cauchy-unit/rank-padding lemma to the Hankel moments, including the version with an extra C multiplier removing the zero clock. Keep the local count separate from stage-count claims.

## C. Native weighted-moment injectivity: two reusable algebra helpers and polarization

This is the difficult but purely polynomial part of sparse sufficiency. Use Mathlib `MvPolynomial` over an **arbitrary** commutative ring T with g! a unit. There is no need to develop custom polynomials with coefficients in a module: for the final quotient module M, take T=TrivSqZeroExt S M and embed m as (0,m). The scalar ring S embeds by `TrivSqZeroExt.inlHom`, and all paid units map. Opposite-module action can be supplied by restriction of scalars along MulOpposite.unop (commutativity ensures the central action); check existing Mathlib instances when compiling. Existing `TrivSqZeroExt.snd`, `snd_sum`, `snd_mul` extract coefficient vectors, and the ring itself is a CommRing. No coefficient multiplication between distinct module elements is needed.

### C1. Two diagonal polynomial lemmas

For different variables i,j, let merge be the index map sending i to j and fixing all others, and L=X_i−X_j.

* If rename merge f=0 then L divides f. **No univariate splitting or division algorithm required.** In the quotient by the principal ideal (L), the quotient ring hom q satisfies q∘rename merge=q, verified on coefficient and variable generators by MvPolynomial ring-hom ext. The two X variables are equal in the quotient. Thus q(f)=0, hence f∈(L), which is the required divisibility. This works over arbitrary rings.
* Multiplication by L is injective. The polynomial translation automorphism X_i↦X_i+X_j (others fixed), with inverse X_i↦X_i−X_j, sends L to X_i. The automorphism identities are again proved on C and X. Multiplication by X_i is injective by shifting the monomial exponent (use `coeff_monomial_mul` or coefficient expansion). Thus L is a regular element without assuming an integral domain. Products of such differences are regular by induction.

These are reasonable first isolated native gates and apply to other polynomial rank/clock arguments. They avoid the technicalities of separating one variable via the option/fin-successor polynomial equivalences.

Next prove differentiating a variable identification:
```text
pderiv z (rename g f)
   = Σ_{i:g(i)=z} rename g (pderiv i f).
```
For finite source variables, prove by the existing MvPolynomial induction on constants, addition and multiplication by X. Both sides satisfy the derivation product rule relative to rename; X reduces to the fiber indicator. Specialize to swaps to derive symmetry of the restricted partial derivatives when i,j lie in the same fiber. If symmetric f vanishes under a grouping g, the sum of these equal derivatives over any nonempty fiber is zero, and its fiber size is a paid unit (≤r≤g). Thus every restricted partial vanishes.

### C2. Symmetric diagonal-arrangement degree bound

Assume symmetric f on Fin r, with total degree <k(k+1), vanishing after every grouping Fin r→Fin k. If r≤k, an injective grouping gives f=0 immediately. Otherwise induct the number q of available labels from k to r. For any grouping into q+1 labels, the resulting h vanishes on each pair diagonal and has all first partials zero there, because each merged grouping factors through q labels. No grouping map needs to be surjective; only the actual nonempty fibers used in derivative cancellation matter.

Iterate over the finite set of unordered pairs of labels. Suppose h=P u where P is the product of previously processed pair differences squared. On the next diagonal L=0, rename P is a product of nonzero variable differences (possibly repeated or sign-flipped, but only the current unordered pair would vanish identically). Hence it is regular by C1. The zero value forces rename u=0, so u=L u₁. The derivative of this product on the diagonal then equals rename(P)*rename(u₁); it is zero, so u₁=L u₂. Accumulate L². At the end h is divisible by the square of the Vandermonde product.

For the degree contradiction, do **not** prove totalDegree(P*u)=totalDegree P+totalDegree u in a ring with zero divisors. The Vandermonde square is homogeneous of degree q(q+1); every monomial of its product with any polynomial has degree at least q(q+1). If totalDegree h is smaller, all coefficients vanish. Prove this using coefficient expansion/support of polynomial products or homogeneous-component API. The rename operation cannot increase total degree. Thus h=0 for every grouping, and the induction reaches the identity. This yields the sharp degree lower bound k(k+1).

### C3. Weighted moment map via unnormalized polarization

Use nested polynomials: outer variables a_i (amplitudes), coefficient ring MvPolynomial in Y_i (clocks). For source variables U_j, weight j+1, substitute
```text
U_j ↦ Σ_i C(Y_i^j) * X_i
```
using `MvPolynomial.eval₂Hom` with base C.comp C. The source polynomial G has weighted degree at most g<(k+1)^2. Split G only by ordinary factor degree r (support filter); each component maps to outer homogeneous degree r. Hence an identically zero k-atom image kills each component separately. No additional bidegree split is necessary.

For the component G_r, form the same image with r atom variables and take its outer coefficient at allOnes = Σ_i single i 1. The result f(Y) is symmetric: simultaneous permutations of the paired variables preserve the full substituted polynomial and allOnes. It has total degree ≤g−r. It is injective in G_r: a source monomial with multiplicities e_j gives a disjoint orbit of Y-exponent tuples, every such coefficient being the original coefficient times ∏_j e_j!, a paid unit. Prove this coefficient formula by expanding products over the finite slot type Σ_j Fin(e_j); assignments to r amplitude indices contributing allOnes are precisely bijections. Bijections preserving the j labels of a fixed exponent tuple correspond to the product of permutation groups of the fibers Fin(e_j), so their cardinal is ∏ e_j!. Only one chosen tuple per source monomial is needed for injectivity. This avoids normalized symmetrization and multinomial evaluation identities.

For any grouping α:Fin r→Fin k, replace the r clocks Y_i by X_(αi), and in the zero k-atom polynomial replace each k-amplitude by Σ_{αi=j} a_i. By collecting fibers, the **entire** r-atom substituted polynomial restricted to the grouping is zero. Coefficient extraction commutes with renaming the inner-clock coefficient ring (the existing MvPolynomial map/coeff map API). Thus f vanishes under every grouping. If r≤k use injectivity of a grouping; otherwise r≥k+1 and g−r<k(k+1), so C2 gives f=0. Polar injectivity returns G_r=0. Constants and k=0 are trivial. This is the full weighted moment-map injectivity theorem over arbitrary paid rings, including the square-zero coefficient ring.

## D. Sparse lower construction in actual finite tableaux

A native proof can avoid quantification over arbitrary stage counts throughout the induction. Work only with the universal depth-g dependency block, which is already sufficient mathematically.

### D1. Finite syntax and actual realization

Define dependent type Block k S g: origin at depth 0; for g+1, k child blocks of depth g and a vector of their incoming coefficients. Zero coefficients pad missing children. Define evaluation of a *literal* tree structurally on t:
```text
evalBlock leaf B = 1
evalBlock (u◂v) origin = 0
evalBlock (u◂v) (node a children)
  = evalBlock u (node a children) * Σ_α a_α evalBlock v (children α).
```
This is just the actual Φ recursion, with decreasing tree arguments. Prove rooted-sum and branch-list evaluation lemmas exactly as for Φ. Realize Block as a finite tableau by concatenating the k disjoint child blocks and appending a row using only their designated root stages. A recursive index type `Unit` at depth 0 and `Sum (Fin k × ChildIndex) Unit` at depth g+1 simplifies the block matrix. Reindex to Fin using child offsets α*s_g+index and final root k*s_g; this makes lower triangularity immediate. Each row has at most k nonzeros by construction. The same matrix realizes all literal tree evaluations, by tree induction. This is not a second definition of RK order; it is a construction syntax with a proved adapter.

Use the existing finite literal-tree enumeration from the repository if available; otherwise enumerate order-bound actual syntax recursively using leaf and pairs of positive orders summing to the target order. The bounded set of literal trees through grade g is finite even without taking rooted-tree isomorphism classes. Duplicates of elementary weights are harmless.

### D2. Strong span induction using multilinearity rather than module-valued stage identities

Let V_g be the S-span of all root-profile columns of depth-g blocks in the finite profile coordinate space (trees of grade≤g). Prove inductively that every exact-flow moment column (v_grade/F_t)_t lies in V_g; equivalently each basis column supported at one grade, with entries 1/F_t there and zero elsewhere, lies in V_g. For g=0 use the origin, and for g>0 paid g! also pays (g−1)!.

A clean native replacement for the slotwise identity induction is an explicit **k-linear extension of the root profile map**, at each fixed vector a of root coefficients. For a tree t with list of root branches u_ℓ, expand the product of sums over assignments α:Fin(length branches)→Fin k. In each assigned slot j, consolidate the branches into one rootedSumList t_j of the children assigned there. Its grade is at most g−1 (the total child grades are the parent grade minus the number of children). For empty assignment use leaf. Define that term, for arbitrary predecessor profile columns w_j, as
```text
(∏_ℓ a_(αℓ)) * (∏_{j:Fin k} w_j(t_j)).
```
The finite sum is linear separately in every profile column—even though the original products of tree weights were nonlinear—because each slot appears precisely once. On actual root profiles this equals evalBlock by the rootedSumList lemma, including empty branches (leaf weights are one). It also equals the usual exact-profile root formula on exact curve child columns.

By induction the exact child curve columns (X_j^grade/F_t) are in V_(g−1). Multilinearity, or repeated span_induction in each slot, puts the resulting root-profile column in V_g for every choice of a_j,X_j in S. This eliminates the need to formalize arbitrary module-coefficient stage identities separately. A small custom separately-linear span lemma may be easier than constructing a full MultilinearMap API object.

Now take M = profile-space/V_g. Let T=TrivSqZeroExt S M. The exact replaced root formula in each tree coordinate is a weighted polynomial P_t(U) using U_j for the jth atomic moment, each root child u contributing U_(grade u)/F_u. The sum G(U)=Σ_t inr(image of coordinate basis e_t)*P_t(U), with scalar coefficients embedded in T, vanishes under k-atom substitution at every scalar a,X in S by the span conclusion. It has weight≤g. To turn grid vanishing into polynomial zero, prove the finite multivariable interpolation lemma: if each variable degree≤g and values vanish on {0,…,g}^N, the polynomial is zero. In one variable the Vandermonde determinant of the integer grid is a unit; iterate over variables by univariate coefficient splitting (Mathlib MvPolynomial option/fin successor equivalences) or tensor interpolation. This uses only paid low integer units, holds with T coefficients, and evaluations need only the base S grid mapped into T.

Then C3 gives G=0. Substitute U_j=X^(j+1)/(j+1), obtaining Σ_t inr(e_t mod V_g) X^grade/F_t=0 as a one-variable polynomial. Extract each coefficient and apply snd to get each exact grade basis column in V_g. This closes the strong span induction. There is no field duality, no characteristic-zero argument, and no hidden inverse of a higher tree factorial.

### D3. From spans to actual sparse methods and exact order

For p≤D with p! a unit, choose g=p−1 if p=D, otherwise g=p<D. Use moments v_j=1/(j+1) for j<p, and v_p=0 when the extra grade is included. A sum-of-profile-columns span witness consists of finitely many actual blocks and scalar coefficients; concatenate them disjointly and place those coefficients on their root output weights. Actual order conditions follow from the forest-factorial identity and moment values. If p<D the extra bush of grade p has zero elementary weight, so the denominator-cleared error is −1 in a nonzero ring (no need for (p+1)! a unit); if p=D the native upper theorem rules out higher order. The k=0 origin case is separate.

The initial native theorem can construct coefficients directly in any paid ring. The stronger universal statement follows by applying it to `IsLocalization.Away (p! : ℤ)` (or the corresponding localization ring) and specializing along the canonical hom given IsUnit(p!:R). No need for fraction arithmetic in the core proof. Row sparsity survives specialization, and exact-order guard survives in every nonzero ring.

For an explicit finite construction algorithm, parameterize every depth-g block by its finite edge variable set. Each root coordinate is a polynomial of degree≤g, so the same integer grid interpolation shows the entire profile span is generated by finitely many integer blocks. Smith normal form over ℤ localized at p! is then an algorithmic optional appendix, not part of the existence formalization. Do not kernel-enumerate the enormous grid for general k,g.

## E. Suggested serial compiler priorities

1. A1 root-branch identities, paidInv helper; A2 raw closure and A3 generic binomial elimination. These are useful ring-native lemmas regardless of sparse sufficiency.
2. B Cauchy-unit factorization and determinant readout, sparse upper ceiling and density. This yields the native upper half at all k.
3. C1 diagonal ideal and regularity helpers, derivative rename identity; C2 diagonal-square lemma.
4. C3 polarization map (finite slots, coefficient support) and grid interpolation. Keep the polynomial proof separate from RK.
5. D block realization and multilinear root-span induction; localization specialization and exact-order guard.

Each file should use module style and only the needed public imports. No compiled claims until the isolated lease and actual Lean check; no duplicate public source or consumption of the SDIRK compiler slot. The mathematical proofs and exact replays are already peer-audited; this architecture intentionally prioritizes reusable compact native algebra over gigantic brute-force certificate files.
