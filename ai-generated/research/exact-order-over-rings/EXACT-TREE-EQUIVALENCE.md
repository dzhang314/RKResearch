# Exact rooted-tree equivalence and restricted ODE classes

For the sharper field and reduced-ring bound, see [sharp ERK detection grade](SHARP-EXPLICIT-DETECTION.md). The older general triangular-ring estimate below still applies without reducedness.
Written proofs and exact arithmetic checks, not Lean certificates. These results concern equality of elementary weights, not ordinary order or stage minima unless explicitly stated. Earlier weaker results included for proof dependencies; the triangular arbitrary-ring bound supersedes the generic field-only detection bound for triangular methods.

### Exact all-tree equivalence of RK tableaux can be tested by partition refinement over any field

This is a useful complement to the preceding exact diagonal-conversion work: there is no need to enumerate exponentially many rooted trees or to appeal to a generic polynomial ideal when checking complete elementary-weight equivalence of two finite tableaux over a field. It also supplies a canonical stage-merging operation for DIRK and SDIRK.

Let A and A' be the two tableau matrices, and form the block diagonal M=diag(A,A') of size N=s+s'. Let W=(b,-b') be the signed output row. The stage-vector elementary weights satisfy Φ(bullet)=1 and Φ([t1,...,tk])=(MΦ(t1))⊙...⊙(MΦ(tk)), where ⊙ is coordinatewise multiplication.

Start with a single block of all N stage indices. At each step split each existing block according to the tuple of row sums Σ_{j in C} M_ij, over every current block C. Continue until there is no split. This requires at most N-1 strict refinements. The two tableaux have identical elementary weights for **every rooted tree** if and only if the signed output weight sum Σ_{i in C} W_i is zero for every final block C. No assumptions on clocks, weights, characteristic, or invertibility of factorials are necessary. The procedure uses polynomially many exact field operations, with O(N³) elementary arithmetic operations by recomputing all block sums each round (plus equality grouping), and O(N²) dense storage.

Proof: The linear span S of all stage tree vectors is a unital subalgebra of K^N for coordinatewise multiplication. A product of two rooted-tree vectors is the stage vector of the tree obtained by merging their roots; MΦ(t) corresponds to adding a new unary root. Thus S is also M-invariant. Every unital subalgebra of K^N is exactly the space of functions constant on the equivalence classes of indices not separated by its elements. Indeed, for a given class and each other class choose a separating v∈S. Normalize v by subtracting its value on that other class and dividing by the nonzero difference of values on the two classes. Multiplying these factors gives the indicator of the chosen class. This uses field inverses only, and works even for finite fields. Hence S is described by a partition whose block-indicator vectors belong to S. M-invariance says precisely that row sums into each block are constant within every block. Conversely any stable partition defines an M-invariant unital coordinatewise algebra and so contains S. The iterative algorithm obtains the coarsest stable partition: inductively every stable partition refines the current partition. Thus its block-constant space is S itself. Equality of all elementary weights is exactly W annihilating S, which is the stated block-sum test.

A stage quotient can also be formed for a single tableau: set Abar_CD = Σ_{j in D} A_ij for any i in C and bbar_C=Σ_{i in C} b_i. The quotient has identical all-tree output weights, by induction on tree structure. If A is lower triangular, order blocks by their smallest original stage index. Use the first stage of each block to evaluate its block row, so no later block contributes, and the diagonal entry equals the original diagonal of this earliest stage. In particular ERK, DIRK, and prescribed-common-diagonal SDIRK classes are all preserved by quotienting. This stage quotient is canonical up to block ordering. It is not asserted to be a minimal all-series realization when unobservable blocks or output cancellations exist.

An elementary finite detection grade also follows without enumerating trees. Start with Φ(bullet). Maintain a basis of tree vectors and, if their span is not invariant under M and coordinatewise products, add a unary-root or root-merged basis vector outside the span. If all M-images and all pair products of basis elements lie in the span, bilinearity and induction imply it contains all tree vectors. At most N-1 additions are needed. The largest grade starts at 1, becomes at most 2 after one addition, and each subsequent maximum grade L≥2 becomes at most max(L+1,2L−1)=2L−1. Thus for N≥2, equality on all trees through grade 1+2^(N−2) implies full all-tree equality. The algorithm itself does not enumerate that grade: it needs only a polynomial number of vector/matrix operations and produces a distinguishing tree as a compact shared expression if the output test fails. The bound concerns full-series equivalence, not the ordinary order of either method.

Over arbitrary rings, stable partitions still give valid quotient constructions and sufficient equality tests. The converse proof specifically requires the field property (or unit-separating stage vectors); it must not be claimed over general rings. A simple obstruction: in R=k[ε]/(ε²), two coordinates can differ only by ε in a unital subalgebra, so they cannot be separated by an indicator. This is consistent with the distinction between nilpotent and unit coefficients.


---

### Canonical *minimal* all-tree realization over integral domains, and exact common-diagonal obstruction

The preceding field partition-refinement theorem has a stronger consequence. After stage merging, remove all blocks unreachable from a nonzero output weight. The resulting tableau is unique up to permutation and has the minimum number of stages among every tableau realizing its full elementary-weight sequence. This extends to every integral domain without requiring its coefficients to be units; the algorithm itself uses only addition and equality checks. The usual real irreducibility result is known: John Butcher's 2010 paper, https://jnaiam.org/wp-content/uploads/2024/02/B-series-and-B-series-Coefficients.pdf (section 4), describes equivalence by removal of duplicate and irrelevant stages and the elementary-weight characterization. Do not claim novelty for that result. The contribution here is a short algebraic proof, arbitrary-characteristic/domain formulation, and exact diagonal consequence.

Proof: Merge the stable blocks as in the preceding argument. In the quotient, stage signatures are distinct: a stage signature is the full list of its stage-tree vectors' entries. Draw an edge i→j whenever A_ij≠0; retain precisely stages reachable from an i with b_i≠0, including i itself. Retained rows have no nonzero coefficients leading outside the retained set. Thus deletion of other stages preserves all retained stage weights, and they remain pairwise distinct.

For two such trimmed quotients with the same full output elementary weights, take the stable partition of their disjoint union. Every block contains at most one stage from each quotient, by distinctness of stage signatures. Equal output weights imply the signed output sums vanish in every block. Consequently each stage with nonzero output weight has a unique matched stage in the other quotient, and their output weights agree. From a matched pair of stages, row-sum stability implies that any nonzero edge to a stage in one quotient has a corresponding edge to a matched stage in the other, with equal coefficient. Induct on graph reachability. Every retained stage is matched, and all entries of the two matrices and output vectors agree under the resulting bijection. This proves uniqueness, and since every realization reduces to this same quotient, its stage count is minimal. The zero series allows an empty quotient; consistent tableaux always retain at least one stage.

The proof for a field uses the preceding argument's indicator argument. For an integral domain, embed in its fraction field: equality of row sums and output sums is reflected, so the entire reduction and uniqueness proof descends to the original domain. No actual division occurs in the reduction algorithm, and no factorial inversion is needed.

For a DIRK source, merging stages and trimming preserves lower triangularity. The diagonal of each merged block comes from its earliest stage. Hence there exists a finite exactly all-tree-equivalent common-diagonal gamma tableau over an integral domain **if and only if every diagonal of the trimmed canonical quotient is gamma**. Necessity follows from uniqueness and preservation of the common diagonal under quotienting; sufficiency is the canonical quotient itself. It also realizes the exact minimum stage count within that subclass. This removes the distinct-clock and nonzero-weight hypotheses from the earlier marked-tree converse over fields/domains, replacing them by a direct test on the actual observable, distinct stage quotient. The same conclusion holds for ERK by taking gamma=0. It concerns full elementary-weight equivalence, not finite order.

### Reduced-ring componentwise criterion, with explicit obstruction over nonreduced rings

For arbitrary reduced commutative rings, two tableaux have equal all-tree weights iff their reductions modulo every prime ideal have equal canonical quotients over those integral domains (or their fraction fields). This is because the intersection of prime ideals is the nilradical, which is zero. In a reduced ring with finitely many minimal primes it is enough to check those finitely many quotients. One cannot in general insist on one global permutation of stages: different factors can identify stages differently.

For a finite product of integral domains and a prescribed common diagonal gamma, the minimum full-series stage count in the common-diagonal class is exactly the maximum of the respective component minima, if every component admits a realization. Pad the shorter component tableaux with unreachable dummy stages of the specified diagonal, then take the product entrywise. Every global realization restricts to a component realization, so this maximum is also necessary. Zero-series components can be padded entirely by dummy stages.

The exact direct-ring partition test can fail in a nonreduced ring even for a consistent tableau. Take R=k[ε]/(ε²) with char(k)≠2, A=diag(0,ε,2ε), b=(2,−2,1). It has three distinct clocks, and every output weight is nonzero. It is exactly equivalent in all elementary weights to forward Euler: bullet weight equals 1, order-two weight is −2ε+2ε=0, and every tree with at least three vertices has stage weight equal to the (|t|−1)-th power of its stage diagonal, hence zero. The partition refinement separates all three stages, none is unreachable, yet the one-stage Euler realization exists. This gives a concrete regression test for why integral-domain canonical minimality cannot be applied to arbitrary coefficient rings.


---

### Finite universal test for exact RK all-tree equivalence over arbitrary rings, including nonreduced rings

A useful extension of the field partition theorem survives the dual-number counterexample: for each fixed pair of stage counts there is a finite, effectively constructible list of rooted trees whose elementary-weight equality is equivalent to full equality over *every* commutative unital coefficient ring. The list and a certificate depend only on the stage counts, not on the ring or particular coefficients. The proof works with integral polynomial coefficients, so specialization introduces no denominators.

Let N be the combined stage count. Work initially over the universal polynomial ring U=Z[x_ij:1≤i,j≤N], with generic N×N matrix X. The stage vector of a tree is polynomial in the x_ij. Start with the singleton set {1}, the stage vector of the one-vertex tree. Maintain a finitely generated U-submodule L of U^N, with generators that are actual tree vectors. If any X-image of a generator or coordinatewise product of two generators lies outside L, add that new tree vector (unary-root extension or root merger). Otherwise stop.

Every addition strictly enlarges L. By Hilbert's basis theorem U is Noetherian, hence U^N is a Noetherian module and this process terminates. At termination closure under X and products of generators implies closure under X and all products by U-linearity and bilinearity. Consequently L contains every tree vector, by structural induction. Moreover every generator-closure relation can be retained explicitly as a linear combination of the finite list with coefficients in U. Membership and representations are algorithmically decidable by module Gröbner basis over the integer polynomial ring (strong Gröbner basis; rational coefficients alone would not suffice). The complete list plus closure relations is a finite independently checkable certificate consisting only of polynomial identities.

For any commutative unital ring R and any N×N matrix M, specialize x_ij to M_ij. The certified relations remain valid, and every stage-tree vector is in the R-span of the same specialized list. For two tableaux take M to be their block-diagonal stage matrices and W their signed output row. If W annihilates every tree in the list, it annihilates every tree. The reverse implication is immediate. The generic ring can be made smaller by restricting X to block diagonal or relevant triangular shape; nothing in the proof requires factorial inverses, finite cardinality, reducedness, or Noetherianity of the eventual coefficient ring.

This provides a uniform finite test (and a finite grade bound, namely the maximum grade of the constructed list) even for non-Noetherian coefficient rings. The abstract proof does not give a useful explicit all-N grade estimate or practical complexity, and a generic polynomial computation may be very expensive. It is distinct from the field's explicit bound and fast partition algorithm. It does, however, show that a failure of partition completeness in a nonreduced ring is not evidence that infinitely many tree tests are required at fixed stage counts.

### Explicit finite bound over Artinian rings

For a particular coefficient ring R of finite module length ℓ=length_R(R), the same closure-generation algorithm works directly, with at most (N−1)ℓ strict additions: R^N has length Nℓ and the initial submodule R·1 has length ℓ. As before, the first addition has grade at most 2, and each later addition from grade bound L≥2 has grade at most 2L−1. Thus if N≥2 and ℓ≥1, equality through grade 1+2^((N−1)ℓ−1) suffices for full equality. The field case ℓ=1 recovers the earlier bound. Over a finite ring membership can be checked by finite module enumeration, and over a finite-dimensional algebra over a known field by linear algebra. The exponential grade bound is worst-case and not a claim of sharpness. No actual stage-count minima change.

A useful small-size check: for N=2 the universal certificate is simply the bullet and the two-vertex chain. Write c=X1, with entries c1,c2, and let q=x11−x21+c2. Then (Xc)_1−(Xc)_2=q(c1−c2), so Xc=q c+((Xc)_2−q c2)1. Also c⊙c=(c1+c2)c−c1c2·1. These certify closure of span{1,c} over every ring. Consequently full equivalence for a combined two-stage matrix can already be tested through grade 2 with no ring hypothesis.

### A reduced, connected ring where global canonical stage matching fails

The earlier componentwise criterion is necessary even beyond literal products. Let R=k[x,y]/(xy), with characteristic of k not 2. R is reduced and connected (its two affine-line components intersect at the origin). Consider two consistent two-stage DIRK tableaux, each with b=(1/2,1/2), and A=diag(x,y), A'=diag(x+y,0). For any tree of grade n≥2 their elementary weights are respectively (x^(n−1)+y^(n−1))/2 and (x+y)^(n−1)/2, which coincide because xy=0. Bullet weights both equal 1. Yet their distinct stage signatures are not globally matchable by a permutation: x, y, x+y, 0 are pairwise distinct in R. Both tableaux are already minimal, since modulo (y) the two distinct stages have nonzero weights, and the integral-domain theorem gives a two-stage lower bound. Thus there can be multiple globally nonisomorphic minimum realizations even over a connected reduced ring. The field/domain theorem does not merely fail because of idempotents or nilpotents.


---

### Explicit uniform all-tree equivalence grade over arbitrary rings for triangular RK matrices

The preceding generic-ring Noetherian argument can be replaced completely by an elementary explicit bound for ERK, DIRK, and SDIRK. For two triangular tableaux with N total stages over any commutative unital ring, N≥2, equality on all rooted trees through grade **1+2^(N−2)** implies equality on every rooted tree. This is the same bound previously proved only over fields. It requires neither domain assumptions nor finite module length, and no polynomial ideal algorithm.

Stronger universal spanning statement: define tree families T_1={bullet}; recursively T_n consists of T_(n−1), every tree formed by adding a unary root to a member, and every tree formed by merging the roots of two members (discard duplicates). Then for every n×n lower triangular M over every ring R, the R-linear span of the stage vectors of T_n contains the stage vector of every rooted tree. T_2 contains just bullet and the two-vertex chain.

Proof by induction on n. Write π for projection onto the first n−1 coordinates, and M_0 for the principal (n−1)×(n−1) matrix. Lower triangularity gives πM=M_0π and π commutes with coordinatewise multiplication. By induction, the stage vectors of T_(n−1) projected to the first n−1 coordinates span the full stage-tree module there. Let G be the list of their lifts (their actual stage vectors for M), and let L be the span of G, all vectors Mg for g∈G, and all g⊙h for g,h∈G. These are precisely vectors from T_n.

Each added vector has projection in the span of the projections of G. For each addition choose a corresponding linear combination of G, and subtract it. The resulting residual lies in R e_n, the last-coordinate axis. Thus L is also generated by G and a finite list of these last-coordinate residuals. This axis is preserved by M (M e_n=M_nn e_n), and multiplying a residual coordinatewise by any vector simply multiplies it by that vector's last entry. Therefore the M-image of every residual and every product involving a residual lies in L. By construction the M-images and pair products of G also lie in L. So L is M-invariant, closed under coordinatewise products, contains 1, and by tree induction contains every stage vector. This proves the claim without division or Noetherianity; the inductive proof also constructs span relations if desired.

If L_n is the largest grade in T_n, then L_1=1, L_2=2, and L_n≤max(L_(n−1)+1,2L_(n−1)−1)=2L_(n−1)−1 for n≥3. Hence L_n≤1+2^(n−2). Apply to the block-diagonal union of the two triangular matrices and signed output row, which annihilates the entire tree module if it annihilates T_N. This makes the finite equivalence test uniform across exactly the three matrix classes under consideration. For arbitrary nontriangular matrices over rings, the prior universal Noetherian certificate remains valid, without this explicit grade bound.

### Exponential distinguishing grades really can be necessary, even for rational ERK

A polynomial-in-stage-count universal grade bound is impossible even when comparing consistent explicit tableaux to forward Euler over the rationals. The following simple recursive construction shows why the newly obtained exponential upper bound is qualitatively appropriate.

Begin with a single Euler stage (A=[0]) and row v_0=(1). Let L_0=1 be the first tree grade at which v_0 applied to the stage-tree vector is nonzero. At recursion k→k+1, retain all earlier A rows and append two strictly lower triangular stage rows with coefficients +v_k and −v_k on the existing stages, respectively. Extend v_k to the new stage dimension as needed, and define the new output contrast row
v_(k+1)=−2 e_1^T+e_(n+1)^T+e_(n+2)^T,
where n is the old stage count and stage 1 is the original Euler stage.

For the bullet, v_(k+1)·1=0. For a rooted tree having r≥1 children t_1,...,t_r, the old Euler stage has zero stage weight and the two new stages have products of ±v_k Φ(t_i). Thus
v_(k+1) Φ([t_1,...,t_r])=(1+(-1)^r)∏_i (v_k Φ(t_i)).
The formula holds exactly over ℚ. Every odd number of children contributes zero. Every even number requires at least two children, each of grade at least L_k, before a nonzero contribution is possible. Conversely take two copies of a grade-L_k tree witnessing nonzero contrast, and the new contrast is twice its square, hence nonzero. So the exact first distinguishing grade satisfies L_(k+1)=1+2L_k, giving L_k=2^(k+1)−1. The current tableau has n_k=1+2k stages.

For each k≥1 use output b=e_1^T+v_k. It is consistent since v_k·1=0, and its full elementary-weight sequence agrees with forward Euler through grade L_k−1 but fails at grade L_k. The source is still only order one in the ordinary sense (its second-order condition fails, like Euler); this is an all-series comparison, not a high-order RK construction. Counting the one Euler stage on the comparison side, the combined stage count is N=2k+2, so the first differing grade is exactly 2^(N/2)−1. All coefficients are integers. The same argument works over fields of characteristic other than two, since the doubled squares are always nonzero.

This provides a lower bound exponential in the stage count on the worst-case grade for equivalence, complementing the uniform upper 1+2^(N−2). It does not preclude polynomial-time equivalence testing by partition refinement over fields, since the algorithm operates on compact representations rather than enumerating all trees through the first differing grade.


---

### Stronger exponential equivalence lower bound and exact blindness on polynomial-state ODE classes

The previous signed two-stage construction generalizes to r-th finite differences. Choosing r=3 improves its exponential base from sqrt(2) to cube-root(3), and gives a direct bridge to the tree-type classification and accuracy measures. The constructed perturbations can be exactly invisible not merely through a large tree grade, but on every nonautonomous ODE polynomial in the state of degree less than r, even with arbitrary time dependence.

Let v_0 be the output row selecting an existing Euler stage (the first row of any ERK), so its first nonzero tree grade is L_0=1. At recursion k→k+1, append r new explicit stages with rows j v_k on the prior stages for j=1,...,r. Write e_j for the corresponding new stage selector, with e_0 denoting the original Euler stage. Define
v_(k+1)=Σ_(j=0)^r (-1)^(r−j) binom(r,j)e_j.
The sum of coefficients of v_(k+1) is zero. For a rooted tree whose root has m children t_i, its contrast is
v_(k+1) Φ([t_1,...,t_m]) = S_(r,m) ∏_i (v_k Φ(t_i)),
where S_(r,m)=Σ_(j=0)^r (-1)^(r−j) binom(r,j)j^m. For the bullet, interpret j^0=1, including j=0. This follows because the Euler row is zero and the new rows are scalar multiples of v_k.

The standard finite-difference identities are S_(r,m)=0 for 0≤m<r and S_(r,r)=r!. Hence over any nonzero commutative unital ring with r! invertible, the first nonzero contrast occurs at exactly L_(k+1)=1+rL_k: every nonzero term needs ≥r children, each of grade ≥L_k, and r copies of a minimal witnessing tree produce r! times a nonzero unit power. The witness coefficient is a unit inductively, starting at 1.

Thus L_k=1+r+...+r^k=(r^(k+1)−1)/(r−1) for r≥2, and the added stage cost is rk. Using the Euler baseline, the two-method combined stage count is N=2+rk. At r=3 the exact first differing grade is (3^(k+1)−1)/2, exponential base cube-root(3)≈1.44225 per stage, stronger than the previous sqrt(2)≈1.41421. Among constant integer choices of r≥2, r^(1/r) is maximized at 3. This is not an optimality claim across all tableaux.

The perturbation need not be attached only to Euler: given any existing ERK tableau and output b, append these stages and change the output to b+v_k (extending old b by zeros). The original tableau and new one agree through grade L_k−1, and differ at L_k. All old stage rows are untouched. Therefore an arbitrarily selected accuracy benchmark method can have a nearby-in-formal-grade but globally distinct exact tableau with the same ordinary order and any prescribed finite initial tree defects, by choosing k sufficiently large. This is an exact algebraic construction, not a numerical closeness guarantee or a new minimal-stage upper bound.

### Stronger invisibility result: exact nonlinear-degree restriction, not just formal order

For any k≥2, the final appended rows jv_(k−1) have zero row sum. All their clocks are therefore the initial time t, the same as the original Euler stage. In exact arithmetic, denote by d the linear combination of previous derivative stages specified by v_(k−1). The final output contrast in the actual one-step update is
h Σ_(j=0)^r (-1)^(r−j) binom(r,j) f(t,y+j h d).
If f(t,y) is a vector-valued polynomial in y of degree <r, the expression vanishes identically by the r-th finite difference identity, regardless of d, h, y, or time dependence. No smoothness in t is required for this exact step identity. The modified ERK step is literally identical to the baseline method on the whole degree-<r state-polynomial class, not merely through a finite Taylor order. The construction is algebraic and valid over any ring in which the polynomial evaluations make sense. Floating-point arithmetic can break the cancellation, so this is not a finite-precision equality claim.

On the rooted-tree side, for k≥2 every potentially nonzero child has grade ≥L_(k−1)≥3 and thus is nonleaf. A nonzero root contrast consequently has at least r nonleaf children, recursively requiring the branching pattern imposed by earlier lifts. This aligns directly with the classification of nonautonomous polynomial-state ODEs by nonleaf child count. For r=2, the perturbation is invisible on nonautonomous affine-linear systems; for r=3, even all quadratic-state systems; for r=4, all cubic-state systems, while a degree-r autonomous field can expose the first distinguishing full tree. The tree distinction does not imply that every degree-r ODE exposes it.

This exposes a useful limitation for accuracy benchmarking: adding more parameter variations or even structurally disparate problems within a fixed state-polynomial degree cannot reveal such exact nonlinearity-specific defects. It also offers a synthetic test of whether a proposed intrinsic error score recognizes high-grade defects that are invisible on a restricted ODE class. It does not overturn the existing empirical scorecard, whose principal-vector and relative-defect measures are designed for nominal leading order; the perturbation can intentionally begin beyond those grades.


---

### Exponential distinguishing grades over every nonzero coefficient ring, including F2

The prior contrast construction works over fields larger than F2, but leaves F2 and rings where every lambda(1-lambda) is nilpotent uncovered. A universal three-stage recursion removes this caveat. It has integer coefficients and gives the *exact* first distinguishing grade 3·2^k−2 with 1+3k explicit stages. The witness has value 1 in every nonzero commutative unital ring, so no division or nonnilpotence assumption is needed.

Begin with A=[0], contrast v=e1, whose first nonzero tree grade L is 1 and witnessing value is 1. For an old explicit tableau with n stages and contrast v, append stage P with row v. Define w=e_P−e1, extending rows by zeros as necessary. Then w·Phi(bullet)=0, and for a nonleaf tree with children t_i, w·Phi(t)=product_i v·Phi(t_i). Thus the first nonzero grade of w is L+1, via a unary root above the old witness, with value 1.

Now append Q with row w and S with row v+w. They are valid strictly lower triangular rows because they only refer to earlier stages. Define the new contrast v'=e_S−e_P−e_Q+e1. It vanishes on the bullet. For any nonleaf root with r children, writing x_i=v·Phi(t_i) and y_i=w·Phi(t_i), its value is
product_i(x_i+y_i) − product_i x_i − product_i y_i
= sum over nonempty proper subsets I of {1,...,r} of product_(i in I) x_i product_(i not in I) y_i.
Every nonzero summand requires at least one child of grade at least L and another of grade at least L+1. Consequently every tree below grade 2L+2 has zero contrast. Take an old witnessing tree t of grade L and its unary extension u of grade L+1. On the two-child root [t,u], the cross term x_t y_u is 1 and x_u y_t is zero. Hence the new witness has value 1 and exact grade 2L+2. Inductively L_k=3·2^k−2 and s_k=1+3k.

For k≥1, choose b=e1+v_k; then its consistency equation holds, and its elementary weights agree with forward Euler through grade L_k−1 and differ at exactly L_k. Both tableaux are ordinarily only order one, not high-order constructions. Combined stages N=2+3k, so the first differing grade is 3·2^((N−2)/3)−2. In particular no polynomial universal distinguishing-grade bound can hold even over F2 or the smallest finite rings. In fields with more than two elements the prior faster two-stage construction remains stronger.

Independent exact binary replay used shortest-weight closure of all reachable forest vectors (empty forest = all-ones, adjoining trees = bitwise AND, conversion of a forest to a single-child forest = A times its vector). For 1, 4, 7, 10 stages, minimum distinguishing grades were 1, 4, 10, 22, exactly as predicted, with 2, 5, 8, 11 reachable forest vectors respectively. Written proof plus exact small-case replay, not Lean certification or a literature novelty claim.


---

### Sharp linear detection grade for all time-dependent affine-linear ODE order conditions

The recent all-tree equivalence work established an exponential universal detection grade for triangular RK tableaux over arbitrary commutative rings. The order-condition classification distinguishes caterpillar conditions, corresponding to nonautonomous affine-linear ODEs. For this restricted family there is a sharper result: checking through grade N suffices for equality on every caterpillar tree for two triangular tableaux with N combined stages over any commutative unital ring. For ERK the sharp bound improves to N−1. These are detection grades, not ordinary minimum stages.

Permit chains, bushes, palms, and the bullet within the inclusive caterpillar class: each node may have arbitrarily many leaf children but at most one nonleaf child. With A the RK matrix, C=diag(A·1), and 1 the all-ones vector, the set of these tree stage vectors is exactly the set of words in A and C applied to 1. Each multiplication by A adds a unary root; multiplication by C adds a leaf at the root. The bullet is the empty word. Every word of length l corresponds to a caterpillar of grade l+1. Conversely, recursively constructing the caterpillar root from its sole nonleaf child (if any) and leaves gives a word of that length. 

Ring theorem: for any n×n lower-triangular A and diagonal C, the R-span of words in A,C of length ≤n−1 applied to 1 contains every word applied to 1. Prove by induction. For n=1 immediate. Let G be vectors of all words of length ≤n−2, and let L be the span of G, AG, CG. Projection to first n−1 coordinates commutes with A and C. By induction every projected addition lies in the span of projected G. Subtract a corresponding combination of G from each added vector, leaving a residual supported only in the last coordinate. L is generated by G and these residuals. A and C preserve the last-coordinate axis and act on it by scalar multiplication, so they preserve the span of the residuals. Their actions on G are in L by construction. Consequently L contains 1 and is invariant under both matrices. No division, field rank, or Noetherian assumption.

For two tableaux use their block-diagonal A,C and signed output row (b_1,-b_2). If it annihilates every caterpillar through grade N, it annihilates all words. Over fields the same bound also holds for nontriangular A by dimension stabilization of the reachable linear subspace; triangularity is what extends it to arbitrary rings.

For ERK, the two block-first coordinates have identical zero A rows and C entries. All word vectors agree at these coordinates. Merge the duplicated stage, summing signed output weights there and adding the corresponding A-column coefficients wherever they both occur. Order the shared stage first, followed by remaining first-block and then second-block stages. The reduced matrix is still strictly lower triangular, with C the row-sum diagonal, and preserves all tree vectors under coordinate duplication. This reduces the dimension to N−1. The same merge applies to two strict SDIRK tableaux if their common diagonals coincide (both first rows represent the same scalar multiple of their respective stage, and the merged row retains that diagonal).

### Both detection bounds are best possible

DIRK: for any N≥2 take rational clocks c_j=j/(N−1), j=0,...,N−1. Each of two tableaux has diagonal A with entries the clocks of one parity of j; outputs use corresponding binomial weights binom(N−1,j)/2^(N−2), so b≥0 and both methods are consistent. All tree stage weights at a diagonal stage equal c_j^(grade−1), by induction. The signed output difference is, up to sign, the (N−1)-st finite difference on equally spaced nodes. It vanishes for powers through N−2 and is nonzero at N−1. Thus the first differing grade is exactly N, even with b≥0 and clocks in [0,1]. This proves sharpness for DIRK and unrestricted matrices over Q.

ERK: take the one-stage Euler method and an n-stage explicit chain with A_(i,i−1)=1 for 2≤i≤n and other entries zero, with output b=e_1+e_n−e_(n−1). Here n≥2 and N=n+1. A stage i in this chain evaluates the elementary weight as 1 if tree height (counting vertices) is at most i, and 0 otherwise. Induct since every nonleaf root applies predecessor selection to every child. The n-th and (n−1)-st stage weights coincide through grade n−1; their first difference is the tall tree with n vertices. Therefore the two consistent methods agree on every tree of grade <n and differ at n=N−1, proving sharpness (allowing signed b). For n=2, b=e_2, so this case is positive as well.

For ERK/DIRK, comparing all time-dependent affine-linear order conditions requires only linearly many grades, despite an exponential first-difference bound for unrestricted trees. A compact verification over a field uses successive reachable spans generated by A,C; it never enumerates the exponentially many caterpillars.


---

### The sharp caterpillar grade bound is also a complete exact one-step test, not merely a Taylor-series statement

The preceding theorem establishes that two triangular methods over arbitrary commutative rings need only check all inclusive caterpillar conditions through grade N (combined stages), or N−1 for ERK. A stronger practical consequence over any field is that this is equivalent to exact equality of their actual one-step maps on every time-dependent affine-linear system. The two methods may have discontinuous or arbitrary time dependence, provided evaluations at stage times are defined and the linear stage systems have unique solutions. No smoothness, convergence of a formal series, or small step is required.

Proof of sufficiency: combine the tableaux into block-diagonal A,C and signed output row β. Let V be the span of all words in A,C applied to 1. By the preceding finite detection theorem, β annihilates V. Both A and C preserve V. For any clock value λ occurring in the finite tableau, its stage selector E_λ is a polynomial in C by Lagrange interpolation on the distinct clock values. This holds over every field, including finite fields, because distinct elements have invertible differences. Therefore V is invariant under each E_λ. Let the ODE be y'=M(t)y+g(t) on F^d at start (t,y) and step h. The combined stage derivative equations are

  K = G + D(1⊗y) + h D(A⊗I_d)K,

where G is the stacked g(t+hλ) values and D=Σ_λ E_λ⊗M(t+hλ). The right-hand forcing lies in V⊗F^d, since it is a sum of E_λ1⊗[g(t+hλ)+M(t+hλ)y]. D and A⊗I_d preserve this same subspace. If the combined stage system is invertible, its restriction to the finite-dimensional invariant subspace is injective and hence surjective, so the unique K lies in the subspace. The step difference h(β⊗I_d)K is zero. This proof is exact linear algebra and does not require a power-series expansion. For h=0 equality is immediate.

This also works for arbitrary nontriangular RK over a field, using the field reachability proof of the grade-N bound. For ERK the stage equations are always invertible. For DIRK and SDIRK one compares steps only where both stage systems are uniquely solvable. Avoid extrapolating to nonlinear implicit branch uniqueness, floating-point execution, or arbitrary rings where the E_λ interpolation may not be available.

### Necessity has a concrete bounded-dimensional witness with no implicit-solve ambiguity

The converse admits a simple, exact testing construction. Any inclusive caterpillar vector can be written in the normal word form

  C^{m_0} A C^{m_1} A ... A C^{m_k} 1,

with k≥0 and all m_j≥0, corresponding to grade q=1+k+Σ m_j. If its β-weight differs, use the nonautonomous, triangular affine-linear system on k+1 scalar state components:

  y_0' = t^{m_k};
  y_1' = t^{m_(k−1)} y_0;
  ...;
  y_k' = t^{m_0} y_(k−1).

Here all initial state components are zero, initial time zero, and h=1. The RK calculation for the first derivative component gives C^{m_k}1. Each subsequent component gives C^{m_(k−r)} A times the previous component, because its stage state has zero initial value. Hence the final output component is precisely bᵀ C^{m_0} A ... A C^{m_k}1, and the signed difference is the chosen caterpillar discrepancy. The stage computation is unique for every tableau, regardless of its diagonals, because it is triangular in the state-component dependency ordering. At general h the output discrepancy acquires exactly h^q, so a nonzero field step also works.

Consequently, over fields, the following are equivalent for a pair of RK tableaux:
- Equality through the finite inclusive caterpillar detection grade N (ERK N−1).
- Equality of all caterpillar elementary weights.
- Exact one-step equality for every nonautonomous affine-linear system whenever both stage systems have unique solutions.
- Equality on all the chain-shaped polynomial test systems above with grade no more than the detection bound. Each witness has dimension k+1≤q≤N (ERK N−1), time exponents at most N−1, and a structurally triangular state system that needs no implicit solves even for DIRK.

The constructive necessity actually works over any commutative unital ring for a discrepant word, taking h=1, because the component recursion uses no division. For sufficiency over rings, the previous all-word equality implies equality of formal time-polynomial step series; the arbitrary-time-value interpolation/inverse argument above is only asserted over fields.

This is a stronger and less abstract connection to structurally representative ODE benchmarks. It identifies an explicit complete family for a whole application class, rather than relying on empirical sampling or requiring smooth Taylor approximations.

### Sharpness refinement for SDIRK with the same common diagonal

The previous shared-initial-stage merge gave bound N−1 for a pair of SDIRK tableaux whose common diagonal γ is the same. It is sharp over Q even when γ is nonzero. Compare one-stage A=[γ], b=1 to an n-stage A=γI+S, where S_(i,i−1)=1 for i≥2 and other entries zero; output b=e_1+e_n−e_(n−1). Both are strict SDIRK and consistent. The first stage of the long method has exactly the one-stage elementary weights. For any tree of height h, stage weights stabilize for i≥h: prove by induction, since the child vector is stationary from its own height onward and applying γI+S makes it stationary from one later, and products preserve stationarity. Therefore the two outputs agree on every tree of grade<n. For the tall grade-n tree, Φ=(γI+S)^(n−1)1; its last two entries differ by 1, since S^r1 has entries 1 at i>r and zero at i≤r. The first differing grade is exactly n=N−1. The general sharp bound for SDIRK with different common diagonals remains unresolved here; N is a proven upper and sharp for two one-stage distinct-diagonal methods.


---

### Complete finite tests for every polynomial-state ODE degree, with exact ERK one-step meaning

The prior run connected inclusive caterpillars to actual affine-linear step equivalence. The same approach extends to the quadratic/cubic/quartic/etc. classification, with a finite criterion and canonical exact polynomial test systems.

Fix integer d≥1. Let T_d be the inclusive rooted-tree class where each vertex has at most d nonleaf children, allowing any number of leaf children. This is the nonautonomous state-polynomial-degree-d class in the nonautonomous tree taxonomy. For a tableau write A, C=diag(A·1), and Φ(t) for stage weights. Its class span V_d is the smallest module containing 1 and closed under:
- v↦Cv, adding one leaf at the root;
- (v_1,...,v_j)↦(Av_1)⊙...⊙(Av_j), for 1≤j≤d, forming a new root with j children.

Here ⊙ is coordinatewise multiplication. These operations preserve the class and recursively build every member. Multilinearity gives the module closure characterization.

Finite detection over arbitrary rings: For n×n lower triangular A, the restricted span is generated by class trees of grade ≤H_d(n), where H_d(1)=1 and H_d(n)=max(H_d(n−1)+1,1+dH_d(n−1)). This follows from triangular projection induction. Lift generators G of the first n−1 coordinate class span, append CG and the j-fold products of their A-images (1≤j≤d). Every appended vector projects into the span of projected G, so subtract a corresponding combination of G to create last-coordinate-supported residuals. These residuals and G generate the enlarged module. A,C preserve the last-coordinate axis, and every product involving an A-image of a residual is a scalar multiple of that residual; therefore the module is invariant under the prescribed operations. Tree grades obey the recurrence. This yields H_1(n)=n and H_d(n)=(d^n−1)/(d−1) for d≥2.

A tighter starting value H_d(2)=2 is valid: the previous full-tree triangular proof showed span{1,A1} contains all stage vectors at dimension 2. Both are in every T_d. Thus for n≥2, d≥2, one may use H_d(n)=2d^(n−2)+(d^(n−2)−1)/(d−1). This suffices but is not claimed sharp. For two tableaux take combined blocks and signed output, n=N combined stages; for ERK merge the common first stage, giving n=N−1. Over a field, a compact implementation saturates the span operations with independent generators, never enumerating class trees; it terminates after at most n dimension increases.

### Exact step equivalence for explicit RK over any field

Suppose the signed output annihilates V_d. For distinct clock values λ, their stage projectors E_λ are polynomials in C by Lagrange interpolation. Thus V_d is invariant under E_λ. Consider a nonautonomous field f(t,y) polynomial in the state of degree ≤d with arbitrary time coefficient functions. Take the stacked stage derivative vector K, componentwise by physical state. If each component vector is in V_d, then the next explicit stage iteration

  K_new,i = f(t+h c_i, y+h Σ_j A_ij K_j)

also has all component vectors in V_d. Expand each polynomial into monomials. Coefficients that depend on stage time are combinations of E_λ; stage-state components are y_q·1+h A K_q. Expand products: each term is constant or a product of ≤d A-images of V_d vectors, then apply the clock projector. All lie in V_d by closure. Starting with K=0, iteration stabilizes to exact stage derivatives after at most the explicit depth (or stage count), by strict triangularity. The signed output difference is zero.

This proves exact equality of ERK step maps on every such field over any field, at arbitrary h and start, without smoothness or Taylor expansions. For implicit RK, formal time-polynomial steps can be handled by coefficient recursion, but nonlinear root selection is different; do not claim equivalence for all unique nonlinear DIRK solutions without proof.

### Every distinguishing tree has a simple exact polynomial witness over any ring

Given τ∈T_d, build one state coordinate x_v for each nonleaf vertex v; if τ is the bullet, use one coordinate with derivative 1. Define

  x_v' = t^{m_v} ∏_(u nonleaf child of v) x_u,

where m_v is the number of leaf children of v. Use zero initial state, initial time zero and h=1. Empty products are 1. Each equation is polynomial in the state of degree ≤d; dependencies are acyclic from descendants to ancestors. The stage derivative vector for x_v is exactly Φ(τ_v), where τ_v is the subtree rooted at v: each nonleaf child contributes A times its stage derivative vector; each leaf contributes C1 via the time monomial. Thus final root output is bᵀΦ(τ). General h scales the root output by exactly h^|τ|, by tracking subtree sizes. Acyclic dependencies make stage computation unique even for implicit tableaux, with no divisions over arbitrary rings.

Consequently for ERK over fields, the following are equivalent: equality through the finite T_d detection grade; equality on all T_d; exact equality on every nonautonomous state-polynomial-degree-d ODE; equality on the canonical tree-witness ODEs up to the detection grade. Each witness uses at most |τ| coordinates, actually only nonleaf vertices except for the bullet. For d=1 this recovers the preceding word-chain theorem. For d≥2, the earlier signed finite-difference construction with branching factor d gives exponentially late witnesses within this class over Q, not merely outside it. Already d=2 is exponential.

This identifies a rigorous boundary: in the affine case exact equivalence is determined by a linear grade; already quadratic systems can require exponentially high witness grades, even though a compact field span algorithm avoids enumerating trees.


---

### Exact polynomial-state equivalence over rings: polynomial time dependence works, arbitrary time dependence needs a different test

The previous results gave finite all-tree tests over arbitrary rings, but actual step sufficiency for arbitrary time-dependent coefficients was proved over fields. This identifies the precise ring issue and repairs it with an alternative finite test.

Let V_d be the inclusive degree-d tree span from the last run, closed under C and j-fold products of A-images for j≤d. If the signed output annihilates V_d, then over any commutative unital ring, two ERK methods have identical exact steps on every ODE polynomial in both time and state, of state degree ≤d. Indeed, coefficient values at stage times are diagonal operators P(tI+hC), preserving V_d by C-invariance. Expanding each state monomial and iterating explicit stages is the previous field proof, with no Lagrange division needed. Necessity follows from the acyclic polynomial tree witness over rings.

For affine-linear systems, this ring extension also works for implicit RK when the linear stage matrix is invertible: if a square matrix B over a commutative ring preserves a submodule and B is invertible, then B^(-1) is polynomial in B by Cayley–Hamilton and its unit determinant. Thus the inverse preserves the submodule, without assuming it free or using a dimension argument. Apply to the stacked linear stage matrix, since polynomial time coefficients preserve the A,C word span. This requires invertibility, not mere uniqueness of a particular solution over a general ring.

### Exact counterexample to arbitrary-time step equivalence over rings

Take the dual-number ring R=Q[ε]/(ε²), ε≠0. Compare forward Euler with consistent two-stage ERK A_21=ε, b=(1−ε, ε). Their entire elementary-weight sequences agree: bullet weights both equal 1; for any nonbullet, stage 1 weight is 0, stage 2 weight either 0 (nonleaf child) or ε^m where m≥1 counts children. Multiplying by ε gives 0 in every case. Thus even equality on every rooted tree does not guarantee exact steps on arbitrary time coefficient functions over this ring.

For pure quadrature y'=g(t), choose g(0)=0, g(ε)=1 (values elsewhere arbitrary); t=0, h=1, y=0. Euler gives 0, two-stage method gives ε. Such a function cannot be represented by a polynomial on those two clocks, since P(ε)−P(0) is a multiple of ε. Over fields, distinct clocks can be separated by Lagrange projectors.

### Replacement finite test complete for arbitrary time functions over every ring

Use the combined tableau, with selector E_λ for each distinct clock λ: diagonal matrix with entry 1 exactly at coordinates whose clock is λ, 0 elsewhere. These exist over every ring without interpolation. Define U_d to be the module spanned by vectors of rooted trees with ≤d children per node, each node labeled by a clock value. The recursive vector of a labeled root λ with child vectors v_1,...,v_j is

  E_λ ((A v_1)⊙...⊙(A v_j)), for 0≤j≤d,

where empty product is 1. This differs from usual T_d: every vertex corresponds to a state coordinate in an exact witness, arbitrary time coefficients represented by clock labels rather than extra leaves. U_d contains 1 since Σ_λ E_λ1=1, and is invariant under every E_λ: a generating root vector is supported on a single clock. By multilinearity it is closed under displayed operations and unprojected products of A-images (sum over λ).

If signed output β annihilates U_d, ERK steps agree on every degree≤d state-polynomial ODE with arbitrary time coefficients over R. At any t,h, coefficient values at every stage are sums of E_λ times scalars, regardless of whether t+hλ values collide. Expansion and explicit stage iteration preserve U_d componentwise. For d=1 and implicit stages, the Cayley–Hamilton inverse argument gives sufficiency whenever the linear stage matrix is invertible.

Conversely each labeled tree provides a direct acyclic witness: one coordinate x_v per vertex with root label λ_v, x_v'=1_{t=λ_v} ∏_(children u) x_u, zero initial state, t=0, h=1. Root output is exactly the labeled-tree weight, because the indicator selects E_λ and each child contributes A times its vector. Computation uses no divisions and is unique even for implicit tableaux. Thus ERK exact equivalence for arbitrary time coefficients over rings is precisely equality of labeled-tree weights. This is an algebraic time-function class over rings, not a recommendation for real-world discontinuous benchmark ODEs.

Explicit finite bound for triangular tableaux: in dimension 1, grade 1 generates the span. For dimension n, lift labeled-tree generator vectors G of first n−1 coordinates; add every E_λ1 and every labeled-root operation of arity 1,...,d on G. Projected additions lie in projected span G; subtract corresponding combinations, yielding last-axis residuals. A and E_λ preserve that axis, and every product involving an A-image of a residual stays in its span, so the enlarged module is closed. Inductively needed labeled-node grade is at most J_d(n)=1+dJ_d(n−1), J_d(1)=1, for d≥1; J_0(n)=1. Hence d=1 is linear N, d≥2 is (d^N−1)/(d−1), with common-initial-stage ERK merge reducing N by one. Sufficient, not claimed sharp. Grade counts labeled vertices, not ordinary B-series order.

Over fields, E_λ is polynomial in C and C=Σ λE_λ, so the usual T_d span and labeled span coincide (same generating operations). The new test makes explicit what fails over rings and gives a complete replacement.


---

### Exact counterexample: full B-series equality does not imply equal globally unique nonlinear SDIRK steps

This resolves the caveat in yesterday's exact polynomial-state step-equivalence theorem. Even over the reals, with polynomial time dependence, a scalar quadratic ODE, strictly positive output weights, common nonzero diagonal, and a unique solution of the entire stage system, equality of every rooted-tree weight does not suffice.

Take two three-stage consistent SDIRK methods with the identical matrix
  A = [[1,0,0],[0,1,0],[1,−2,1]],
and respective weights b=(1/2,1/4,1/4), b'=(1/4,1/2,1/4). Their clocks are (1,1,0). The first two rows act as identical self-stage maps: induction on the tree gives identical first and second elementary-weight coordinates for every tree. Thus every B-series coefficient is equal for the two methods.

Take t=0, y=0, h=1, and the scalar ODE
  f(t,u)=u+(2t−1)u²+2t−3.
At clock 1, f(1,u)=u+u²−1. Writing the three stage derivatives x,z,w, the first two equations are x²=z²=1. At clock 0, f(0,u)=u−u²−3. Set L=x−2z. The third stage equation w=f(0,L+w) is equivalent to (L+w)²=L−3. For x,z∈{−1,1}, L≤3, with equality only at (x,z)=(1,−1). Real solvability requires L≥3, so the unique complete stage solution is (1,−1,−3). Both methods have that exact unique solution. Their outputs are −1/2 and −1, respectively. The signed difference is 1/2.

This is a global stage-system uniqueness example, not a claim about well-posed sequential DIRK execution: the first two diagonal subproblems have two roots, and the final root is singular. A standard local implicit solver would not be obliged to find this global root. Both methods match every tree, so no amount of formal order-condition testing can repair this difference. In contrast, their local consistent branches agree. This is a precise boundary of the prior equivalence results, not a new stage-count bound.

### Positive result: exact equivalence of the local implicit branch for polynomial-state systems

For degree d, retain the combined tree span V_d from the prior runs over R (real field). It contains 1, is invariant under the stage-time projectors, and is closed under all products of at most d A-images. Hence the simultaneous stage-map F_h(K), with each physical-state component vector in V_d, maps the finite-dimensional subspace W=V_d⊗R^m into itself. For a smooth time-dependent polynomial-state ODE, F_0(K) is constant (all derivatives equal f(t,y)); the derivative in K of K−F_h(K) at h=0 is the identity. Apply the ordinary implicit-function theorem on W; a unique local solution exists there. Apply it also on the full stage space; local uniqueness identifies the two solutions. Therefore the local consistent branches of the two methods have equal exact outputs whenever signed b annihilates V_d. The same invariant-subspace argument applies wherever restricted stage solvability is separately known and full uniqueness holds, including contraction mappings on a closed invariant set containing the starting iterate. Global uniqueness alone cannot replace restricted existence, as above.

In particular, for full tree equivalence over real smooth general ODEs, the entire tree span is a unital coordinatewise subalgebra of R^N (products correspond to concatenating root children). Such a subalgebra consists of vectors constant on a partition: distinguish each two inequivalent coordinates by a vector in the algebra, and use products of normalized separating vectors to construct class indicators. It is A-invariant. The stage map for an arbitrary smooth ODE preserves this block-constant subspace (same clocks and stage states within classes), so the same local implicit-function theorem applies without polynomial-degree restriction. This supplies exact local step equality, not just equality of formal series; no analyticity assumption required.


---

### Exact implicit equivalence over arbitrary rings for nilpotent steps and complete step-adic rings

The previous implicit local-branch theorem over the reals has a clean denominator-free analogue over rings. Let R be any commutative unital ring, h a nilpotent element or an element for which R is complete and separated in the h-adic topology. For polynomial time/state ODEs, every implicit RK tableau has a unique stage solution, given by successive evaluation starting from zero. No diagonal restriction is needed.

Write F(K)_i=f(t+h c_i,y+h Σ_j a_ij K_j). Polynomial evaluation gives F(K)−F(L)∈h^{m+1}R^{s×d} whenever K−L∈h^m R^{s×d}. Start with K^(0)=0, iterate K^(n+1)=F(K^(n)). Consecutive differences are in h^n. If h^M=0, K^(M) is already fixed. Otherwise completeness gives a limit, continuity of polynomial evaluation gives a fixed point, and separatedness gives uniqueness: any two fixed points agree modulo every h^n. The same argument works for a complete separated ideal-adic topology when h belongs to the ideal.

For two tableaux with equal full rooted-tree weights, combine their stage matrices in a block diagonal M and output contrast β=(b,−b'). The tree span V is an M-invariant unital coordinatewise subalgebra over R. It is also C-invariant, since C=diag(M1). Hence each finite iterate starting at zero has every component in V: polynomial evaluations in time and state use only addition, scalar multiplication, coordinatewise multiplication, M, and C. The output contrast vanishes at every iterate. It vanishes at the unique limit by continuity of the linear functional, even if V itself is not closed. Consequently exact steps agree. In the nilpotent case the proof is purely finite algebra. For fixed-degree polynomial-state systems the same reasoning uses V_d from the earlier checkpoint, with only products of at most d M-images and polynomial clock factors. For arbitrary time functions, use U_d with clock selectors, provided the coefficient evaluation is polynomial in state (or otherwise satisfies the congruence condition); time is fixed during stage iteration.

Corollary: take R=S[[H]], h=H, or R=S[H]/(H^M), h=H, for any commutative unital base S. Full tree equivalence implies equal exact formal polynomial-ODE steps in either ring, without any invertibility hypothesis on factorials. This is distinct from ordinary order-p existence, which forces p! to be a unit, and from globally selected real nonlinear roots, where yesterday's example fails.

### A small extension of the exponential distinguishing-grade witness to characteristic two

The Dec 9 two-new-stage recursion used opposite rows and relied on 2 being nonzero. Over any field with more than two elements, choose λ not in {0,1}. Append rows v and λv to the previous explicit tableau and set the contrast to λ e_new1−e_new2+(1−λ)e_1, where stage 1 is the original zero row. The bullet contrast is zero. At a nonleaf root with r children the contrast is (λ−λ^r) times the product of the old contrasts of the children. For r=1 this vanishes, and r=2 has nonzero coefficient λ(1−λ). Thus the exact first distinguishing grade again evolves as L↦1+2L, starting from L=1 with one Euler stage. The same 1+2k stages and grade 2^(k+1)−1 work in characteristic two over F4 and every larger field of characteristic two. The construction also works over rings where λ(1−λ) is a unit, or more generally nonnilpotent (the witnessing coefficient is a positive power of this element). This does not cover F2 and does not claim any new ordinary stage minimum.


---

### Exponentially late tree differences survive nonnegative RK coefficients and bounded stage clocks

The prior exponential equivalence witnesses used signed output weights and signed stage rows. That could have made them unconvincing as practical accuracy counterexamples. There is a simple rational construction in which both tableaux have nonnegative A and b, every clock belongs to [0,1/2], both have exact ordinary order two, and their first distinct tree grade grows exponentially in the shared stage count. Furthermore, their actual one-step maps agree exactly on all nonautonomous cubic-state polynomial ODEs.

Start with an Euler stage and contrast v_0=e_1. For the first lift use five stages total (Euler plus four appended rows j e_1/8, j=1,...,4). Let the contrast v_1 on these rows be the fourth-difference coefficients (1,-4,6,-4,1). Each subsequent lift appends five new stage rows, j=0,...,4:
  A_new,j = w + j α v_k, where α=1/64 and w=4α(v_k)_-.
Here (v_k)_- is the nonnegative negative part, and all rows use only previous stages. Define v_(k+1) on the five new rows to have the same fourth-difference coefficients. The positive and negative parts of every v_k for k≥1 each sum to 8. Thus all new rows are nonnegative and for k≥1 their row sums equal 4α·8=1/2, independent of j. The first lift also has clocks in [0,1/2].

For a root with m children t_i, the new contrast is the fourth finite difference, at j=0,...,4, of the polynomial
  P(j)=∏_i (w Φ(t_i)+j α v_k Φ(t_i)).
Terms of degree below four in j cancel. Any surviving product needs at least four children with nonzero previous contrast. If the first nonzero previous contrast occurs at grade L_k, the new first nonzero grade is therefore at least 1+4L_k. Equality follows by using exactly four copies of a previous minimal witness: the contrast is 4! α^4 (v_k Φ(t))^4, nonzero over Q. For the first lift the same proof works with w=0, α=1/8. Hence L_k=(4^(k+1)-1)/3, and the tableau has n=5k stages. The signed contrast is not an output vector; define two actual outputs b_+=(v_k)_+/8 and b_-=(v_k)_-/8. Both are nonnegative, sum to 1, and differ exactly at grade L_k. For k≥2, both outputs are supported only on clocks 1/2, so the order-two condition is exact and the order-three bush condition fails (1/4 rather than 1/3). Thus both methods have exact order two.

The distinguishing grade grows as 4^(n/5) when counting the shared tableau once, or 4^(N/10) with combined stage count N=2n. The exponent is weaker than the earlier signed construction but proves nonnegativity cannot remove the exponential obstruction. The first four lifts were checked with exact BigInt integer-scaled rows/moments and full four-branch witnessing trees: n=5,10,15,20; grades 5,21,85,341; all rows nonnegative and clocks bounded, contrasts nonzero, and both output moments match 1,1/2,1/4 from k=2. This verifies the witnesses and row invariants, not every lower-grade tree by enumeration; the finite-difference proof establishes those.

For k≥2, the new stages all evaluate f at time t+h/2 and at state points lying on an equally spaced affine line. The actual output difference is h/8 times the fourth finite difference of f on that line. It vanishes identically for any vector field polynomial in the state of degree at most three, regardless of its time dependence, step size, or state. This is an exact-arithmetic identity, not a floating-point cancellation guarantee.

### A separate grafting observation removes signed output weights even at high ordinary order

Use the previous signed contrast construction to prepare v_k with first nonzero tree grade L_k. Start with any explicit baseline of exact order p and at least one positive output weight b_i. Preserve all baseline rows and append the contrast stages. Append four additional rows A_i+jαv_k for j=1,...,4 (j=0 is the original stage i; extend vectors by zeros as needed). The fourth-difference contrast across these five rows has first nonzero grade 1+4L_k, by the same product argument above. Moreover, each individual new stage vector agrees with the original i-th stage on every tree of grade ≤L_k: every child then has grade <L_k, so the row perturbation vanishes on it.

Construct two outputs by removing b_i from the original stage and redistributing that weight over the five rows according to the normalized positive and negative parts of (1,-4,6,-4,1), respectively. All other baseline output weights remain unchanged. If the baseline b was nonnegative, both new b are nonnegative. Since each replacement stage agrees with the original through L_k, both modified methods retain the exact baseline order p and its entire principal defect vector whenever L_k≥p+1. Their first mutual difference is grade 1+4L_k, since b_i and α are nonzero. From k≥1 the row perturbation has zero sum, so all appended replacement stages share the original clock c_i, and both modified methods have identical actual one-step maps on every nonautonomous cubic-state polynomial field. The graft does not guarantee nonnegative A, and makes no claim of practical efficiency or numerical equivalence. It shows that positive output weights and even equality of principal defects at arbitrary high order do not guarantee full-series equality or unrestricted problem coverage.


---

### Converse to the nilpotent diagonal-conversion theorem using marked trees

Earlier work proved that a DIRK tableau can be converted to a finite common-diagonal gamma tableau preserving every elementary weight whenever each original diagonal differs from gamma by a nilpotent. There is now a simple converse for a broad nondegenerate class, and an explicit finite grade at which a failed conversion is detected.

**Theorem.** Let the source be an n-stage DIRK over a commutative unital ring, with pairwise unit differences between its abscissae and all output weights non-zero-divisors. Suppose an m-stage common-diagonal gamma target agrees with every source elementary weight through grade n(m+1). Then (alpha_i−gamma)^m=0 for every original diagonal alpha_i. In particular finite exact all-series conversion exists iff every alpha_i−gamma is nilpotent, under the stated source conditions. This is independent of the order or factorial inverses.

Proof: Shift both matrices by −gamma I, which preserves equality of elementary weights through the same grade by the edge-contraction formula from the earlier conversion proof. The target matrix B is strictly lower triangular. The shifted source clocks still have pairwise unit differences. For each source clock x_i choose the Lagrange selector q_i(X)=∏_(j≠i)(X−x_j)/(x_i−x_j), degree n−1, and put D_i=diag(q_i(c)) using the shifted clocks of the tableau in question.

Consider the expression b^T D_i B D_i B ... B D_i 1 with m copies of B and m+1 copies of D_i. Expanding each selector power corresponds to attaching extra leaf children at the respective marked vertices of a path, so it is a linear combination of tree elementary weights of grades at most (m+1)(1+n−1)=n(m+1). The target expression vanishes: the diagonal factors do not change strict lower triangularity, and a chain of m strict lower steps in m stages is impossible. On the source, every D_i projects exactly onto stage i, so the expression equals b_i(alpha_i−gamma)^m. Equality of the finite grades forces this to be zero, and cancellation of the non-zero-divisor b_i proves the claim.

Without the weight hypothesis the necessary conclusion b_i(alpha_i−gamma)^m=0 still holds. The target abscissae need not be distinct, and q_i need not take values 0 or 1 on them: strict triangularity alone suffices. This eliminates the need to construct selectors tailored to the target, and is why the detection grade is explicit.

Sufficiency follows from the independently audited nilpotent conversion theorem (2026-12-07 06:55 UTC; later per-stage index refinement): finitely many nilpotent diagonal differences generate a nilpotent ideal, or use per-stage nilpotence indices directly. The bound m≥max_i nu_i follows, where nu_i is the exact nilpotence index of alpha_i−gamma. This is not a claim that the sharper general upper sum_i nu_i is always necessary.

**Additional converse requiring only consistency for ERK sources.** Even when the source abscissae or weights are degenerate, a consistent ERK cannot be simulated in all elementary weights by finite common-nonnilpotent-diagonal SDIRK. More precisely let R_E(z)=1+z+...+r_d z^d be the source stability polynomial of degree d≥1, and target have m stages with common gamma. If tall-tree weights agree through grade m+d, then gamma^(m+d−1)=0. The proof uses no factorial inverses: target stability series has denominator (1−gamma z)^m and numerator degree ≤m by the adjugate formula. Thus the coefficients of degrees m+1 through m+d in (1−gamma z)^m R_E(z) vanish. Descend k=d,...,1. The coefficient at m+k equals (−gamma)^m r_k plus terms proportional to gamma^(m+k−j) r_j for j>k (terms with negative exponent are absent). Multiplying by gamma^(d−k), the terms with j>k vanish by induction from gamma^(m+d−j) r_j=0. Hence gamma^(m+d−k)r_k=0. For k=1, r1=1 gives the claimed nilpotence. If the leading coefficient r_d is a non-zero-divisor, the first equation already gives gamma^m=0. For a nonnilpotent gamma a discrepancy must therefore appear among tall trees through grade m+d. Conversely for nilpotent gamma the conversion theorem supplies an exact all-series SDIRK simulation of every ERK. This makes the distinction between nonzero nilpotent and unit diagonal exact even for degenerate consistent ERK tableaux.

These are written algebraic proofs, not Lean certificates. They do not establish new ordinary stage minima; they bound complete-series realization and the first unavoidable mismatch.
