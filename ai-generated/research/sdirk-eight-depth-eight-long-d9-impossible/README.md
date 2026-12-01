# The singular long D9 component is impossible at depth eight

Let an ordinary order-at-least-eight lower triangular RK tableau over a characteristic-zero field have ≤10 stages, common nonzero diagonal γ and exact active depth eight. For true forward double height 1, 6 or 7, the actual two-sided long-head parameters **cannot satisfy D9(γ,v)=0**, including its exceptional diagonals and all original loss-of-slope intersections. Together with the [long binary factorization and true graph transfer](../sdirk-eight-depth-eight-long-ordinary-finite-diagonals/README.md), [nonzero long norm](../sdirk-eight-depth-eight-double-first-live-long-norm/README.md) and [excluded vertical shifts](../sdirk-eight-depth-eight-long-vertical-ends-impossible/README.md), this leaves the two components D42 and D48 of respective (γ,v)-degrees (42,18) and (48,24). This does not exclude either one, change the real width interval 10–11, or apply to the full depth-nine chain.

Use a,b,c,d for long singleton clocks at labels 3,4,5,6 respectively, not weights. The short orientation is chosen to have true double height 1 and the long labels are its complements. The true short singleton heights 2 and 3 have respective clocks 1−d,1−c. The [actual two-donor short head law](../sdirk-eight-depth-eight-double-first-nonzero-second/README.md) gives 2c=3d+γ−1 even with silent original weights. We use ordinary and unnormalized signed physical inputs as in the [three-site rank theorem](../sdirk-eight-depth-eight-long-three-site-rank/README.md). No reflection of an unrelated raw reading or equality of original individual weights is used.

## Two physical coefficient equations, without division

In the original five-slot long H experiment write the two covariances as
```
a|c = a₀+a₁a+a₂c+a₃ac,     b|d = b₀+b₁b+b₂d+b₃bd.
```
The homogeneous covariance is the normalized no-mark reading times the two-mark reading minus the two single-mark readings multiplied. On D9 the [long three-site matrix is still invertible](../sdirk-eight-depth-eight-long-three-site-rank/README.md#which-side-can-lose-rank-on-d9); the rank loss is on the short row side. Hence at the true c, both a₀+a₂c and a₁+a₃c vanish. Define, for i=0,1,
```
Uᵢ=2aᵢ+(γ−1)aᵢ₊₂,     Wᵢ=3aᵢ₊₂.
```
Both genuine equations Uᵢ+Wᵢd=0 survive, even when either pair is zero. Multiplying the actual b|d equation by Wᵢ gives
```
Kᵢ + Jᵢ b=0,    Kᵢ=Wᵢb₀−Uᵢb₂,    Jᵢ=Wᵢb₁−Uᵢb₃.
```
Exact original polynomial division verifies D9 divides J₀ and J₁ (J₁ is identically zero). Thus each Kᵢ vanishes, including when W₁=U₁=0 but the independent first row still constrains d. There is no division by Wᵢ, Jᵢ, a putative nonzero true b, or any clock difference. Use the polynomial remainders Kᵢ mod D9 below.

## Independent homogeneous fourth/fifth cut

Let M,Y,H be the long strict matrix, clock and true grade-two delayed head; N=Mᵀ and C=I−Y are the short operators. Let ⟨P,Q⟩ denote the 8!-scaled pairing between a long column and a short column. As in the [true short calibration](../sdirk-eight-depth-eight-long-ordinary-finite-diagonals/README.md#a-grade-three-double-side-input-delayed-to-height-four), start from n₂=N²z_s, n₃=N³z_s, n₄=N⁴z_s, long NH=MH, and L=⟨NH,n₄⟩≠0. Put (d_n,d_h)=(−U₁,W₁), a homogeneous multiple of (d,1), possibly the zero pair. Write
```
U = [d_h C−(d_h−d_n)I] n₂,
V = L U−⟨M²H,U⟩ n₃.
```
The calibrated V starts at short height ≥4 even if d_h=0: it is d_h times the true delayed column and no inverse was used. The short rows V,n₄ see only long labels ≤4. For the true a, long columns (Y−aI)H and NH start ≥4. Therefore
```
Q(a)=L⟨(Y−aI)H,V⟩−⟨(Y−aI)H,n₄⟩⟨NH,V⟩=0
```
at the common singleton 4. Its most expensive readings cost 3+4=7. Independently let E(a) be the true long covariance a|cd, inserting the homogeneous pair (d_n,d_h) for d and (3d_n+(γ−1)d_h,2d_h) for c. Thus E(a)=Q(a)=0. Both are affine linear in a, homogeneous in its supplied (a,1). Their 2×2 coefficient determinant vanishes whether the slopes are zero or not. In the checker each coefficient may first be replaced by its polynomial remainder modulo D9. Let Δ be the determinant, again reduced modulo D9. A zero substituted pair produces only zero readings, correctly retained in this system.

## Whole original γ projection and the exceptional field

The actual bidegrees of the two K remainders and Δ are (21,11),(20,11),(53,33). Taking their three separate full v-resultants against the original degree-(9,3) D9 gives γ degrees 146,143,416. Every finite physical v kills each padded Sylvester determinant at the actual γ, even if a specialized leading coefficient is zero or either entire polynomial specializes to zero. Exact integer Euclid gives their complete primitive rational gcd
```
γ²⁰ F₄₂(γ),    deg F₄₂=42, irreducible over ℚ, F₄₂(0)≠0.
```
The [controls](controls.json) include all three original coefficient lists, F₄₂, and the following original-field coordinate witness. Since γ≠0, take the abstract number field K=ℚ[Γ]/F₄₂ without choosing any embedding. In K[v], D9, K₀ and the known live-norm factor ℓ (L up to a nonzero rational scalar) retain degrees 3,11,3. **The actual gcd of D9 and K₀ in K[v] is linear, and divides ℓ there.** The main calculation uses pseudo-remainders with coefficient reduction by the irreducible F₄₂; multiplying by a nonzero leading element in this field preserves the gcd. Normalization removes only common nonzero rational numerical factors. Its last linear polynomial has an invertible slope, checked by polynomial extended Euclid against F₄₂. Direct substitution verifies the unique original root in D9,K₀ and ℓ. Hence no actual v in any extension can satisfy D9 and K₀ without violating the independently paid L≠0. A modular common root is not being substituted for this original-field argument.

## Independent reconstruction

Using python-flint 0.9.0, run `python3 -Bu certify.py`, `python3 -Bu direct.py`, `python3 -Bu kernel.py` from this folder. The direct program rebuilds both coefficient conditions and the new cross-cut from distinct evaluations of literal rooted words using the original/reflected clock conversion. It recovers the three entire γ determinants by 163, 160, 457 consecutive integer diagonal sections respectively; the caps are 9·11+3·21, 9·11+3·20, 9·33+3·53. Leading-coefficient drops in these interpolations retain nominal Sylvester degrees. A separate integer substitution of the supplied number-field ratio (denominator cleared) verifies the original D9,K₀,ℓ equations exactly modulo F₄₂. To check uniqueness independently, the two simple F₄₂ places (p,Γ)=(1009,840),(1013,872) preserve the full v degrees 3 and 11 and the nonzero numerical ratio denominator. At each place the two reductions have a monic linear gcd, giving an upper bound one for their original-field gcd degree by the nonzero subresultant minor. Together with the *exact* shared finite original root this accounts for the whole fiber. There is no residue-only rejection.

The [stock Init receipt](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightLongD9.lean) checks the four lossless Bézout controls (two primes for both successive Euclidean cofactor pairs); their original degrees survive in full. Use `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` for it and a separate consumer. The finite arithmetic is kernel-checked, not the complete graph theorem from HasOrder. No exact number of physical diagonal candidates is inferred from the intermediate degree 42.
