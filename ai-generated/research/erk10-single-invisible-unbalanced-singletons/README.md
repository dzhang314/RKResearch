# Ten and eleven singleton active reverse clocks are impossible at a sole invisible ghost

Over a characteristic-zero field let a strict fourteen-stage, order-ten explicit tableau have exactly one zero weight and entirely invisible original quadratic defect. Write `u` for the genuine restricted-reverse quadratic defect, `r=Ae₂` for the actual old outgoing ghost column. In the remaining multiclock-reverse case the pooled signed `bu` is nonzero. If every **u-active** label has exactly one active row, its number of active labels must be **nine**. This does not settle nine singleton labels, active repeats, or a one-clock reverse seed. An additional dormant row may share an active clock, and in fact one is forced at the doubled forward clock.

## 1. Actual supports and rational scalar reconstruction

The [shared reduction and balanced exit](../erk10-single-invisible-balanced-exclusion/README.md) gives `f₄=3`, active `r` at at least three labels, `r=L(C)u` on the live set with a nonzero affine-or-constant polynomial `L`, and old 3,4,5 at `t,p,p` with `p=2t≠0`, `r₃≠0, r₄=−4r₃, r₅≠r₄`. The old grade-five vector `z=A(C−t)r` is zero through 4 but `z₅=A₅₄(p−t)r₄≠0`. The original origin has `r₁=z₁=0`. At the true terminal, `u₁₄=0`.

Under the singleton assumption, `L(p)≠0` since `r₄≠0`, and thus the two distinct readings at `p` force physical 5 to be **u-dormant** (not a second active zero-weight entry). With 13 live rows this and the terminal give `q≤11`. The nonzero pooled `bu` has eight zero scalar moments, so `q≥9`.

For the distinct active labels let `D=∏(X−x)` and let `ν_x=(bu)_x, η_x=(bur)_x` stand for the respective sums. From `bu∈E₇^⊥` and `r∈F₃` they annihilate clock degrees through 7 and 4. Ordinary interpolation gives
\[
 \nu_x=P(x)/D'(x),\quad \eta_x=Q(x)/D'(x),
 \qquad \deg P\le q-9,\quad \deg Q\le q-6.
\]
The singleton hypothesis makes `P(x)≠0` at **every active label**, and `r_i=Q(c_i)/P(c_i)` at that active row, even if its actual `r_i=0`. The additional weighted cubes `bu r², bu C r²` are zero by the genuine old grades 6 and 7 of the input. Thus the two Lagrange sums of `Q²/P` times `1,X` vanish.

For `q=10`, these constraints give a literal polynomial response `r=R(c)` on all active rows with `deg R≤3`. If `P` is constant, the `X`-test kills a would-be degree-four `Q`: its integrand `XQ²/P` would have degree nine and nonzero leading coefficient, which is precisely its Lagrange sum. If `P` is linear, the polynomial part of `Q²/P` has degree at most seven, below nine. The first test kills its only simple pole, which is off the hull, hence `P|Q` and `R=Q/P` has degree at most three.

For `q=11` the entire dormant set is 5,14, hence the true old origin is u-active. Since `r₁=0`, we have `L=λX` with `λ≠0` and `P(0)≠0, Q(0)=0`. There are a nonzero polynomial `G` of degree at most three and a nonzero multiplier `m` of degree at most one, **nonvanishing at all active labels**, such that `G(c_i)=m(c_i)u_i` on all nonzero active clocks. No value is silently imposed at the active origin.
* For constant `P`, the first Lagrange test rules out degree five for `Q`, since degree ten is the top Lagrange degree. Thus `G=Q/(λXP)` is polynomial of degree at most three with `m=1`.
* For linear `P`, the first test kills its only simple pole (polynomial part degree at most nine). Then `P|Q`, and `G=Q/(λ X P)` is a polynomial of degree at most three, using `P(0)≠0`.
* For quadratic `P`, the polynomial part of `Q²/P` has degree at most eight, so neither of the two tests can see it. With two distinct roots the two residues off the active hull vanish by Vandermonde, so `P|Q` and the same `m=1` construction works. In the double-root case `P=κ(X−ξ)²`, write the proper part as `a/(X−ξ)+b/(X−ξ)²`. After division by `D`, the residue for the `X`-test minus `ξ` times the other is `b/D(ξ)`, so `b=0`. In particular `Q(ξ)=0`, sufficient here without assuming a double zero of `Q`. Since `ξ≠0` and is not active, take `m=X−ξ` and `G=mQ/(λ X P)`, a genuine polynomial of degree at most three. This multiplier is a unit at `p` as required.

The residue calculations may be carried out after passing to a splitting field. They are formal partial fractions of `Q²/(P D)`: the sum over active poles is exactly the Lagrange sum, and the stated polynomial parts have zero Lagrange moment. No real pole, ordering or positivity hypothesis is used.

## 2. A short marked trace instead of reverse high order

For `q=11` use the just constructed `G,m`. For `q=10` with the old origin u-dormant, take `G=R, m=L`. For `q=10` with the old origin u-active take `L=λX` as above. Then `R(0)=0` since it describes the active origin literally; set `G=R/X, m=λ`, with `deg G≤2`. In all three cases `K_i=G(c_i)−m(c_i)u_i` is zero at every active row other than the possible true origin. The **dormant** old 5 has
\[
                  K_5=G(p)=m(p)u_4\ne0,\qquad z_5\ne0 .          \tag{1}
\]
For the `q=10` dormant-origin choice this uses `G(p)=R(p)=r₄≠0`; no global nonvanishing of the original `L` is needed.

In the first two cases `K` has support only at the physical origin, old 5, and terminal, with respective numerical labels `0,p,1`. Pair `K` with `X(1−X)(X−p)X^i`, for `i=0,…,3`. The discrete sum vanishes by support. Its `m u` term vanishes by the eight scalar moments of `bu` since `deg m≤1`, and its `G` term is actual scalar quadrature since `deg G≤3` and total degree at most nine. Thus `(X−p)G` is orthogonal to all cubics for the anchored `X(1−X)` weight. It is nonzero and of degree at most four, so it is a nonzero multiple of the fixed quartic `L₄=42X⁴−84X³+56X²−14X+1`. Here the rational Gram on cubics is nonsingular in characteristic zero. In particular `p≠1`.

For the third case (`q=10`, active origin) the three dormant live rows are old 5, terminal, and one further row with clock `a`; their labels have not been assumed distinct. Here `K` is supported at most at `0,p,a,1`. Repeat the same test with `X(1−X)(X−p)(X−a)X^i`, `i=0,…,3`: `m` is now constant and `deg G≤2`, so the same exact payments hold. Thus `(X−p)(X−a)G` is a nonzero multiple of `L₄`. The quartic is squarefree and nonzero at both endpoints, hence `p,a,1` are all distinct, even if the candidate initially placed its extra dormant row at `p` or the terminal label.

Finally
\[
                  \sum_{i\,\rm live} b_i K_i c_i^k z_i=0
\]
for `k=0,1` in the first two cases, and `k=0,1,2` in the third. Indeed the `G` term pairs a clock polynomial of degree at most four with the actual old pure `z∈F₅`, cost at most nine. For the other term, `mX^k` has degree at most two, and the genuinely paid `u P₂=W₃` annihilates old `E₅` after multiplication by the live weights. There is no claim that `K` has old grade equal to the degree of `G`, or that the reverse has order ten. Since `z₁=0`, the only possible contributing labels are the two distinct `p,1` or the three distinct `p,a,1`. Vandermonde isolates each; the `p`-mass is the single nonzero physical product `b₅ K₅ z₅` from (1). This contradiction excludes both counts.

The formal pole and Vandermonde steps use the same elementary gates as the earlier [unbalanced affine ledger](../ERK10-INVISIBLE-GHOST-UNBALANCED-AFFINE-CLOSURE.md); its old-rank-four premise and its unwarranted-for-this-chart extra square moments are **not** imported. This packet is a mathematical proof, not a full Lean tableau exclusion.
