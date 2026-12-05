# Tall-clock parity masks and scoped confluent constructions (strongest theorem)

The starting point is the [universal near-order linear theorem](../erk-near-order-general-linear/README.md), in particular its tall-clock product identity for every 4 ≤ m ≤ p.

## Theorem: universal inverse-integer exponent bounds for high orders

Let (A,b) be a real p-stage explicit RK tableau, c=A1, with
M=max(1,max|a_ij|,max|b_i|), δ=max_{|t|≤p}|t! bᵀΦ_t(A)-1|.
For every p≥7, set q=floor((p−5)/2). There is a constant K_p>0 such that

    δ M^(1/q) ≥ K_p.

For p≥9 this strictly strengthens the unrestricted linear obstruction. The bounds at p=7,…,20 are 1, 1, 1/2, 1/2, 1/3, 1/3, 1/4, 1/4, 1/5, 1/5, 1/6, 1/6, 1/7, 1/7. No claim of sharpness. This is a stronger replacement for the earlier uniform-threshold positive-mask argument, not a separate weaker packet.

Proof. The previous tall-clock product identity gives, uniformly (including unbounded clocks),

 |c_i(c_{i+2}−1)| ≤ C_p δ(1+|c_i|)(1+|c_{i+2}|),  2≤i≤p−2.

The starting index 2 is valid: the original identity was proved for m≥4, with tall vector e=A^(m−3)1; at m=4 e=c, supported from stage 2. Its target product difference is p c2(c4−1); all four support products and effective target values remain valid. c1=0 exactly.

Suppose a sequence violates the asserted estimate, i.e. δM^(1/q)→0. Then δ→0 and Mδ^q→0. The exact zero residual is impossible by the ordinary stage barrier. Pass to a subsequence on which every clock converges in the extended real line, allowing +∞ and −∞ individually. The following two consequences of the tall identity hold uniformly on that subsequence:

* If lim c_i≠0 (including unbounded), then c_{i+2}=1+O(δ). Indeed (1+|c_i|)/|c_i| stays bounded, and the identity gives |c_{i+2}−1|≤C δ(1+|c_{i+2}|). Since |c_{i+2}|≤1+|c_{i+2}−1|, solve the inequality for small δ.
* If lim c_{i+2}≠1 (including unbounded), then c_i=O(δ), by the analogous division by |c_{i+2}−1|/(1+|c_{i+2}|), bounded below. The resulting inequality |c_i|≤Cδ(1+|c_i|) again solves uniformly.

For each of the two parity chains beginning at c2 and c3, the limits consequently consist of initial zeros, then (if present) one first nonzero limit, then ones. We mark exceptions as follows:

(a) If its first nonzero limit is neither one nor zero (possibly infinite), mark only this node as a nonendpoint exception. Every preceding zero is O(δ), because its successor has limit zero or that nonendpoint. Every subsequent one is 1+O(δ).
(b) If its first nonzero limit is one, mark this node and the immediately preceding zero if there is one, both as endpoint exceptions. All earlier zeros are O(δ), and all later ones are 1+O(δ). If the chain starts with this first one, mark only it.
(c) If the entire chain tends to zero, mark only the last node as an endpoint exception. All earlier zeros are O(δ).

There is no constraint needed on the last node without successor. c1=0 is already regular. Each parity contributes at most **two degrees of exceptions**: a single nonendpoint exception of degree two, or at most two endpoint exceptions of degree one. Every unmarked clock is either O(δ) or 1+O(δ). This classification uses limits, not any bound or sign assumption on the clocks or weights.

Set h_e(t)=(t−e)/(1+|e|) for each observed exceptional clock e (not its limit). Use the polynomial

 f(t)=t^q(1−t)^q ∏_{nonendpoint exceptions e} h_e(t)^2 ∏_{endpoint exceptions e} h_e(t).

Its degree is at most 2q+4≤p−1, its coefficients are uniformly bounded, and it kills every exceptional clock exactly. At every other clock, the base factor t^q(1−t)^q is O(δ^q), and normalized factors remain bounded because these clocks are bounded. Thus |bᵀ f(c)|≤C Mδ^q→0.

On the other hand, f converges coefficientwise to a nonzero constant-sign polynomial on [0,1]. For a finite nonendpoint limit a, its normalized square factor tends to (t−a)^2/(1+|a|)^2; for infinite limits it tends to 1. Endpoint factors tend to t at zero and (t−1)/2 at one. Hence the limiting polynomial is a nonzero scalar of sign (-1)^(number of endpoint-one exceptions) times powers of t and 1−t and real squares. Its integral is nonzero. This is why **simple** factors at endpoint exceptions suffice, even though the finite-δ polynomial might change sign on the interval. We only need its limiting integral, not a uniform nonnegativity argument.

Ordinary clock moments bᵀc^j differ from 1/(j+1) by at most δ/(j+1) for 0≤j≤p−1. Because the coefficients of f are uniformly bounded, bᵀf(c)=∫_0^1 f(t)dt+O(δ). Passing to the limit contradicts its nonzero integral. Thus no sequence violates the claimed bound; this establishes the positive infimum for each fixed p. The constant is existential. No exact-lower-order, sign, chart, bounded-clock or separation assumptions.

## Scoped one-head rate is sharp at the known three-fixed-tail clocks

Suppose p≥5, r=p−3, and a sequence of p-stage real ERK tableaux has δ→0, c1,…,c_r→0, c_{r+1}→u, c_{r+2}→v, c_{r+3}→w (finite), with u,v≠1. Tall identity implies every c_i=O(δ) for 1≤i≤r: for i≥2, the successor c_{i+2} has limit either zero, u, or v, all separated from one, and c_i→0. c1=0. Thus no nonzero uniform scaled head c_i~ε ξ_i can achieve δ=o(ε), even with arbitrary tail perturbations.

If additionally the limiting integral L=∫_0^1 t^{r−1}(t−u)(t−v)(t−w)dt is nonzero, this whole clock-limit geometry satisfies M δ^(r−1)≥C>0. Indeed for any head index i choose monic degree-p−1 mask g_i(t)=∏_{j≠i}(t−c_j). By ordinary moments, bᵀg_i(c)=b_i g_i(c_i)→L. But head differences are Oδ and tail factors bounded, so |b_i g_i(c_i)|≤C M δ^(r−1). This also handles repeated nodes: nonzero limit itself excludes a repeated node if the mask would vanish.

For the old three-fixed-tail construction u=(r+1)^2/((r+2)(r+3)), v=(r+1)/(r+3), w=1, exact integration gives L=−2(r+1)/(r(r+2)^2(r+3)^2), nonzero. Thus its known uniform-head exponent 1/(p−4) is optimal in this fixed clock-limit geometry, independently of internal-stage choices or sign conditions. This is scoped, not a universal exponent restriction. If L vanishes at different tail limits, a similar restriction still holds for the usual Taylor-jet stage ansatz in which (A c^(r−1))_(r+1) converges to u^r/r≠0, directly by coefficient cap and head Oδ.

## Scoped obstruction: traditional paired two-derivative limits

Consider a fixed explicit method using evaluations F=f(Y) and, at some logical stages, G=Df(Y)f(Y). Replace each G by forward difference [f(Y+ε h f(Y))−f(Y)]/(ε h), producing one or two ordinary ERK evaluations per logical stage, all p primitive evaluations. The raw weights and stage coefficients have at most simple poles in ε; paired clock limits agree and unpaired ones stay their logical clocks. Suppose this converges to order p, i.e. the factorial-cleared residual δ→0.

For each parity of primitive clocks, the exact limiting tall relation c_i(c_{i+2}−1)=0 says that after its first nonzero clock all future same-parity clocks equal one. Thus at most two distinct nonendpoint clock limits (values other than 0 and 1) exist. On ordinary bush trees, the limiting elementary weights are a quadrature functional consisting of first-derivative and ordinary value data at these clock limits: difference quotients of c^(n−1) converge to (n−1)c^(n−2), and fixed logical coefficients multiply those values. Necessarily it integrates every polynomial degree ≤p−1 on [0,1].

But the nonnegative polynomial t²(1−t)²∏_{a nonendpoint}(t−a)², of degree ≤8, kills all value and first derivative data at these nodes and has strictly positive integral. Consequently no such traditional paired limit attains p≥9. This is not an obstruction to more general confluent stage directions or to higher-order poles/multivariate degenerations.

Additionally, for the specified forward-difference layout each primitive pair is evaluated consecutively. If any such pair has a nonendpoint limit then it occupies consecutive opposite parity positions. (Unusual interleaved pair schedules are outside this refinement.) No earlier nonzero clock on either parity is possible (it would force the paired position to equal one), and all later same-parity positions equal one. There is thus only one nonendpoint value, and the positive polynomial above has degree 6. Such interior-pair layouts are impossible already for p≥7.

For p=7,8 with two distinct interior singletons a,b and endpoint value+derivative functionals, the polynomial t²(1−t)²(t−a)(t−b) of degree 6 kills the effective data. For p7 its integral must vanish, giving (a−1/2)(b−1/2)=−1/28. For p8 multiplying additionally by t must integrate to zero, so a+b=1, ab=3/14, i.e. a,b=1/2±1/√28. These necessary conditions guide the remaining pair layouts, but do not establish existence.

## Reproducibility checks (exact)

The high-p theorem's degree/exponent bookkeeping follows 2q+4≤p−1 and δ M^(1/q)→0 iff Mδ^q→0. The preceding weaker uniform-threshold bound is intentionally not retained. For the one-head integral expand the cubic, yielding 1/(r+3)−(u+v+1)/(r+2)+(uv+u+v)/(r+1)−uv/r, and substitute u,v. For pair moments, t²(1−t)² has normalized moments 1,1/2,2/7,5/28, from beta integrals. These give the stated p7/p8 relations.

Run `python3 -B verify.py | diff -u verify.txt -` for exact rational bookkeeping and moment verification.

The one-head and traditional paired-limit sections and m=4 identity have already passed independent review. The strengthened subsequence mask theorem also passed independent mathematical review. This is a written proof and exact arithmetic replay, not a native Lean certificate. No reliance on numerical searches.
