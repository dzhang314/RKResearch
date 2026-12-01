# Original real DIRK14 M6 (1,1), two shared roots: no pure numeric-zero sixth after AAR

**Exact scope.** In the original real ordinary lower triangular width-19 order-14 tableau, full E11 and M6 double gain E7→E8, take the node-local constant-forward (1,1) [cleanless two-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=2. In either actual retained orientation, after two distinct marked heads followed by three new weighted regular heads (AAR with its weighted fourth and fifth), the actual sixth cannot be a pure head at numeric zero. **There is no premise about the seventh.** The proof is a grade-six signed moment argument, with two small fixed-label replay gates. It does not exclude a weighted sixth or the full two-shared chart.

## 1. Literal pure support and the actual commutator at grade seven

Use the [raw boundaries](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md) and [true compensated banks](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md). The fifteen head representatives are raw 3 through 17, retaining the earlier-forward representative of the sole physical duplicate. Each bank has an initialized clean at clock zero. Use its actual triangular advance T, clock multiplication C, compensated scalar column β, and true normalized low head R. Before shear the inverse β is an ordinary **class sum** at any retained head, not a fixed Lobatto mass or an assumption on a raw individual weight. The genuine same-clock shear against the clean at zero makes the later numeric-zero head pure, i.e. β=0 and R≠0 at its actual physical position, without deleting it. The shear is an invertible lower unitriangular similarity, hence leaves the diagonal unchanged. Also the h/d compensation of a retained diagonal only subtracts a multiple of the earlier pivot row, whose column at the retained index is zero by triangularity. Thus the diagonal determined below is the literal retained physical diagonal in either orientation. At five preceding genuine weighted heads let the distinct nonzero clocks be t_i=(a,b,z,m,n) and the nonzero true ratios ρ_i=R_i/β_i. The two marks a,b are proper and distinct. The [actual AAR prefix](../dirk14-m6-one-one-node-local-constant-two-shared-aar-weighted-fourth/README.md) gives

    p₃=x(x−a)(x−b),    φ=I p₃,
    z=−ab(a+b)/(a²+b²−4ab),    ρ(a)=φ(a), ρ(b)=φ(b), ρ(z)=φ(z),

after one common nonzero normalization, where I is integration from zero. Both orientations have the same fixed proper sextic in their local variable, because D(1−x)=D(x). No regular profile is evaluated at a pole; m,n need not lie in the integration interval.

The true projected [Gram flags](../dirk14-m6-one-one-node-local-constant-gram-clean-exits/README.md) and [two-sided grade-six primitive](../dirk14-m6-one-one-node-local-constant-shared-formal-cardinal-regular-budget/README.md) give the following exact strips. A scalar input βp of degree at most five advances to β I p plus R·P3, and degree at most six to β I p plus R·P4. For the reverse statement pair the original weighted input against E7 or E6 respectively: the original rooted product with its advance has total grade at most thirteen, hence Fubini gives the same error in M6 or M7⁰. At grade seven it vanishes at the original terminal because A e_s=0 and I p(0)=0. The d-only correction advances into the same paid band, as proved in the formal-cardinal theorem; forward mask correction likewise costs no higher grade. Also T R belongs to R·P1, T(R·P1) belongs to R·P3, and T(R·P3) belongs to R·P4, by the actual forward/reflected lower flags. The same-clock shear commutes with C, preserving all these strips.

Interpolate the unique polynomial p of degree at most five with p(0)=0 and p(t_i)=ρ_i. Then v=R−βp vanishes through the five weighted heads and the initialized clean, and at the pure sixth equals its nonzero R value. For the actual commutator K=C T−T C−T², its value on R lies in R·P3. Its value on βp lies in R·P4: the degree-five scalar error and its single clock/advance, and the two degree-six scalar errors, are all paid there; their scalar parts cancel by xI−Ix=I². Hence K v∈R·P4. By literal triangularity K v vanishes through the five earlier heads. The nonzero R values at their five distinct clocks force the degree-at-most-four multiplier to vanish identically. At the pure sixth (the first support of v), the two C,T terms cancel on the diagonal, and T² reads its diagonal squared times v. Thus K v=0 forces the actual pure sixth diagonal to be zero. This step uses no grade-eight commutator strip, no seventh row, and no assumption on a weighted ratio at the pure row.

## 2. A signed reciprocal moment collapse from all genuine degree-six matches

For every Q∈P3, let p be any polynomial of degree at most six with p(0)=0 and p(t_i)=ρ_i Q(t_i). Such p exist, e.g. anchored degree-five interpolation. The actual difference βp−RQ vanishes through the five weighted heads. At the pure sixth its input may be nonzero if Q(0)≠0, but its **advance** still vanishes through that row because the actual diagonal was just proved zero. Its true advanced scalar model is β I p and its error belongs to R·P4. Consequently I p(t_i)/ρ_i fits a degree-at-most-four polynomial whose value at zero is zero. No division by the pure scalar source is used here. It is essential that Q can range over **all** P3 rather than only those Q with Q(0)=0.

Let h(t)=∏_i(t−t_i). By Lagrange evaluation at zero, and after dividing the fixed nonzero product of the five t_i, this fit gives

    Σ_i μ_i (Ip)(t_i)=0,      μ_i=1/[ρ_i t_i h′(t_i)].

Write p=t S, S∈P5. When S=h and Q=0, the same identity says that the linear functional L(S)=Σ_i μ_i I[t S](t_i) annihilates h. Since h spans the kernel of evaluation on the five distinct clocks in P5, there exist weights w_i with L(S)=Σ_i w_i S(t_i) for all S∈P5. For all Q∈P3, choose the unique degree-at-most-four S interpolating ρ_i Q(t_i)/t_i, so that

    Σ_i [w_i ρ_i/t_i] Q(t_i)=0.

By the five-label Vandermonde rank this annihilator is exactly the span of (1/h′(t_i))_i (the leading Lagrange coefficient). Therefore w_i=κ t_i/[ρ_i h′(t_i)]=κ μ_i t_i² for some scalar κ. In particular for S=t^k with k=0,…,5,

    (1/(k+2)−κ) M_k=0,   M_k=Σ_i [t_i/(ρ_i h′(t_i))] t_i^k.

All six reciprocals are distinct. At least one M_k is nonzero for k∈{0,1,2,3,4}, since the Vandermonde matrix there is invertible and the five displayed weights are nonzero. Thus exactly one moment among degrees zero through five is nonzero, at k∈{0,1,2,3,4}. Applying the functional to h gives h_k=0, where h_k denotes the coefficient of t^k. On P4 it acts as M_k times the degree-k coefficient. The Lagrange basis polynomials yield the exact identities

    t_i/ρ_i = M_k [t^k] h(t)/(t−t_i).

This argument does not assign positive signs to any of the actual weights, forbid clocks outside [0,1], or discard clock one. It uses the actual pure zero as a sixth physical coordinate, not as a sixth weighted node.

## 3. Every possible surviving moment fails at the actual first three clocks

Write A(t)=(t−a)(t−b)(t−z)=t³+α t²+γ t+δ and h=A(t)(t²−S t+N), with S=m+n, N=mn. In particular δ,N are nonzero.

* **k=0** is impossible since h₀≠0. A sole index k=5 was already excluded by Vandermonde on P4.
* **k=1.** Put Y₁(t)=t³+h₄t²+h₃t+h₂, the evaluation polynomial for the coefficient [t^1] h(t)/(t−t_i). At any t=a,b,z the identity A(t)=0 simplifies it to S δ/t+N(t+α). The required h₁=0 gives S δ=N γ, and this simplifies Y₁(t) to −Nδ/t². The reciprocal formula then says φ(a)/a³=φ(b)/b³. Their actual values are (2b−a)/12 and (2a−b)/12, distinct.
* **k=4.** The coefficient is identically one, so φ(a)/a=φ(b)/b. The difference of their twelvefold actual values is −(a−b)(a²−ab+b²), nonzero over the reals for these definite distinct proper marks.
* **k=3.** The coefficient is t_i+h₄. Thus the three known values y_t=t/φ(t) at t=a,b,z are affine in t. The determinant of the rows (1,t,y_t) must vanish.
* **k=2.** The coefficient is t_i²+h₄ t_i+h₃. With d=1/M_k, h₄=α−S, h₃=γ−Sα+N, its three literal reciprocal equations and h₂=δ−Sγ+Nα=0 require consistency of the augmented matrix

      row for t=a,b,z:       (t+α, −1, y_t, t²+αt+γ)
      final coefficient row: (−γ, α,  0,   −δ).

  Its 4-by-4 determinant must vanish. This necessary test never divides by an unknown reciprocal scale or by a guessed h coefficient.

The two tiny fixed determinants are nonzero at each of 1237, 202751 and 202987 for all fifteen unordered distinct proper pairs. The inputs are monic D/429 with all six distinct nonendpoint residue roots, verified by product reconstruction; the rational third and primitive denominators are all verified units. A genuine characteristic-zero zero would therefore specialize to one of those false equalities. The fixed data are symmetric in the first two arguments only after the true causal reads, so checking unordered pairs loses no physical ordering. The standard-library replay also verifies the k=2 obstruction independently by interpolating the three y_t, using the nonzero quadratic lead from k=3, and directly reconstructing the impossible nonzero coefficient h₂. Neither later weighted clock, any raw weight, nor an affine pole is reduced. There are no suppressed singular or infinite moving parameter cases.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

This supersedes only the earlier pure-zero sixth pocket; a genuinely weighted sixth and regular seventh require other arguments. No native Lean theorem or unrestricted real stage result is asserted.
