# Original real DIRK14 M6 (1,1), two shared roots: five weighted RRA heads forbid a proper sixth

**Exact scope.** In the original ordinary real lower triangular width-19 order-14 tableau, full E11 and M6 double gain, take the node-local constant-forward (1,1) [cleanless two-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=2. In either actual retained orientation let the first three heads be two genuinely weighted regulars a,b and then a genuine first marked z, in that physical order (RRA). If actual fourth and fifth are weighted, actual sixth cannot be a proper marked repeat. This keeps both possible positions of the other marked first amplitude in the earlier prefix. It does not decide a pure-zero fifth, a weighted sixth, or a proper seventh.

## 1. Original chronology and two fixed earlier regular hull roots

Use the [physical retained boundaries](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md) and [genuine two-sided low chronology](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md). The two sequences are opposite on the same fifteen retained actual head positions, with the unique duplicate keeping its earlier-forward representative. In each actual clock variable let the other marked proper label be s, with J=(x−z)(x−s) and D=429 JΛ for the missing monic quartic Λ. Actual inverse β is the signed ordinary class sum. Genuine proper marked repeats are second nonzero-amplitude classes after the chronological same-clock shear, not a regular at a fixed proper label.

Both actual marked intervals overlap by the menu and the [original retained formal-cardinal argument](../dirk14-m6-one-one-node-local-constant-three-shared-three-three-exclusion/README.md) §1. Thus before a sixth at a proper second amplitude u∈{z,s}, the first five weighted heads contain both first marked amplitudes. They contain exactly three genuine regulars a,b,m. Their positions four/five can carry s or m in either order. There are exactly eight other regulars before the first u in the opposite genuine direction (counting every distinct actual regular class even if a regular with numeric zero occurs there). The [actual opposite formal-cardinal test](../dirk14-m6-one-one-node-local-constant-shared-formal-cardinal-regular-budget/README.md) has degree≤8 and is nonzero, so it is proportional to the actual hull H8 of those eight clocks.

Let B=(x−a)(x−b)(x−m). The [saturated missing-mass identity](../dirk14-m6-one-one-node-local-constant-two-shared-arr-weighted-fifth-proper-sixth-exclusion/README.md) §1 applies here too: using actual ordinary-minus-fixed degree-thirteen moments and the true opposite primitive at u, at each of the four missing d,

    B(d) is proportional to (d−θ) C_d/I_u(d),
    C_d=1/[β_d D′(d)],

with one common nonzero scale. The weights β_d and opposite lifted primitive I_u(d) refer to the fixed quadrature, not actual individual coefficients. Its explanation is the same two separately paid identities B(d)H8(d) proportional to P₀(d)²C_d and H8(d) proportional to P₀(d) I_u(d). Both components are paid by original order and actual chronology, independently of whether the first proper mark was first or third head. All factors canceled at missing d are nonzero.

Let Q_i interpolate d^i C_d/I_u(d) on the four missing d for i=0,1, with degree≤3. The true B is proportional to Q₁−θ Q₀=(x−θ)Q₀−[x³]Q₀ Λ. At each of the genuine earlier regulars **a,b** the actual ratio is ρ_t=κΛ(t)/(t−θ). They are off the pole and every fixed proper root. Since B(a)=B(b)=0 their two literal reads give

    φ(a) Q₀(b) − φ(b) Q₀(a)=0,
    Q₁(a) Q₀(b) − Q₀(a) Q₁(b)=0.

The first ratio calibration uses ρ_a=φ(a), ρ_b=φ(b) from the actual third proof, not any regular model at the marked z. The second is the alternate relation at these same two actual roots. Neither divides by Q₀ at an unknown clock or an amplitude at an active pole.

## 2. Exact (6,8) ratio projection from the fixed third mark

Apply the [true third-primitive result](../dirk14-m6-one-one-node-local-constant-three-shared-four-zero-exclusion/README.md) to the actual order a,b,z, obtaining φ=I[x(x−a)(x−b)] with nonzero genuine values at all three. Put r=b/a, H=r²−4r+1, g=−(r+1), G=rg. The actual equation z=aG/H has fixed proper z, hence

    A=zH,   a=A/G,   b=A/g,
    φ(a)=a⁴(2r−1)/12,   φ(b)=a⁴ r³(2−r)/12.

The true first three ensure r≠0,1,−1, H≠0, and z≠0. This is a different scale from the early fixed mark b in ARR. For a cubic q write q^h(A,V)=Σ_i q_i A^i V^(3−i). The two reads above, after clearing the true nonzero denominators and canceling a⁴, become

    f₀=(2r−1)Q₀^h(A,g)−(2−r)Q₀^h(A,G)=0,
    f₁=Q₁^h(A,G)Q₀^h(A,g)−Q₀^h(A,G)Q₁^h(A,g)=0.

In f₀, G=rg and (2r−1)−(2−r)=3(r−1), so the exact divisor r−1 follows by differences of powers. Its degree is at most seven prior to division and at most six afterward. In f₁ the terms correspond to pairs i>j with the factor

    A^(i+j) g^(6−i−j) [r^(3−i)−r^(3−j)].

Since 1≤i+j≤5, this has the exact allowed divisor H(r+1)(r−1). Its degree is at most twelve before division and at most eight afterward. Both performed divisions are monic products of genuinely forbidden initial factors. There is no finite evidence in the proof of either factor or any sign assumption on r.

## 3. Complete independent arithmetic and characteristic-zero lift

At 1237, 202751 and 202987 the six fixed proper roots split simply. Both replay modes verify all sixty assignments per prime, every ordered z,s and both possible proper sixth targets. All fixed integral/cardinal/interpolation quantities used are checked units. The degree bounds are full (6,8) for every assignment. Standard replay finds constant gcd with FLINT; independent stdlib direct replay reconstructs Newton interpolation and both quotient coefficients by the explicit divided powers and the pairwise alternant, checks multiplication back to the original equations, and verifies the full fourteen-column padded determinant. It also reconstructs the reflected primitive at the genuine target.

Over the original characteristic-zero fixed splitting field, both denominators and the exact monic divisions specialize as checked at a place of any of these complete primes. A putative actual common finite r would force the original padded determinant zero. This cannot reduce to the checked nonzero value; no integrality of r or the unused fourth/fifth clock is needed. Full declared degrees retain projective checks without discarding a branch. Nothing excludes the actual pole from the proper marked clocks, and no new width conclusion is asserted.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

FLINT standard and independent standard-library direct arithmetic. No native Lean theorem is asserted.
