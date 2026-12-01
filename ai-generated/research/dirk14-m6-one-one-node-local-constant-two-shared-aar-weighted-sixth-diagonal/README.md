# Original real DIRK14 M6 (1,1), two shared roots: the weighted AAR sixth has zero diagonal

**Exact scope.** Take a real ordinary lower triangular width-19 order-14 tableau, full E11 and M6 double gain E7→E8 in the node-local constant-forward (1,1) [cleanless two-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=2. In either actual retained orientation assume its first six heads are nonzero-clock weighted, with the first two genuinely different proper marks and subsequent heads regular. The actual sixth diagonal is zero. This statement assumes no form of the seventh. A useful leading reciprocal moment relation on the six weighted clocks is obtained at the same time.

## 1. Literal rows and the true low bands

By the [raw boundaries](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md) and [two compensated banks](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md), the same fifteen representatives at raw 3 through 17 are retained, with the earlier-forward representative of the one real duplicate. Use the actual triangular advance T in the chosen true orientation, diagonal clock C, its compensated scalar column β and its true normalized low head R. A weighted inverse β is the real ordinary **class sum**, not a fixed Lobatto mass or an assumption about an individual raw weight. We use the shear against earlier same-clock sources where needed; it is a lower unitriangular similarity commuting with C. It preserves the diagonal. The initial h/d projections change a retained diagonal only by a multiple of an earlier deleted pivot row, whose retained later column is zero by triangularity. Thus the retained diagonal is the original literal one. We do not identify arbitrary off-diagonal raw taps with those of a different bank.

On the weighted prefix the clocks t₁,…,t₆ are distinct and nonzero and ρ_i=R_i/β_i is nonzero. Write a,b for the first two actual proper marks and z for the actual rational third from the [AAR primitive](../dirk14-m6-one-one-node-local-constant-two-shared-aar-weighted-fourth/README.md). With I integration from zero, φ=I[x(x−a)(x−b)] and the genuine normalization gives ρ=φ at a,b,z. No regular ratio at a pole is presumed.

The low degree and signed [Gram flags](../dirk14-m6-one-one-node-local-constant-gram-clean-exits/README.md) pay a scalar input βp advancing to βIp plus R·P1, R·P3, or R·P4 if deg p is at most four, five, or six respectively. In the reflected bank these are original Fubini identities: degree-five or degree-six p pairs against E7 or E6, so its actual product with the forward advance stays at total grade at most thirteen; the latter output is terminal-zero as in the [formal-cardinal primitive proof](../dirk14-m6-one-one-node-local-constant-shared-formal-cardinal-regular-budget/README.md). The genuine mask/d compensation adds only lower-band errors. On head inputs T R∈R·P1, T(R·P1)⊂R·P3, and T(R·P3)⊂R·P4. These are original paid F5, F6, F7 or M4, M5, M6, M7⁰ strips as appropriate, with no grade-eight equality.

## 2. The actual weighted diagonal from a nonzero fifth-degree fit

Let h₅=∏_{i≤5}(x−t_i). For Q∈P1 let p_Q be the unique polynomial of degree≤5 with p_Q(0)=0 and p_Q(t_i)=ρ_i Q(t_i) for i≤5. Put v_Q=βp_Q−R Q, an actual compensated vector vanishing through all five genuine weighted heads and the initialized clean. The projected mask, if retained, has no scalar or head input. The actual commutator K=C T−T C−T² on v_Q takes values in R·P4. Indeed for the scalar piece the modeled terms cancel by xI−Ix=I² and the degree-five error plus its one clock/advance and the degree-six errors lie in R·P4. For R Q with deg Q≤1 its advance lies in R·P3 and both further terms are in R·P4. Thus K v_Q is zero identically, since it vanishes through five distinct clocks where R is nonzero.

Write p₁ for the polynomial with Q=1 and d for its degree-five coefficient. We claim d≠0. If d=0, p₁ has degree≤4. Comparing the literal advances of βp₁ and R through the first five gives I p₁/ρ equal to an affine polynomial there, by the genuine R·P1 scalar and head bands. Since ρ_i=p₁(t_i), this is I p₁=p₁ times that affine at five nonzero distinct clocks. It also holds at the initialized zero because p₁(0)=0. The degree is at most five, so it is an identity. The first nonzero coefficient of p₁ forces the affine constant zero, and then coefficient comparison allows exactly one nonzero degree (the reciprocals 1/(j+1) are distinct). Hence p₁=c x^j for some 1≤j≤4. This contradicts ρ(a)=φ(a), ρ(b)=φ(b) for distinct proper positive a,b: their twelvefold ratios φ(a)/a^j and φ(b)/b^j differ, respectively, by

    −(a−b)(a²−ab+b²), b²−a², 3(b−a), 2(b/a−a/b).

Thus d is genuinely nonzero. By interpolation and cancellation of its leading term,

    p_x−x p₁ = −d x h₅.

At any new nonzero weighted clock w, put e=p₁(w)−ρ(w). The two actual mismatch values of v_1 and v_x at that row are β_w e and β_w w[e−d h₅(w)]. They cannot both be zero because β_w,w,d,h₅(w) are all nonzero. In particular some v_Q first has nonzero support at the actual weighted sixth v=t₆. At that row K v_Q=−δ₆² v_Q, since the two C,T diagonals cancel and every earlier input is zero. As K v_Q=0, δ₆=0. This is a genuinely weighted argument and uses no pure row.

## 3. A paid leading moment on the six weighted sites

Let p=x S, S∈P5, and Q∈P3 with p(t_i)=ρ_i Q(t_i) through the **first five** sites only. The genuine difference βp−R Q advances to zero through the sixth: before it the input is zero, and at it the only possible present value is multiplied by δ₆=0. Both inputs are at most grade six. The true scalar/pure model of the advance shows I p(t_i)/ρ_i fits a polynomial of degree≤4 on the six weighted sites, including the sixth. Let h₆=(x−v)h₅, μ_i=1/[ρ_i h₆′(t_i)], and N_j=Σ_{i≤6} μ_i t_i^j. The leading degree-five Lagrange coefficient gives

    L(S)=Σ_{i≤6} μ_i I[x S](t_i)=0

whenever the first-five matching holds. Taking S=h₅, Q=0, makes L descend to evaluation at the five earlier t_i. If its representing weights there are w_i, all Q∈P3 then give Σ_{i≤5} (w_i ρ_i/t_i) Q(t_i)=0. The exact five-node Vandermonde annihilator of P3 is spanned by 1/h₅′. Thus w_i=κ t_i/[ρ_i h₅′(t_i)]=κ μ_i t_i(t_i−v), whose expression vanishes at the sixth. Monomials S=x^k with k=0,…,5 give

    (1/(k+2)−κ) N_{k+2} = −κ v N_{k+1}.

Here κ≠0: otherwise the six consecutive moments N₂,…,N₇ would kill all the nonzero signed μ_i by the six-node Vandermonde, since all t_i are nonzero. This identity uses no later pure or weighted row and no individual sign assumption.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The replay verifies the true source inputs. There is no new native Lean theorem or unrestricted stage bound.
