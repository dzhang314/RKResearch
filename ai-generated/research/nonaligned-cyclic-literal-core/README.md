# A cyclic first residual forces literal raw axes and a stable pure mask

**Scope.** Written consequences for the original strict eighteen-stage ordinary order-twelve tableau with f5=5, f6=6, nonzero first residual ℓ, ℓ not a clock eigenrow, and actual second adjoint space not clock-invariant. The algebraic parts through Section 3 hold in characteristic-zero fields. The final exclusion joins the pinned written real stable and low-zero results; it is not a new numerical bound or a new end-to-end Lean proof. None of the arguments averages or relabels physical stages.

Use the pinned cyclic support analysis for (a) L_j = ℓᵀ P_{j−1}(c) and L_j=Ann(E_{11−j}) through j=5, (b) twelve to fourteen actual distinct active ℓ clocks with at most two repeated original nonzero coefficients beyond one per clock, (c) the full E5 restriction to any single clock fibre and any set of at most five original coordinates, and (d) the genuine forward form F5=U+wP_{r−1}(c), F6=U+wP_r(c) with U clock-invariant and dim U+r=5, r≥2. It also supplies the true paid b·F5⊂L5 and all the actual numerical clock steps E6→E7→E8→E9. Physical indices below are one-based.

## 1. The invariant part is a literal original coordinate span

For a column u∈U, take its restriction to one numerical clock, extended by zero off the clock. Clock invariance puts this mask m_x(u) in U⊂F5⊂E5. The genuine product of two numerical E5 columns belongs to E10, so ℓ times m_x(u) annihilates E5. This row is supported in one physical clock fibre, where the measurement E5 is onto. Thus it is zero coordinatewise. As x varies, u vanishes on every physical ℓ-active row.

For any f∈F5 the paid b·f belongs to L5=ℓᵀP4(c), so it vanishes at every ℓ-null coordinate. In particular u vanishes on every b-live ℓ-null coordinate as well. Finally each u∈F5 vanishes at the literal strict origin. Therefore U is supported on precisely the following candidate coordinates:

    S ≔ {i>1 : b_i=0 and ℓ_i=0}.                           (1)

For each i∈S, its literal axis e_i is in E6 since every actual annihilator L5 vanishes there. The six original moment probes of e_i vanish because b_i=0, and its literal origin is zero because i>1. The native anchored pure detector at q=j=6 puts e_i in F6. A numerical F6 column supported in one clock belongs to U by the true effective-head escape. Thus e_i∈U and

    U = span{e_i : i∈S}.                                    (2)

In particular dim U is exactly the count of those physical coordinates, not the number of their numerical abscissae.

## 2. The two possibilities for the original pure mask

For every 0≤a<r the actual pure grade-five head c^a w gives

    b·(c^a w) = ℓ·P_a(c),       deg P_a≤4,                   (3)

since its b-weighted row lies in L5. At every ℓ-active physical coordinate, (3) makes X^{r−1}P_0 and P_{r−1} agree. These polynomials have degree at most 4+(r−1)≤8; there are at least twelve distinct actual active abscissae. Hence X^{r−1}P_0=P_{r−1} identically and deg P_0≤5−r=dim U (unless it is the zero polynomial).

If P_0=0, the entire F6 is in the original zero-weight mask: this follows from (2), b·w=0, and the true F6 expression. If P_0≠0, on at least 12−dim U≥9 distinct ℓ-active clocks the physical weight and head are both nonzero, because b_i w_i=ℓ_i P_0(c_i). A head multiplier of degree ≤r (with r≤5) which vanishes at all living rows must therefore be identically zero. Thus with B=diag(b) the visible alternative has

    F5∩ker B = F6∩ker B = U.                                 (4)

This proves stability of the raw pure mask automatically in the visible cyclic case; the stability is not assumed from a clock-invariant whole F6.

There are at most dim U distinct raw ℓ-active clocks by (3); adding the at most two repeated active coefficients and the literal core (2), the total number of physical raw entries is at most 2 dim U+2, plus one only if the literal origin is both raw and ℓ-null. The existing stable real anchored estimate is sharper, namely at most 2 dim U+1. Neither bound counts weighted pools in place of individual zeros.

## 3. Stronger chronology: all late raw coordinates are ℓ-active

First the effective head in the given true chart has at least r+4 clock values modulo U. For j=7,8,9 consider the exact surjections onto E_j

    (P,u,Q) ↦ P(c)+u+wQ(c),
    deg P≤j,   u∈U,   deg Q≤r+j−6.                           (5)

They follow from the measured numerical C-steps from the exact grade-six decomposition. The formal domain dimensions are 15,17,19 compared with actual dimensions 14,15,16, so their kernels have dimensions 1,2,3. At j=7 there is no nonzero kernel with scalar part P=0: the native head has strictly more than r+1 effective clocks, while deg Q≤r+1. On each effective fibre a pure relation would force Q=0 there, since U is stable under the fibre masks, and so Q, then u, is zero. Choose a nonzero relation at j=7. Its actual formal clock shifts (P,u,Q)↦(XP,Cu,XQ) lie in the successive kernels; at each grade the three or fewer allowed shifts are independent by their nonzero scalar parts P, XP, X²P. They exhaust the measured kernels. In particular no nonzero pure head relation exists in the domain at grade nine. If there were fewer than r+4 effective head clocks, a nonzero polynomial of degree at most r+3 vanishing there would give such a relation, since all its remaining fibre reads are paid inside U. Consequently at least r+4 effective head clocks occur, and any actual F6 vector confined to at most three numerical clocks lies in U: its head polynomial of degree at most r would have at least r+1 other effective roots.

Suppose any physical row at or after row thirteen is both raw and ℓ-null, and let k be the last such row. By (2), e_k is in U⊂F5. Thus A e_k belongs to F6 and is supported on at most five later physical sites. The pinned full E5 restriction to any such support, using the true product F6·E5, gives b·(A e_k)=0 coordinatewise. Therefore its nonzero coefficients, if any, are at later raw rows, necessarily ℓ-active by choice of k.

On these at most five physical sites, L5=ℓᵀP4(c) annihilates A e_k; ordinary finite Vandermonde separates the pooled values of ℓ·(A e_k) on each of its clock fibres. A fibre with only one nonzero coefficient cannot survive, because each is ℓ-active. There are at most two repeated ℓ-active clock fibres globally by the pinned cyclic support bound. Hence A e_k is supported on at most two clocks and lies in U by the preceding degree comparison. But every U vector vanishes at all ℓ-active rows by Section 1, so A e_k=0. The real physical source column with original b_k=0 would be deletable at order twelve, contradicting the native characteristic-zero stage floor. This contradicts any such k, not only the last ordinary raw coordinate.

## 4. Short written real exit without the growing-mask cases

In the first alternative P_0=0 in Section 2, use the independently pinned written complete wholly-raw F6 exit. In the other alternative (4) is the actual stable raw pure mask, with f5=5,f6=6. The pinned complete low-zero dispatch excludes all at most five physical raw weights over the reals. The pinned stable-high-zero result excludes seven or more outright, and at exactly six leaves only actual alignment. Our actual nonalignment excludes that last exception. So the complete stated real cyclic subcase follows without using any of the growing-mask dispatch. In particular a later formalization may focus just on the truly stable real endpoints after this algebraic ingress. This proof does not exclude the eigenrow or invariant-second alternatives independently of their own branches.
