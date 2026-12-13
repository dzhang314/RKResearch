# Asymmetric forward/reverse count for explicit tableaux
Written proof using the independently reviewed local two-jump lemma and the existing paid grade-five result. Not formalized in Lean. All repository paths below are relative to ai-generated/.

**Statement.** Suppose a strictly explicit tableau over a field has an output L of rooted order r≥12 for the functional ℓ_m(P)=∫₀¹(1−x)^m P(x) dx / m!, where the integral means a formal primitive, and (m+r)! is nonzero. Then the prefix through the last nonzero entry of L has length at least
  B(r) = 2r−6 + Σ_{k=3}^{M} (r+4−8k²),  M=floor(√((r+2)/8)).
A sum with upper bound below 3 is zero. Ordinary ERK of order p≥12 therefore needs s≥B(p) over any nonzero commutative unital ring. In particular B(256)=886. The same conclusion for arbitrary m applies to the actual taps L=bᵀ A^m over fields when the order, prime and prefix budgets above hold. Below, “order” always means at least the indicated order.

## Why cut near the end?

At grade j, U=F_j is the space of numerical vectors produced by linear combinations of rooted profiles with zero polynomial model. The next increment has to absorb both multiplication-by-clock and integration errors. The local lemma says a single increment cannot do both when just seven independent polynomial columns remain. The moments still distinguish those seven columns long after the midpoint. Cutting at F_{r−5} counts every such increment and retains enough room for three independent reverse rows. Larger polynomial windows force still larger increments, via the Moenius commutator rank bound, and these contribute on *both* sides of the midpoint.

## Exact budgets and endpoint count

Keep the chronological prefix ending at the last nonzero L coefficient. Strict triangularity preserves all rooted profiles there, including products. Define E_j,F_j from full rooted stage profiles as in lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md, with grade = tree order minus one and f_j=dim F_j, g_j=f_{j+1}−f_j. In particular x is the formal variable and c=A1, C=diag(c). Exactness is paid through grade r−1.

**Separation.** If P(c)∈F_j with deg P≤d and max(j,d)+d≤r, the pair (0,P) exists at grade max(j,d). The explicit first stage yields P(0)=0, so P=xQ. Multiply by x^a for a=0,…,d−1 and apply L, obtaining ℓ_m(x^{a+1}Q)=0. The d-by-d matrix is ((1+a+b)!/(m+2+a+b)!) indexed by a,b=0,…,d−1. It is invertible by the anchored determinant in 'The two polynomial calculations behind the count' of 01 above (parameters a=1,b=m,h=d, cost (m+2d)!). Thus P=0.
* j=r−6, d=6: tests a=0,…,5 have grades r−6,…,r−1, hence rooted sizes r−5,…,r. At j=5 use max(5,6)=6, hence grades 6,…,11. In particular r=12 never needs grade 12.
* j=r−5, d=5: tests a=0,…,4 have grades r−5,…,r−1, rooted sizes r−4,…,r. Thus E_{r−5} contains a direct sum of F_{r−5} and six polynomial columns.
* For **every** 5≤j≤r−6 take d=6. Since F_j vanishes at stage one, A F_j+C F_j⊆F_{j+1}, and the primitive errors of polynomials of degree ≤5 lie in F₆, the local lemma gives g_j≥2. The interval includes both ends, so there are r−10 increments. At r=12 these are 5→6 and 6→7, not just 5→6.

**Reverse rows.** Use the same argument as 'The reverse rows and the five-stage impossibility needed below' in 01, at a different cut. Write Y=I−C,
  h₁=(m+1)LA−LY,  h₂=(m+2)LYA−LY²,
  V₀=span(h₁), V_{k+1}=V_k+V_k A+V_k Y+span(h₂).
Each h₁ or h₂ vanishes on all profiles for which its added degree 1 or 2 fits, by the formal identity (m+1)ℓ_m(JP)=ℓ_m((1−x)P) and its shift. In V₃, h₁ may have three additional letters, h₂ at most two. Hence V₃⊆E_{r−5}^⊥ since (r−5)+4=r−1. Each V_k⊂V_{k+1} for k=0,1,2: at equality V_k is invariant under A,Y and contains h₂. Right multiplication by the diagonal pseudoinverse Y† preserves V_k by interpolation. For z=LY we have zY Y†=z; thus z−(m+2)z A Y†∈V_k. Since AY† is strictly lower triangular, this implies z∈V_k. Impossible because z1=(m+1)/(m+2)!≠0 and V_k annihilates 1. Consequently dim V₃≥3+[h₁≠0]; we use only 3.
It follows that
  s≥9+f_{r−5} ≥ 9+5+Σ_{j=5}^{r−6} g_j ≥ 2r−6.
The one additional input f₅≥5 is the existing proof in 'Why a separated explicit stage algebra has dim F₅≥5' of 01. It applies to the original weighted profiles, using 2·5≤r. At r=12, s≥9+5+2+2=18. This argument covers both parities identically.

## Larger increments: why the Moenius estimate applies to FULL F_j

Reference: research/moenius-asymptotic-lower-refinement/README.md, steps 2–3, 'A further finite refinement', 'Explicit methods: use the first stage'. Its paired-block inequality is ascribed there to M. Moenius, *Explicit Runge–Kutta methods of order p need Θ(p³⁄²) stages*, Lemma 5.2. One must not infer growth of full F from inclusion of a caterpillar subspace. Here is a direct verification for F.

Set d=min(j+1,r−j,⌊r/2⌋), N=d+1, g=g_j. Now max(j,d)+d≤r. The chronological elimination in the local lemma with U=F_j, V=F_{j+1} gives an isomorphism E:K[x]_{≤d}→K^N, diagonal X, strictly lower triangular B, and a space W of dimension at most g such that
  E(xP)−X E(P), E(JP)−B E(P) ∈ W for deg P≤d−1.
The primitive differences are in V because d≤j+1. No other closure assumptions enter. Let T=E∂E^{-1}. The identity P=P(0)+JP' gives rank(I−BT)≤g+1. For a chronological cut after i, the span of the first i unit rows and the first i rows of T has dimension ≤i+g+1, since each unit row is a combination of those T rows and rows of I−BT. Its dimension also equals i+rank T[1..i,i+1..N]. Thus every such strict upper cut has rank ≤q=g+1.

For D(P)=E(xP)−X E(P), the identity (xP)'=P+xP' gives
  (I+XT−TX)E(P)=T D(P)−D(P') for deg P≤d−1.
On a codimension-one space the image lies in TW+W, so ρ=rank(I+XT−TX)≤2g+1.

**Paired-block proof, including end blocks.** Write I+XT−TX=ab, inner dimension ρ≥1 (the diagonal entries are 1). Suppose N≥(2q+1)ρ+1. Partition into ρ+1 consecutive blocks, first and last of size at least q+1 and interior blocks of size at least 2q+1; this uses exactly the indicated minimum size. For every block D choose row λ_D killing T[D,after] on the left and column ν_D killing T[before,D] on the right such that λ_D ν_D≠0. These choices exist: the sum of the two nullities exceeds |D|, since the endpoint blocks have only one nonvoid cut and each interior block has at most two. Over K(z), let R_D=(zI−X_D)^{-1} and pair λ_D R_D a_D with b_H R_H ν_H. For D earlier than H their pairing vanishes by
  R_D (X_D T[D,H]−T[D,H]X_H) R_H = R_D T[D,H]−T[D,H]R_H
and the two null conditions. For D=H the same difference has only simple poles, whereas λ_D R_D² ν_D has a nonzero double-pole coefficient at some node: their sum is λ_D ν_D≠0, even with repeated nodes. The triangular matrix of pairings would have rank ρ+1, impossible. Thus
  N≤(2q+1)ρ≤(2g+3)(2g+1)=4(g+1)²−1,  g_j≥G(N)=⌊√N/2⌋.

**Summing.** We may count g_j≥max(2,G(d+1)) on 5≤j≤r−6. Each integer layer G≥k for k≥3 is present iff d≥4k²−1. This needs r≥8k²−2, and exactly the indices 4k²−2≤j≤r−4k²+1 qualify. All are in our interval; their number is r+4−8k². At the threshold there are two, not one. At r=8k²−3 there are none because of the floor(r/2) cap. This proves B(r).

**Comparison with the prior reflected explicit bound.** In the notation of the prior README the quantity is max_{0≤J≤r−1}(d_J+1+Σ_{0≤j<J}G(d_j+1)) with d_j as above. For r≥12 it is attained at J=r−2: on the increasing or constant part this expression is nondecreasing, on the decreasing part its change is G(d_j+1)−1, nonnegative until d_j=2. No nonzero G is lost at that J. Counting layers k≥1 therefore gives
  B_old(r)=3+Σ_{k=1}^{M}(r+4−8k²).
For r≥30 both k=1,2 are present, contributing r−4 and r−28. Hence B(r)−B_old(r)=2r−6−3−(r−4)−(r−28)=23. At r=30 the two values are 54 and 31. At 256, M=5 and B=506+188+132+60=886 versus 863. The asymptotic leading coefficient stays √2/6. This comparison is with the reflected explicit formula, not the maximum of all earlier special-case bounds.

**Specialization.** Apply with m=0 and r=p after taking any maximal-ideal quotient of a nonzero commutative unital ring satisfying the denominator-cleared order equations. The tall equation forces p! to be a unit; the field has characteristic 0 or >p and the tableau remains strict. The prefix through the surviving last nonzero weight cannot be longer than the original stage count.

## Optional uniform finite consequence

For every p≥1, ordinary explicit methods as above have
  s≥590 p^(3/2)/(197√197) ≈ 0.2133794898 p^(3/2).
This constant minimizes the proved envelope, not necessarily the true stage function.
For p≤11 use s≥p. On 12≤p≤29 use 2p−6. For M≥2 the envelope equals
  26+M(p+4)−(4/3)M(M+1)(2M+1).
On any interval where the envelope is affine ap+b with a>0, its ratio to p^(3/2) has no interior minimum (the derivative has sign −ap−3b). Check both sides of each change: for k≥3, the value immediately before, at p=8k²−3, is (16k³−12k²−k+75)/3; at p=8k²−2 the value is (16k³−12k²+2k+78)/3. For each ratio, the derivative with respect to k has sign respectively
  64k³−(256/3)k²−1152k+2,  64k³−(256/3)k²−1216k−8/3.
Both are positive for k≥6 (substitute k=6+x). Thus it suffices to check p in {12,29,30,69,70,125,126,197,198,285,286}. Exact integer comparison 197³ B(p)²≥590² p³ gives equality only at 197. This proves the assertion without a numerical extrapolation.

Endpoint arithmetic, plus p=196 as a check immediately to the left:
   p    B(p)     197³ B(p)²−590² p³
  12      18             1875584052
  29      52            12183277692
  30      54            12895207668
  69     132            18858996252
  70     136            22010519008
 125     301            12795626673
 126     306            19551260628
 196     586             4359025108
 197     590                      0
 198     596            13670160368
 285    1031            68522916953
 286    1038            94129613012
