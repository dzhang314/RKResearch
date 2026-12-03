# Original real DIRK14 M6 (2,2): no proper nonformal shared clock in the twelve-head unheaded chart

**Scope.** An original real ordinary 19-stage lower triangular order-14 RK tableau with full \(E_{11}\), the actual \(M_6\) double gain, \(k=z=2\), live numerical \(q,bw\), exactly twelve heads, unique proper formal clean \(a\) unheaded, and true escaping fourth. This excludes the entire **proper nonformal unheaded shared** \(\theta\) placement \(\theta\ne0,1,a\) of the placement theorem. It includes every placement of the three later \(\theta\) raws, not only a first return at raw6. The original origin and proper-formal reverse-clock placements, a headed proper formal clean, the invariant fourth, other head counts and other gain placements are not covered. No new unrestricted width bound is claimed.

## 1. A single exact family of absolute poles

By the [separate forward quotient](../dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-forward-four-heads/README.md), the original first four distinct nonzero exterior head detections satisfy the two **degree-five scale equations** in the [four inverse poles theorem](../dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-four-inverse-poles/README.md). They use \(F(T)=D(T)/(T-a)\), where the original fixed \(a\) is a proper root of
\[
 D(X)=429X^6-1287X^5+1485X^4-825X^3+225X^2-27X+1.
\]
For each candidate \((x,t)\) of this necessary family, its measured absolute pole has the form
\[
    \omega=t\,\frac{x-H_x}{1-H_x},\qquad
    H_x=\frac{F(tx)}{R_xF(t)},\qquad
    R_x=\frac{x^3(x-2)}{1-2x}.
                                                               \tag{1}
\]
The actual forward \(\theta\) must be such an \(\omega\) at the **original** \(a\). In reverse, compensation of the true \(d\) pivot gives the same two necessary scale equations with \(1-a\) in place of \(a\), and the same (1) is now the actual absolute \(1-\theta\); this is the inverse theorem, not a reversal of the original stage matrix. In particular the two causal projections are on their own original physical banks and remove different literal pivots. Their quotients are not asserted to be order-14 tableaux. Their shared data are the same physical \(\theta\) and the fixed clean-root reflection, which is legitimate because \(D(1-X)=D(X)\) and \(D(1-T)/(1-T-a)=-D(T)/(T-(1-a))\).

At every actual head, the earlier proofs ensure the physical guards: distinct nonzero detected clocks, actual nonzero \(R_x\) and \(F(t)\), and no first-head/pole collision. Hence \(1-H_x\ne0\) by the actual affine slope relation. The guard factors removed from the characteristic-zero Sylvester determinant were exactly ones forbidden by these same original head conditions, now valid separately in each orientation. Whatever other restrictions a full tableau may require, its guarded \(x\) is a root of the exact residual \(S_a\) of degree 60 forward or \(S_{1-a}\) of degree 60 inverse. No sixth inverse mark, or fixed ordering/positivity of x and t, is used.

## 2. A complete real comparison, embedding by embedding

For each of the six original real roots of \(D\), use an ordered rational sign bracket (radius \(10^{-130}\)); brackets are distinct in \((0,1)\), and ordinary degree proves one root in each. The exact polynomial symmetry is replayed: if \(a\) is the \(j\)-th root in increasing numerical order, then \(1-a\) is the \((7-j)\)-th root. This sorting is only a naming of the fixed roots, never of actual stage clocks. Coefficients of \(S_a\) are exact in the six-dimensional original number field by the pinned arithmetic parent; standard and direct modes reconstruct them by different algorithms. They are evaluated with an enclosure of that actual fixed \(a\), not with a center serving as a root.

For each of these six \(a\)'s:

1. Certify 60 disjoint complex disks, radius \(10^{-72}\), each containing one root of the enclosed residual polynomial. This counts all 60, with the declared leading nonzero also checked. Every disk not centered on the real line is certified disjoint from it. A real-centered disk with one root has a real root by conjugation.
2. At each real \(x\) enclosure, certify five disjoint complex disks of radius \(10^{-42}\) for the first exact scale polynomial (nonzero leading guard checked). Every possible real common \(t\) is enclosed in a real-centered disk. Exclude only those real \(t\) disks where the second exact equation provably cannot vanish. In the replay exactly one possible real enclosure remains per real \(x\) enclosure; retaining it does **not** claim it solves the two equations.
3. For each retained pair certify all denominators in (1) as nonzero by interval arithmetic and enclose \(\omega\). Compare every such \(\omega\) at root \(j\) with the complement \(1-\omega'\) of **every** enclosure at root \(7-j\). Each pair is disjoint, with distance greater than \(1/2000\).

Therefore the same absolute original \(\theta\) cannot belong to both causal families. The proof covers poles anywhere on the real line, not just \(0<\theta<1\); it tests necessary candidate supersets without needing any feasible tableau or additional grade.

### Directed and independent rational replays

The standard backend uses the validated complex root enclosures of FLINT/Arb; it verifies that every validated root lies inside exactly one recorded disk and checks disjointness of the rational disks. The independent direct backend uses no floating-point inclusion predicate. For each polynomial with real enclosed coefficients and each rational complex center \(z_0\), bound \(|P(z_0)|\) from above, \(|P'(z_0)|\) from below, and \(|P''|\) from above by \(B_2\) throughout the disk of radius \(r\). It checks the strict rational inequality
\[
       |P(z_0)|+\tfrac12 r^2 B_2 < r|P'(z_0)|.
\]
The second-derivative bound is the positive coefficient majorant at \(|\Re z_0|+|\Im z_0|+r\). Taylor's formula along the disk segment and Rouché's theorem give exactly one simple root inside the disk for every admissible point polynomial with those coefficient enclosures. Rational interval endpoints are always rounded **outward** to the 1024-bit dyadic grid. This suffices for all signs, divisions and pairwise separations; the decimal centers merely propose disks and are never assumed correct. The common recorded outputs are:

| Fixed root index \(j\) | Real forward candidate intervals | Real inverse candidate intervals at \(7-j\) |
|---:|---:|---:|
|1|26|30|
|2|26|26|
|3|30|22|
|4|22|30|
|5|26|26|
|6|30|26|

They bound the necessary families as intervals (not as distinct feasible absolute poles). The arithmetic is real inclusion/disjointness; split-prime arithmetic is only in the parent for exact square-freeness/degree transport and is not used to declare any unknown real stage parameter infeasible modulo a prime.

## 3. Reproduction

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -  # needs python-flint
bash replay.sh direct | diff -u replay.txt -  # standard library, exact fractions
~~~

The two direct pins are the separate forward quotient and the exact four-inverse-poles arithmetic. Set `RK_M5_INPUT_ROOTS` to a colon-separated list of research roots if those inputs are in separate trees. `centers.json` and the independent checker are in this packet; no raw6 return proof or arithmetic parent is required to reproduce this comparison. `make_centers.py` is an optional independent center generator and is not trusted by either validation backend. No native Lean result is claimed.
