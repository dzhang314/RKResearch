# Original real DIRK14 M6: guarded unsaturated affine-factor nonzero-pool exits

**Exact scope.** Original real ordinary lower triangular order-14 width-19 RK, full E11, double gain E7→E8 (original M6), actual z=1 and k=1 or 2, some numerical q pool nonzero, f5=3, and node-local actual reverse cubic d (automatic at k=2). Let the true F4 have head v=w L_f(c) after subtracting the actual core, where L_f is nonzero affine. For genuinely affine L_f with root ν:

* If k=1, the chart is impossible unless the true reverse quartic factor L_r is proportional to L_f.
* If k=2, the chart is impossible unless the second reverse axis has forward clock ν which is not a fixed Lobatto clock, and the actual vector bw has nonzero component on that axis.

For constant L_f, in either rank, the case of zero q coefficient of bv in the true M4 is also impossible. The truly coupled constant case, matching k=1 case, and k=2 shared actual nongrid second axis remain. There is no unrestricted lower-bound claim.

Use the [original actual M6 flags](../dirk14-m6-original-low-core-exits/README.md), §§1,2,5. In particular the nonzero true h=Ac²−c³/3 spans the forward core U_f at z=1, because its noncore case is already excluded. We have the literal endpoints and e_s=G(c)+u_s+wS(c), G=xD, u_s∈U_f. The backward cap puts F4 inside U_f+wP₁. Here f4=2 by strict F3→F4→F5 growth and f5=3. These strict steps also follow from the first two nonzero-clock scalar-unit detections: if F_j=F_{j+1} for j=3 or 4, it is A,C-invariant, contains no local unit at any clock with nonzero ordinary pooled weight, and exactness guarantees at least two such nonzero clocks (test the square of the hull with zero otherwise). Until the second detection of nonzero labels a,t the input x(x−a)(x−t) matches one vector of the common space on the physical prefix by clock-local choices. Its primitive error and the advance of that match both lie in the common space. The detecting evaluations force its quartic primitive to have double roots 0,a,t, impossible. Thus F4=span(h,w L_f) with a genuinely nonzero polynomial L_f∈P₁.

## 1. A raw coefficient comparison, not cancellation of pooled ratios

The true M4 is noninvariant and M5=M4+C M4. When k=2, its cubic d is in U_r; two distinct supported d clocks would make M4=span(d,Cd)=U_r, impossible. Choose the other Euclidean-orthogonal local axis e of U_r at forward clock θ. Then

    M4=span(d,r), M5=span(d,r,Cr), r=q+αe (k=2).

When k=1 and actual d is local, its true M3 lies in U_r+R q. Comparing on the other raw q-supported labels and using local q perpendicular to U_r forces the constant q multiplier of d to vanish. Thus U_r=R d, and

    M4=span(d,r), M5=span(d,r,Cr), r=q L_r (k=1),

where L_r is nonzero affine (possibly constant), by the true M4 cap. In the k=2 coefficient comparison write L_r=1; it merely denotes the q polynomial of r, not an identification of r with q. The true M5∩U_r=R d in either rank, since L_r,L_r x are independent on the raw q labels remaining off any one affine root.

The true w∈F6 has bw∈M6=U_r+qP_{4−k}, and bv∈M4 by its actual F4. Let P∈P_{4−k} be the q polynomial of bw. Since U_r is clock invariant, multiplication by L_f preserves it. Comparing the q reads of b v=L_f(c) bw in the true M4 and M6 descriptions, with local q Euclidean-orthogonal to U_r, gives

    L_f P = λ L_r

as an actual characteristic-zero polynomial identity: the difference has degree at most 5−k and vanishes on at least 7−k distinct raw q labels. No division at a common root or on a zero ordinary/signed pool is used.

If L_f is nonconstant and L_r is not proportional to it, then λ=0 by comparing at ν, and P=0 as polynomials. This covers every nonmatching k=1 factor and all nonconstant k=2 forward factors. It gives bw∈U_r, hence bw∈R d immediately for k=1. For k=2 write bw=μ_d d+μ_e e. The original membership b v=L_f(c) bw∈M4∩U_r=R d forces μ_e L_f(θ)=0. Thus if a second component survives, its actual clock is θ=ν, including the possibility of a numerical endpoint. If L_f is constant and λ=0, bw itself belongs to M4∩U_r=R d. No conclusion here is drawn about a coupled constant factor.

## 2. The exact reverse gate sees only fixed ordinary labels, except at the isolated genuine nongrid axis

In all the paid subcases bw∈R d, or k=2 and bw∈R d+R e with e at a fixed G root or at 1. Also b u_s∈R d: u_s is proportional to the genuine F3 h. Multiply the **original** terminal identity coordinatewise by b and localize:

    G(t) b|_t = 1_{t=1} b_s e_s − S(t) (bw)|_t − (b u_s)|_t.

For G(t)≠0 and t≠1, this has right side in R d in every paid case, making every genuinely non-grid ordinary source vanish in the causal d quotient. At t=1 a possible e component is at inverse zero, where all needed scalar test inputs are anchored; it does not create a nonzero ordinary support label. Since all local d and e sums are zero, the original ordinary pooled support is the fixed eight-node grid. Degree-seven cardinals and degree-at-most-thirteen positive square tests give its positive actual pooled weights. Each of the seven nonzero inverse grid labels remains weighted after the causal d quotient by local sum, regardless of signed raw weights.

Apply the [actual reverse-only cubic proof](../dirk14-m6-two-two-saturated-zero-pool-reverse-cubic-exclusion/README.md), §§1–3, **not** its zero-pool support reasoning. The first physical d pivot follows from D2,D3; eliminate only that node-local d. The true projected M4 is one line and M5 its clock-extended line; the discarded source advances within the former, and the latter pays the second advance. The present local output identity is what ensures the seven nonzero inverse ordinary labels lie on the fixed grid even with nonzero numerical q pools. The same-clock shear then gives distinct first three nonzero ordinary debuts; inverse 1 is allowed anywhere. Extra inverse-zero rows have zero anchored scalar inputs, and neither primitive derivation nor the commutator argument requires only one such raw row. The input-pinned characteristic-zero third-law certificate gives the contradiction.

Hence the genuinely affine k=2 remainder has **one possible additional nonzero inverse weighted label**, the shared real nongrid ν=θ. Its physical ordinary source there is in U_r and can have zero pooled mass but nonzero retained e component. This proof does not erase that raw signed source, does not spend the transpose advance of e at low grade, and does not claim a result for the coupled constant or matching k=1 cases.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The replay pins the two public sources. The universal and fixed determinant checks are those at the reverse-cubic endpoint. No new Lean source or separate arithmetic certificate is claimed.
