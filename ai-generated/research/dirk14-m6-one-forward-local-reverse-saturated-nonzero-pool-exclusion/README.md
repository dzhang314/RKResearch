# Original real DIRK14 M6: a saturated one-forward core and local reverse cubic cannot have nonzero pools

**Exact scope.** An original real ordinary order-14 lower triangular RK tableau of width 19 with full E11 and double gain E7→E8 (M6), actual z=1 and k=1 or 2, some nonzero numerical q pool, **f5=4**, and **node-local actual reverse cubic d** is impossible. The cubic locality is automatic for k=2, so this closes the whole saturated (k,z)=(2,1) nonzero-pool cell and the local-cubic part of (1,1). The unsaturated flag and the nonlocal k=1 cubic are separate. No unrestricted stage bound is claimed.

Use the [original M6 flag and ingress](../dirk14-m6-original-low-core-exits/README.md), especially §§1,2,5. The literal endpoints, actual D2/D3 in reflected physical order, C(2), and full E11 are unchanged. Section 5 already excludes the noncore forward cubic at z=1; hence true h=Ac²−c³/3 spans U_f. We retain the general terminal identity

    e_s=G(c)+u_s+wS(c),   G=xD,   u_s∈U_f,

including a possibly nonzero S. Here (D=L_7'/56) is the fixed degree-six shifted-Legendre derivative. A polynomial degree bound of j is denoted P_j. The actual signed spaces have dimensions 1,2,3 at grades 3,4,5, with true M4 noninvariant and M5=M4+C M4. We do not use a zero-pool condition, any E8 numerical equality, or a physical class fold.

## 1. The actual local reverse flag

For k=2 the true M3 backward cap gives d∈U_r. If d used two distinct clocks, d,Cd would span U_r and fill the entire M4, which is not invariant; so d is clock-local. Its orthogonal complement in U_r is a local e, and the genuine M4,M5 can be written

    M4=span(d,r),   M5=span(d,r,Cr),   r=q+αe.

For k=1 with node-local d, the true M3 cap U_r+Rq and nonzero q on more than one clock force d∈U_r: compare at another q-supported clock modulo its local U_r. Therefore U_r=Rd. The true M4 cap U_r+qP₁ gives

    M4=span(d,r),   M5=span(d,r,Cr),   r=qL

after subtracting a multiple of d. The polynomial L is nonzero of degree at most one. In the k=2 case use L=1 for the numerical q multiplier. In both cases M5∩U_r=Rd: the other two directions have q multipliers (L,Lx), which are independent on the raw supported q labels. The actual q is locally Euclidean-orthogonal to U_r and has at least 7−k distinct raw support labels; hence at least four distinct labels survive any zero of L. This is a rank statement on raw supports, not on individual ordinary masses.

## 2. Saturation forces the ordinary source onto the fixed grid modulo d

The true saturation gives F5=U_f+wP₂. Therefore bw,bCw,bC²w all lie in the actual M5 by the genuine product pairing with E8 (total stage grade ≤13). Let the q multiplier of bw modulo U_r be L R with deg R≤1. Clock invariance of U_r makes the multiplier of bC²w equal to x² L R at the supported labels. But bC²w lies in M5 and has multiplier L T for deg T≤1. At every raw q label with L nonzero, x² R−T vanishes. It has degree at most three and at least four distinct roots. Thus x²R=T identically, which implies R=0. We have proved the literal vector identities

    bw∈M5∩U_r=Rd,       b u_s∈Rd.

The second follows because u_s is a multiple of the true F3 cubic h, so its ordinary product belongs to M3. The argument allows e to stay coupled to q in the actual M4.

Now multiply the true terminal identity coordinatewise by b and localize to a raw numerical label t with G(t)≠0. Since d is local, the contributions from bw and b u_s stay in Rd under this localization. Thus

    b|_t − 1_{t=1} b_s e_s ∈ Rd,

where G(1)=1 and the literal terminal is the only source on the right at 1. In particular each off-grid block's ordinary source, and the full **preterminal** block source at 1, lies in Rd. Its aggregate mass is zero because d kills the unit and is local. This does not assert individual signs or that any raw off-grid row is absent. It also does not require S=0.

It follows from the ordinary degree-seven cardinal tests that the pooled weights on the fixed eight-node Lobatto grid are exactly its positive weights. Positivity can be seen directly from the degree-at-most-thirteen tests x(1−x)(D/(x−t))² at a proper root t, and (1−x)D² or xD² at the endpoints, each nonnegative, nonzero integral, and zero at the other fixed nodes.

## 3. Apply only the actual one-axis chronological proof

Use §§1–3 of the [reverse cubic proof](../dirk14-m6-two-two-saturated-zero-pool-reverse-cubic-exclusion/README.md), with the ordinary-grid support argument just established **in place of its zero-pool argument**. Its remaining inputs now hold exactly:

* Physical reverse D2 shows that the first raw nonzero inverse-weight input has nonzero d entry. D3 proves the first-support pivot and the divisor κ, so its causal quotient removes only Rd.
* The original M4 and M5 modulo Rd are the line of r and the span of r and its clock shift. The true advance of d is in M4; no advance of e or any other invariant direction is used.
* All off-grid ordinary inputs become zero after this quotient, at the literal raw chronology. The positive ordinary pooled masses on the fixed grid survive by local sum, so the causal same-clock shear gives one nonzero ordinary source per label. Literal inverse 1 may occur anywhere among the first three nonzero weighted sites.

The exact degree-three and degree-four reverse primitives and their actual two-step commutator therefore force the same homogeneous third condition at three distinct nonzero inverse labels from the six D roots plus 1. The pinned rational determinant certificate rules this out in every order, including all placements of 1. This transfer uses no square or scalar leakage at grade eight. It binds the actual nonzero-pool tableau, not a numerical surrogate stage matrix.

```sh
bash replay.sh
sha256sum -c SHA256SUMS
```

The replay verifies the two public mathematical inputs and all their entries. To recompute the fixed cubic certificate, run `bash replay.sh` inside the reverse cubic source. No new Lean or arithmetic gate is claimed.
