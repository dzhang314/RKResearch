# Original real DIRK14 width 19: no M6 tableau with zero reverse core and one forward core

**Exact theorem and scope.** A real ordinary order-14
lower triangular RK tableau on 19 physical stages in
the original full-E11 M6 double gain E7 to E8 cannot
have k=0,z=1 for its actual clock-invariant reverse
and forward cores. This is precisely one original rank
cell. It is not a whole M6 theorem or an unrestricted
stage-bound update. The real ordinary interval remains
19–21. No general coefficient-field transfer is asserted.

## 1. Bind the actual reflected cubic before any pole split

The [original M6 lower flags](../dirk14-m6-original-low-core-exits/README.md)
apply with actual e7,e8,e9,e10,e11=14,16,17,18,19 and
the marked endpoints of the original dispatcher. In
particular C(2), the true first zero row, c_s=1, Ae_s=0,
e_s∈E7, and actual D1=D2=0 are present. For k=0 the
true signed cubic d=D3 is nonzero in M3⊂q P1. The
clock-local trace is the full physical space, (q)
has nonzero numerical pools at z=1, and the original h
has no genuinely nonlocal component (same original
M6 lower flags). A true (q) moment, raw (q_i), and
the actual cubic (d_i) are never interchanged.
Consequently precisely the following disjoint alternatives
exhaust d: constant nonzero multiple of q, or genuinely
affine d=q L_r with a real linear factor. This is not a
dichotomy inferred from an altered row or projected order.

## 2. The disjoint complete dispatch

1. **Constant reflected factor.**
   Normalize d=q. The
   [constant-reflected endpoint](../dirk14-m6-corefree-constant-reflection-complete/README.md)
   and its pinned stages eliminate all possibilities:
   the actual quiet-clean cardinal forces fixed quintic
   and f4=2, the true saturated squares exclude f5=4,
   the remaining chronology narrows to effective seven,
   and a real grade-six prefix test advanced at grade
   seven gives the decisive fixed quadratic-factor
   degree obstruction. This case alone identifies q
   with the actual D3.
2. **Genuine affine reflected factor.**
   The
   [affine-reflected fixed-quintic reduction](../dirk14-m6-corefree-affine-reflected-fixed-quintic-reduction/README.md)
   forces a singleton physical mask, grade-five clean
   profile P=D/[429(x−a)] for the first proper q-silent
   clean a, and f4=2,f5=3. It pays its required
   grade-ten squares with **d=q L_r**, not with q.
   Write the actual forward head v=w L_f, L_f a
   nonzero constant or genuine affine. Exhaust:
   * L_r coprime to P and L_f coprime to P:
     [coprime–coprime exclusion](../dirk14-m6-corefree-affine-reflected-coprime-dual-exclusion/README.md).
     Includes shared numerical pole when both inactive
     there; genuine E8 has a paid extra signed basis.
   * L_r coprime to P and L_f dividing P:
     [active-forward exclusion](../dirk14-m6-corefree-affine-reflected-active-forward-exclusion/README.md).
     The two raw forward-pole rows enclose the first
     proper clean, and their actual ordinary compensation
     restores the fixed quartic factor equation.
   * L_r divides P and L_f coprime to U=P/L_r:
     [reflected-active single-pole exclusion](../dirk14-m6-corefree-affine-reflected-active-single-pole-exclusion/README.md).
     Includes L_f=L_r with physically shared active
     pole, opposite raw q and **no** division by its
     vanishing factor. The other subcase has distinct
     inactive forward pole or constant forward factor.
   * L_r divides P and L_f divides U=P/L_r:
     [distinct double-active exclusion](../dirk14-m6-corefree-affine-reflected-double-active-exclusion/README.md).
     Both actual proper blocks have two signed-live rows
     and one earlier head. True shifts of a cubic clean
     shadow obtain each separate placement, and the same
     low fixed fits now use both earlier physical
     constraints. The terminal ratio check uses the
     three remaining nonpole fixed roots, not two
     unearned H8 reads at active poles.

Constant L_f belongs to the relevant coprime branches.
If a genuine affine L_f is not coprime to the stated
polynomial it divides it; the fixed roots are simple.
This is why the four affine branches cover every
genuine literal pole placement without overlap or
a hidden fifth-rank assumption.

## 3. Remaining cases and independent replay

After this rank-cell exclusion, the original M6 low
ingress still allows k=1,2 at z=1 (with its nonzero
numerical q pools and actual local forward cubic), and
k=0,1,2 at z=2. This note makes no assertion that the
numerical and physical high bands agree in those
remaining cells. The separate M3, M4, and M5 gains are
not part of this join.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The verifier checks each exact direct mathematical
input and its file entries. Their own replays contain
the characteristic-zero unit/quotient arguments,
fixed scalar and Lean checks where supplied; the
join adds no finite arithmetic or compiler requirement.
