# A real 17-stage ordinary DIRK of order 13 must satisfy C(2)

For arbitrary real signed/zero weights and arbitrary lower triangular
A with 17 physical stages, rooted order thirteen implies

    A c = c²/2,     c=A1.

Equivalently the entire non-C(2) branch needs at least eighteen
stages (fewer than 17 were already excluded). **This does not exclude
the C(2) branch in 17 stages, nor change the unrestricted real bounds
17–18.** No assumed block architecture, stage clock order, positivity,
simple numerical sites, or parameter representation is involved.

Use the definitions in the [saturated signed flag](../dirk13-real-nonc2-reverse-singularity/README.md):
Y=diag(1−c), v=b and N=Aᵀ in reversed physical chronology; d_j=
N(Y^(j−1)v)−Y^jv/j, d=d₃≠0. The spaces M₃,…,M₆ of genuine pure
signed one-mark errors have dimensions 1,2,3,4 when g≠0. They kill
physical ordinary E_(12−j); the signed grade-j scalar primitive
residuals are in M_j; Y,N send M_j into M_(j+1). The opposite
true first row is Y=0,v≠0 with zero first row of N. The same proof
works for terminal-zero versions with primitive discrepancies and
the marked spaces in question terminal-zero. In the g≠0 case
this follows from the [saturated staircase](../dirk13-real-nonc2-six-defect-clocks/README.md).
The [complete chronological exclusion](../dirk13-real-nonc2-three-reverse-clocks/README.md)
shows that at most three distinct numerical labels carry d. This
note excludes the remaining labels without requiring d_i/v_i
to be a function (or even defined).

## Weighted two-detector gain, with arbitrary singular physical observations

Let U=M_j be Y-invariant for j=4 or 5, so j+1≤6.
Since Y is diagonal with actual real clocks, spectral polynomial
interpolation on the finite label set gives

    U=⊕_z U_z,    U_z consists of vectors supported at label z.

Every member of U, hence also of U_z, has zero ordinary coordinate
sum: it kills the true all-ones input. Let v[z] mean the restriction
of the actual v, not its pooled value. If its pooled sum is nonzero,
then v[z] is NOT in U_z on the full physical label. The signed scalar
quadrature through degree 12 requires at least seven distinct labels
of nonzero pooled sum (test the square of any alleged ≤6-site hull).
At least six of these labels are nonzero. No conclusion about support
is drawn from a pooled sum that is zero.

At a label z say its block is *detected* by prefix I if its restricted
v[z] is not among the restrictions of U_z to its rows in I. Detection
is monotone in a prefix and holds eventually at every nonzero-pooled
label. Choose the chronological first detection at each distinct
nonzero number, then take the first two such detections in order,
at z₁,z₂ (neither is zero). Let I end at the second detection.
For each of these two labels choose a linear functional ℓ_i on its
own block through its detection, zero on the restricted U_z and
one on the restricted v. Such a functional exists by precisely the
definition above; extend it to the full array by zeros. Thus ℓ_i
kills ALL of U. Its entries may involve multiple physical rows.
This definition allows a zero-v vertical before or after any scalar
visit and uses no asserted proportionality at repeated sites.

Write H=X(X−z₁)(X−z₂). For T∈P₁ set p=H T, deg p≤4. There is
one u_T∈U making vp(Y)−u_T zero throughout the ENTIRE prefix I:
at 0,z₁,z₂ set its local block to zero, since p vanishes there.
At any other label already seen, there has been NO detection by I,
so choose one member of its U_z that matches its whole restricted
v[z] on I; multiply this member by p(z). At unseen labels use zero.
Sum the chosen blocks; direct-sum availability gives a single
global u_T, and the same chosen local v-matches can be used for
all T. This is not a row-by-row adaptive subtraction.

The actual primitive discrepancy

    Z_T=N(vp(Y)−u_T)−v (Jp)(Y),       Jp(X)=∫₀ˣp(t)dt,

belongs to M_(j+1): the first scalar residual uses d₁,…,d₅ and
the other term uses N on U. In the terminal-zero version its scalar
primitive discrepancy is terminal-zero by Y=0, initial zero N row
and Jp(0)=0. All quantities are genuine signed linear operations,
with no product of two one-marked vectors. Triangularity makes
the numerical N-input vanish everywhere on I, so

    ℓ_i(Z_T)=−Jp(z_i),    i=1,2.

These equalities are independent of WHICH normalized detecting
functionals or allowed whole-prefix representatives were chosen.
If both integrals are zero, Jp has zeros at 0,z₁,z₂ and its
derivative p is zero there too. Thus it has six zeros with
multiplicity, although deg Jp≤5; T must vanish. This two-dimensional
rank is also the [stock-Lean two-clock determinant](../dirk13-eight-plus-nine-all-copy-incidences/TwoClockMinor.lean).
The functionals kill U, so dim(M_(j+1)/U)≥2. This contradicts
the minimal flag's next increase of exactly one for j=4 and 5.
Consequently neither M₄ nor M₅ is Y-invariant. The invariant-space
argument uses no assertion that multiplying a member of U by
high-degree interpolation polynomials stays in a paid grade:
invariance in U is a numerical linear-algebra hypothesis here.

## The exactly 1, 2 and 3 d-labels

For r=2, two independent physical d,Yd fill M₄. Their span is
Y-invariant because Y satisfies the two-site hull on supp d.
For r=3 the three independent d,Yd,Y²d fill M₅, again Y-invariant.
Both contradict the two-detector gain, including when different
signed directions coexist at one of these labels.

For r=1, Yd=z d. Choose h∈M₄ independent of d. By the two
noninvariances just proved and the unit dimensions,

    M₄=span(d,h),   M₅=span(d,h,Yh),
    M₆=span(d,h,Yh,Y²h).

The [weighted projected four-knot theorem](../../lower-bounds/proof-dependencies/dirk_multigrade_confluent_cut_rank_and_weighted_reflection_20261123.md)
applies exactly to these genuine minimal one-mark spaces on a local
d₃, not to a supposed reverse RK tableau. Its projection removes
the earliest true nonzero entry of d, preserves Y and summation
(sum d=0), and corrects the primitive by a multiple of projected Nd.
The commutator corrections lie in projected Nd,YNd,N²d, at signed
grades four and five. Because the signed residuals, including those
on vP−hQ, are genuine and (if needed) terminal-zero, the projected
four-knot hypotheses are paid. They allow at most three distinct
nonzero scalar labels in a quadrature still genuine through degree
twelve, impossible (even its degree-eight test suffices). In
particular this is the general local-D₃ theorem, not the separate
sixteen-stage corollary in that source.

Nonzero d admits no remaining support count. This proves the claim
about non-C(2), but not nonexistence in seventeen stages.
