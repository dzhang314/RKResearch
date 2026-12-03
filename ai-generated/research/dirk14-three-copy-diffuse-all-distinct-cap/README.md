# All distinct new clocks in the real restored three-copy DIRK14 fold

In the real **eight-old** degree-five three-copy restored fold,
retain the true old primitive and evaluation copies at \(1,a,b\),
the size-seven residual space \(U=BP_3\), with
\(B=(X-1)(X-a)(X-b)\), and the true restore \(N\sigma=B^2\).
Assume all physical new clocks are distinct, disjoint from the
three weighted old copies. Then no such ordinary order-fourteen
tableau has at most **twelve new stages**, i.e. at most twenty
physical stages in this eight-old architecture. This is a scoped
exclusion, not an unrestricted real stage-count bound.

The original rank theorem already excludes at most eleven new
stages. Here we exhaust **all individual output weights** at
exactly twelve new stages; no positive-weight or pooled-weight
hypothesis is imposed. A repeated numerical clock, an old/new
overlap, a different old decoder, or a failed restore is outside
this dispatch. In particular the known 21-stage construction
has a repeated proper clock; this leaf does not assert a matching
upper bound in the all-distinct subfamily.

## Actual order consequences before the split

By the [original rank theorem](../dirk14-three-copy-forced-rank-four-flags/README.md),
from ordinary order fourteen the true ranks through grades
\(8,9,10,11,12\) are \(8,9,10,11,12\) and the first two
physical adjoint defects vanish: \(D_0=D_1=0\).
At the first live proper row the third actual defect is a
nonzero multiple of that row's weight and its clock cubed, so
\(G=D_2\ne0\). Distinct clocks give the monogenic diffuse flag
\(W_8=GP_3,W_9=GP_2,W_{10}=GP_1,W_{11}=\mathbb R G\)
with its original scalar and marked read laws.

The preanchor proof with \(B(X)(X-X_{\rm last})\) gives the
actual independence of \(wP_6\) and \(GP_3\) on the first eleven
physical reverse rows. In particular they cannot have a
coordinate with \(w=G=0\). The first physical row is the live
origin: the first live scalar weight is there by \(D_0,D_1\),
and any earlier erased coordinate would also have \(G=0\)
from its original degree-two scalar input. There is a live
proper row by positivity of the exact scalar \(XB^2\) integral.
Before it, every erased proper row similarly has \(G=0\), so
the next physical row is the first live proper, normalized to
\(1\). The second proper at \(r\) is live because any earlier
erased candidate only sees the scalar input equality \(wY^2=wY\),
also forcing \(G=0\). These are the first-two original arguments
in the [erased-third proof](../dirk14-three-copy-diffuse-erased-third-sixth-cap/README.md).

## Exhaustive third and fourth contacts

Use \(u,v\) for the next two proper clocks; all five labels
\(0,1,r,u,v\) are physically separated. Use the actual \(a_2,a_4\)
and comparison functions \(J_0,S_0\) of the
[generic original sixth obstruction](../dirk14-three-copy-diffuse-generic-regular-sixth-cap/README.md).

| Original case | Exact obstruction |
|---|---|
| Third proper has zero weight | [Erased third](../dirk14-three-copy-diffuse-erased-third-sixth-cap/README.md), including the fourth scalar pole and erased prospective sixth. |
| Third proper live, \(a_2=0\) | [Third leading pole](../dirk14-three-copy-diffuse-third-pole-cap/README.md), independent of the fourth weight and its original pivots. |
| Third proper live, \(a_2\ne0\) | The [degree-drop theorem](../dirk14-three-copy-diffuse-fourth-leading-cap/README.md) proves \(a_4\ne0\) even at erased or polar fourth. The following three cases exhaust the original fourth tests. |
| Fourth proper live, \(S_0(v)\ne0\) | [Generic definite height](../dirk14-three-copy-diffuse-generic-regular-sixth-cap/README.md). |
| Fourth proper erased, \(J_0(v)\ne0\) | [Finite reciprocal height](../dirk14-three-copy-diffuse-regular-erased-fourth-cap/README.md), with original erased taps. |
| Fourth proper live with \(S_0(v)=0\), or erased with \(J_0(v)=0\) | In either case the literal raw comparison gives \(J_0(v)=S_0(v)=0\); the projective dispatch below covers both weights. |

For the last line, the raw comparison is
\(w_vJ_0(v)+G_vS_0(v)=0\). In the live case it forces
\(J_0(v)=0\), and in the erased case \(G_v\ne0\) forces
\(S_0(v)=0\). There is no unlisted singular case.

## Exhaustive true double pole

The [zero projective discriminant theorem](../dirk14-three-copy-diffuse-projective-double-pole-cap/README.md)
excludes a sixth row if the actual \(\delta=0\), with no
assumption on the fourth weight. Every pole belongs to one of:

1. Some \(r^m-6t=0,\ m=1,2,3\), for the true \(t=G_r/w_r\).
   The [matched theorem](../dirk14-three-copy-diffuse-matched-double-pole-cap/README.md)
   gives \(\delta=0\) or a forbidden collision, including
   both signs and the matched \(r=-1\) cases.
2. All three factors are live and \(V_7=0\). The
   [finite scaled norm theorem](../dirk14-three-copy-diffuse-fourth-v7-polar-cap/README.md)
   gives \(\delta=0\) at the original finite fourth clock.
3. All three factors and \(V_7\) are live. Exact comparison
   norms imply either \(C_7=0\) or \(J_7=R_9=0\). The
   [common-factor theorem](../dirk14-three-copy-diffuse-common-pole-factor-cap/README.md)
   and [intersected-factor theorem](../dirk14-three-copy-diffuse-intersected-pole-factors-cap/README.md)
   give \(\delta=0\) or a forbidden original collision.
   Both zero coefficient pairs and the fixed residual
   intersections are included; no orientation is inferred
   from a norm alone.

Each branch excludes the sixth physical row at a separated
proper label, including when its weight is erased. Such a
sixth row must exist in the hypothesized twelve new distinct
stages. This yields the claimed contradiction without
enumerating the remaining rows.

## Exact dependency replay

The eleven essential immutable source manifests are pinned in the
executable, which reruns the original structural and arithmetic
packets and requires byte agreement with each expected output.
The proof is the case assembly above, not a numerical search,
not formalized Lean, and not a universal DIRK14 stage floor.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
