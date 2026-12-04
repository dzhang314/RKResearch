# Four independent early seventh-grade probes in the full two/three late-surplus chart

**Theorem.** In every real nineteen-stage late-surplus full-spread
one-adjoint-escape ERK12 tableau with head lengths \((2,3)\), the actual
four probes \(W,CW,C^2W,G\) on the nonzero clean stages \(5,7,9,10\)
are independent. Here \(G\) is the normalized genuine seventh-grade
advance of the dirty-stage-eight indicator, not a polynomial surrogate.
There is no additional condition on the marker, its fixed roots, or
the later chronology. This gives a four-dimensional lower bound on
the early clean trace; it **does not** bound the global clean trace
from above by four. Its available dimension in this chart is five.

The [previous reductions](../erk12-late-surplus-two-three-finite-inlet/README.md)
leave only the two-layer clean-first chronology, with four normalized
clean clocks \(2,z,r,x\), physical scale \(t=c_3\), and regular
\(D(r)D(x)\ne0\). Also [\(x\ne1\)](../erk12-late-surplus-two-layer-q-first-no-old-third/README.md).
On the early four cleans the normalized \(G\) reads are literally
\[
 0,\quad 0,\quad M_r,\quad M_x[1+5(x-r)E_r(r)/M_r].
\]
Since \(W_2,W_z\ne0\), dependence is equivalent to the vanishing
of \(\Delta=W_r(r-2)(r-z)G_x-W_x(x-2)(x-z)M_r\).

## Reduction using only the original four probes

Use [the earlier zero-determinant projection, §§1–2](../erk12-nineteen-protected-two-five-q-first-affine-zero-early-determinant/README.md),
stopping **before** its smaller global clean-trace assumption in §3.
The early clean reads and \(D(r)D(x)M_r\ne0\) pay every denominator
in the primitive \(\Delta\) calculation. From the genuine clean-ten
quadratic and the primitive determinant condition its padded
\(x\)-resultant leaves \(G_2,G_3,G_4\). The first is
[already impossible](../erk12-late-surplus-two-three-formal-root-exclusion/README.md).
For \(G_3\) synthetic division at the formal root \(r\), distinct
from the true \(x\), leaves the degree-67 projection; its small
characteristic-zero fibres are forbidden early clocks or fits, while
the degree-14 fibre has unit gcd of its two actual marker quintics.
The quotients at \(r,x\) are homogeneous marker readings before
any possible division by a shared marker value; replacing
\(W\) there uses \(D\), not the marker as divisor.
For \(G_4\) the earlier projection against the genuine \(M_{135}\)
has degree 1120. The only relevant real factor after the fixed
clock and small-field gcd tests is irreducible \(H_{459}\).
None of these finite-field reconstructions rests on a fifth observed
clean before the degree-459 case below.

## The fifth direction, not a spurious upper bound of four

Choose the simple place \(z=651\bmod1019\) of \(H_{459}\).
The primitive pair \(G_4,M_{135}\) retains degrees four and 85
and gives a linear \(r\)-gcd; the actual quintic \(f_r\) retains its
degree and has a linear \(t\)-gcd with \(R_3\); the true quadratic
and cubic \(A_2,Z_q\) retain their degrees and have linear
\(x\)-gcd. Consequently \(r,t,x\) are integral with reductions
\(94,1009,277\). The affine marker is nonconstant with normalized
root \(e=251\) and \(F(te)\ne0\), so any hypothetical tableau on
this field would actually be coprime. These are checks on algebraic
inlet variables, not reductions of arbitrary real tableau entries.

Apply the [original clean charge and the fifth-direction test](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md#2-use-the-fifth-independent-seventh-grade-direction).
The genuine first-ten spanning witness applies, so 11 is a fifth
new nonzero clean. The charge quadratic has the two distinct roots
\(82,521\) at this place, with nonzero charged numerators \(548,473\).
On the first four cleans and either fifth one the **five** original
probes \(W,CW,C^2W,(JF)(c),G\) have nonzero determinant \(747,485\),
respectively. This is consistent with the *four*-probe defect assumed
for contradiction, and it determines all of the actual grade-seven
space together with the five dirty indicators. The commutator and
prefix spanning argument force a sixth new clean at 12, with zero tap
to 11; it takes the other one of those two roots.

The seven resulting known physical clean clocks, as an unordered
set for the last two, reduce to \(0,999,623,79,287,199,904\).
In the [Cauchy pencil and integral reverse doubling comparison](../erk12-late-surplus-two-three-finite-inlet/README.md#3-backward-measurements-exclude-the-generic-point),
fourteen known/unknown and six unknown/unknown orientations
are possible before comparing their scores. Every one of these
twenty fails: its nine eligible nonzero ratios are pairwise
distinct, whereas at least two measured original ratios must be
equal. The exact replay checks all unit leaders, all actual roots
in the splitting fields, and the special half/doubled-zero
orientation. This excludes the whole degree-459 field and proves
the four-probe theorem without using a rank-four clean ceiling.

This is a scoped characteristic-zero argument with exact arithmetic
replay, not a Lean certificate or an improvement of the unrestricted
nineteen-to-twenty real interval.
