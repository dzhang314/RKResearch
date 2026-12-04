# The fixed honest unit twin misses a third-Beta causal projection

This is a scoped obstruction for a real strict fourteen-row architecture. There are genuinely different actual fifth-child amplitudes on two honest unit stages; the family has true fifth Beta through size seven and fourth Beta through size eight and can pay the scalar and linear marked conditions of third Beta through size seven. But no third-Beta row is true through size seven on this architecture, even if it initially places arbitrary signed weights on the old rough stages. This is not an unrestricted order or stage bound.

## 1. The fixed head and the allowed transfers

Use the published six-row primitive tape from the [early live-e construction](../erk12-early-live-e-two-mode-inlet), at \(h=1/2,w=2/3\). Let \(r,a\) be the small and large real roots of \(X^2-\frac8{11}X+\frac1{15}\), and take \(z=1/3\). The five distinct genuinely active abscissae on the first ten physical stages are \(0,1,z,r,a\); the physical order after the old six is \(1,z,r,a\). Their nodal polynomial \(N=X(X-1)(X-z)(X-r)(X-a)\) satisfies
\[
 \ell_4 N=\ell_5 N=0,\qquad
 \ell_3 N=-1/2494800,\qquad \ell_6N=1/705672000 .
\]
The early size-five shape amplitude at \(a\) pays the genuine fifth-Beta reference through six. The fourth-Beta scalar mass at 1 is split to make an honest second unit row, physical eleven. Its literal adjoint is the true fifth-Beta reference on the first ten. The two unit rows have different size-five amplitudes. This is an actual heterogeneous split, not a scalar duplicate.

Append an honest row at any available distinct nonunit clock \(x\), preserving pointwise lower primitives through child size four and the single original size-five shape mode on the honest coordinate. Its fifth-child amplitude can be arbitrary. On width twelve let \(r_6\) be a true sixth-Beta row through six. The literal late paid adjoints are
\[
 q_5A_{13}=r_6,\qquad q_4A_{14}=q_5 ,
\]
where the rows \(q_5,q_4\) are true through seven and eight respectively, at distinct nonunit added clocks \(s,y\), with both new masses nonzero. Their arriving lower primitives are honest through child size four and have the same single original size-five mode. The standard guarded transfers have these properties. The obstruction needs these literal late identities, not a numerical approximation to them.

## 2. An actual degree-six input invisible on the first eleven rows

There exists a real linear combination \(F_*\) of original normalized profiles of size at most six whose nominal polynomial is \(N\), which vanishes on all first eleven physical axes, and which equals \(N(c_i)\) on every later honest axis. Begin with \(N(c)\) from pure bushes. On the old rough rows correct it using the differences of the three-, four- and five-vertex chains from their same-degree bushes, and the following size-six combination: four times the six-vertex chain difference plus 96 times the unary-over-four-leaf-bush difference. Their nominal values vanish, and the latter coefficients cancel the single original size-five source mode. Thus all four corrections vanish at every honest coordinate, even when its amplitude changes. The four by four minor on old axes 2,3,4,6 is nonzero. The weighted combination of the old unit twins (twice physical 4 plus physical 5) vanishes for each correction; since \(N(1)=0\), the other old raw coordinate cancels as well. The replay builds this state with actual rooted inputs and an exact solve.

Strictness gives \(A_{12}F_*=0\). The prescribed late adjoints, evaluated on this actual state, then force
\[
  A_{13,s}F_*=\ell_6(N)/q_{5,s},\qquad
  A_{14,y}F_*=-\frac{q_{4,s}}{q_{4,y}}A_{13,s}F_* ,
\]
where the subscripts on the left denote the rows at these clocks. The first value is nonzero and the second identity uses \(\ell_5N=0\).

## 3. Why a third-Beta output cannot pay it

First remove any potential old rough output weights of a hypothetical third-Beta row \(p\) through seven. The size-two primitive discrepancy \(2Ac-c^2\) has only physical coordinate 2 nonzero. Its original unary-root mark forces \(p_2=0\). The size-three chain discrepancy \(6A^2c-c^3\) now has potentially weighted old support at \(h\), \(z\), and on the two raw unit axes. Its first-moment clock marks separate these labels and kill the remaining singleton weights at \(h,z\). Its original squared mark at size seven then isolates the old unit pair; the two linearly independent \(D,D^2\) columns at that label force both weights zero. This explicitly treats the equal-clock raw stages 2 and 6 at \(z\); it never assumes a separation of those two stages by abscissa.

The unary condition for \(p\) on \(F_*\) gives \(p A F_*=\ell_4N=0\). Therefore the two final coefficients satisfy
\[
 p_s=(q_{4,s}/q_{4,y})p_y .
\]
Subtract \((p_y/q_{4,y})q_4\) from \(p\), eliminating both rows at \(s,y\). It is now supported on the original five pooled clocks plus \(x\). Its scalar degree-six moments are \(\ell_3-(p_y/q_{4,y})\ell_4\). Apply this to \(N\) and \(XN\). Both polynomials vanish on the original clocks, \(\ell_4N=\ell_4XN=0\), and \(\ell_3 XN=\ell_3N\). Hence these two evaluations would require
\[
 (1-x)\ell_3N=0.
\]
Since \(x\ne1\) and \(\ell_3N\ne0\), this is impossible. No change of the pointwise fifth-child amplitude at \(x\), to a late physical stage through its allowed adjoints, or to the old unit mass split can purchase this missing scalar projection.

## Replay

Use Python 3 and python-flint with RK_RESEARCH_DIR set to the published research directory. The tape is hash-pinned. The representative uses exact arithmetic in the guarded quadratic field. It reconstructs both rooted recursions for the paid Beta rows, chooses the lower marked knob by exact affine interpolation, and verifies the true null-prefix state and causal projection above.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
