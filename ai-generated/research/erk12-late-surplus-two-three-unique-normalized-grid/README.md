# Three inlet parameters determine one clean clock grid

**Theorem.** On the [real nineteen-stage aligned two/three chart](../erk12-late-surplus-two-three-zero-tap-exclusion/README.md), fix only \(t=c_3,\ z=c_6/t,\ r=c_8/t\), and put \(K=\mathbb Q(t,z,r)\). Then the true clean tenth clock \(x=c_{10}/t\) is a **rational function** of these three numbers on each of two explicit charts. For each triple there is **at most one unordered early clean grid and one unordered late clean grid**. The two unordered pairs at stages 11/12 and 13/14 are the roots of two quadratics over \(K\) **itself**; all remaining clean labels are in \(K\). In particular the splitting field of these clocks is the compositum of at most two quadratic extensions of \(K\). This strengthens the [earlier two-grid alternative](../erk12-late-surplus-two-three-inlet-grid-dispatch/README.md), which specified \(x\) as a fourth parameter. It neither identifies all realizable triples nor excludes the remaining nonzero-tap case.

## The original two tenth equations have only one common root

Let \(A_2=aY^2+bY+c\) and \(Z_q=\sum_{j=0}^3Z_jY^j\) denote the original true tenth equations over \(K\). They have the actual common root \(x\), and \(A_2\) is not the zero polynomial, by the [physical regular fit](../erk12-late-surplus-two-three-finite-inlet/README.md). If \(a=0\), \(b\) must be nonzero and \(x=-c/b\).

Otherwise form the actual cleared remainder coefficients
\[
   v_0\coloneqq a^2Z_0-acZ_2+bcZ_3,\qquad
   v_1\coloneqq a^2Z_1-abZ_2-acZ_3+b^2Z_3 .
\]
Then \(v_0+v_1x=0\). We show that \(v_0,v_1\) cannot both vanish, **without assuming that a second possible tenth stage is physically present, that \(A_2\) is squarefree, or that its other root is real**.

If both vanished, the actual triple would satisfy the genuine raw-scale equations \(f_r=s_0=s_1=0\), since their removed common clock factor \(z-2\) is nonzero. The [leading-coefficient proof](../erk12-late-surplus-two-three-simultaneous-leading-scale/README.md) then proves \(H=[r^4]f_r\ne0\) here as well: after its input \(f_r=s_0=s_1=0\), the only ingredients in the degree-319 projection and its two exceptional fields are the excluded \(z\)-clocks, \(t\ne0\), and the independent original component \(M_{135}=0\). No second \(Y\)-root occurs in that calculation. Thus the two genuine hosts \(P_0,P_1\) in its regular branch vanish.

Apply the [zero-tap projection proof](../erk12-late-surplus-two-three-zero-tap-exclusion/README.md) from its integer \(z\)-eliminant onwards. The second root was formerly used to *supply* \(s_0=s_1=0\), here given directly. The division by \(a^{10}\) is legitimate since \(a\ne0\). The charge-moment determinant used on the residual degree-514 part holds on **both** tap branches: the nonzero tap uses its one specific charge zero through 12. No second \(Y\)-root, charge, or discriminant is reduced or chosen in any of these fourteen finite fields. The scale-zero and scale-infinity boundary-field analyses likewise use only the displayed raw equations and the nonzero finite scale. All those computations therefore apply as stated.

To remove any question about the extra guards in the three small fields, the replay recomputes their characteristic-zero \(r\)-gcd and scale saturation with **no \(Y\)-guards at all**. For \(3z^2-9z+4\) the \(r\)-gcd is one. For \(3z^2-6z-4\) its squarefree part has degree three; the original three \(t\)-equations over that entire reduced algebra have no nonzero common scale, without any \(r\)-guard. For \(9z^3-39z^2+50z-12\) the single squarefree \(r\)-root is **exactly 1**, an original clock collision. This proves the impossibility of simultaneous remainder vanishing, even without a second formal root satisfying the physical guards. It follows that \(v_1\ne0\) and
\[
                          x=-v_0/v_1.                               \tag{1}
\]
Use the actual remainder coefficients, not the two separately primitive polynomials without restoring their normalizations. Together the two cases prove that \(\gcd(A_2,Z_q)\) is linear over \(K\), including a degenerate cubic or repeated formal quadratic root.

## Recover the two unordered pairs

The actual \(A_{11,10}\ne0\), already proved on this whole chart. By the nonzero-tap case of the [grid reconstruction](../erk12-late-surplus-two-three-inlet-grid-dispatch/README.md), the two distinct normalized clocks of stages 11 and 12 are exactly the two roots of the true stage-eleven quadratic \(\Upsilon\in K[Y]\) (its coefficients previously lay in \(K(x)\), equal to \(K\) by (1)). Multiplication by \(t\) gives the first unordered physical pair. With \(P\) the uniquely determined degree-at-most-six interpolant of \(F/(X-\xi)\) at the seven nonterminal early clean labels, its coefficients are in \(K\): the monic seven-root polynomial is over \(K\) and \(X-\xi\) is invertible modulo it. The [primary moment reconstruction](../erk12-late-surplus-two-three-primary-clock-recovery/README.md) then gives the half and double in \(K\) and the other two distinct late labels as one quadratic **over \(K\)**, not merely over the first splitting field. This establishes the claimed grid and field bound. It does not infer a specific ordering of conjugate roots or equality of all original \(A,\mathbf b\).

Run `python3 check.py` with SymPy and python-flint. The replay reconstructs the upstream literal polynomial data and checks the new guard-free small-field assertions. The large integer interpolation is reused by hash, not repeated here. This is a written proof and exact arithmetic certificate, not a native Lean result.
