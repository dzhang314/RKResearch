# Native two-singleton determinant gates at attained depth-eight placements 3 and 5

Let a lower triangular tableau over a characteristic-zero field have ordinary rooted-tree order at least eight, at most ten stages and common diagonal \(g\ne0\). Suppose no strict nine-edge walk ends at an individually nonzero weight. On one actual eight-edge spine:

* If its extra row can be placed at height 3, the common cubic rank determinant \(J_{\rm phys}\) and the forward marked-head determinant \(L_{\rm phys}\) vanish.
* If the row can be placed at height 5, the **same** \(J_{\rm phys}\) and the signed rear marked-head determinant \(L_{\rm phys}^{\rm rear}\) vanish.

The native endpoint is `RKResearch.Certified.Graded.DepthEight.Frame.original_offcentre_pencils`. An attained level \(m\) means \(a\le m\) and \(m+r\le8\) for the true maximum incoming and output-going lengths of the extra row. The row may be off every longest walk. No clock difference or weight is divided out.

Write \(N=A-gI,\ c=A\mathbf1\). At either end with starting column \(z\) and local clock \(C\), take the three actual grade-three signatures
\[
 Q_0=N^3z,\qquad Q_1=N(C-c_1I)Nz,\qquad
 Q_2=(C-c_2I)(C-c_1I)Nz .
\]
On the rear side use the transposed hops in reversed chronology, reflected clocks and the original unnormalized \(b\); the three signatures become rows \(R_i\) in forward coordinates. Each signature starts at its height 3: centered marks kill the entire indicated singleton, even with skip taps. \(J_{\rm phys}\) is the determinant of the matrix \((R_iNQ_j)\).

For a forward short side, pair the same three rows with \(NH,N^2H,CNH\) of the actual accelerated quadratic column \(H\). For a signed short side pair the three corresponding rows of its actual signed head with the original forward \(Q_j\). This expresses the latter determinant in transposed order, with unchanged determinant. In placement 3 all entries factor through just singleton sites 4 and 5; in placement 5 the two sites are 3 and 4. The auxiliary theorems `Profile.adjacent_dot` and `Profile.adjacent_pencil` prove the physical two-site contraction and vanishing determinant over any commutative ring. Only the actual order-eight end controls here require a characteristic-zero field.

This is **physical necessity**, not the final scalar polynomial elimination or a nine-edge theorem. The integer polynomials and their elimination are in the [separate rank-pencil source proof](../sdirk-eight-depth-eight-adjacent-singleton-rank-pencils/README.md).

## Replay

The fresh consumer requests nine theorems. The direct integer controls construct actual row sums, signed weights and both genuine homogeneous heads on 360 graph fixtures; half of each placement's fixtures deliberately retime a row off the longest spine. These fixtures do not claim full order eight. The native closure retains the pinned inherited warning only.
~~~
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -B replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > native-actual.txt
cmp native-actual.txt native-exact.txt
~~~
