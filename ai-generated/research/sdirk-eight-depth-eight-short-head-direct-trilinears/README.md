# A direct three-polynomial obstruction for both short-end ratio faces

**Theorem (written physical proof and original integer certificates).** Let an order-eight lower-triangular Runge–Kutta tableau on at most ten original stages have a common nonzero diagonal \(g\) in a characteristic-zero field. Suppose there is no strict nine-edge path to an individually nonzero output weight, and fix the physical eight-edge spine of the [native depth-eight reduction](../sdirk-eight-depth-eight-three-polarized-marked-gates-native/README.md). If the extra row admits placement 3, the ordinary opening ratio of that spine is neither 1 nor 2. If it admits placement 5, its reflected opening ratio is neither 1 nor 2. Both statements apply if both placements are possible. A cover need not be the true reverse-height profile.

This gives a short original-field certificate for these specific faces, independent of the earlier degree-162/204 binary elimination. It does not address the opposite long-side ratio, the central placement 4, other short ratios, or the nine-edge branch. It is not a complete tableau-to-scalar Lean proof in this packet.

## The inputs are three paid physical equations

Orient the attained cover so its doubled label is 3; call this orientation *short* and its reversal *long*. Their opening ratios are \(s,v\) respectively, in their own clock coordinates. If the original doubled label is 5, short begins with the actual signed column \(b\), uses \(N^{\mathsf T}\) and \(I-C\), and has terminal row \(\mathbf 1^{\mathsf T}\); long then begins with \(\mathbf1\). The ordinary direction always uses the original terminal weights. No signed row has been normalized by a prospective weight.

In either orientation the [actual grade-two accelerated head](../sdirk-eight-depth-eight-two-ended-accelerated-quadratics/README.md) is zero below local label 3. Use the normalization twice the high or low feature divided by \(g^3\); its divided-power coefficients are
\[
  \bigl(2g^2u^2(u-1),\ -2gu(2u-1)(u-2),\
         2(u-1)^2(u-2)\bigr).
\]
All scalar readings below are multiplied by \(8!\). The two heads and three middle operations have total grade seven; the two-ended three-hop read \(M\) vanishes since its ending label is at least 6 whereas the opposite head is supported through 5.

Let \(D\) be the two-ended two-hop read. In either orientation denote the *earlier* of the two singleton levels among \(3,4,5\) by \(a\), the later by \(b_*\), and their actual clocks by \(c_a,c_{b_*}\). In short order \((a,b_*)=(4,5)\); in long order it is \((3,4)\). In the three-hop word insert uncentered \(C\) in physical slot \(a-3\); let the resulting scalar be \(A\). Centering that same slot at the actual \(c_a\) gives zero by the singleton height cut, so \(A=c_a D\) **without division**. The analogous read at \(b_*\) is \(B=c_{b_*}D\). Under reversing the cover, the corresponding reads are literally \(D,D-B,D-A\), because \(C_{\rm new}=I-C_{\rm old}\) and the slot order is reversed. In particular \((A,D)=D(c_a,1)\) holds when \(D=0\): it is the zero pair, not a recovered projective point. This is also the [earlier native singleton clock equation](../sdirk-eight-depth-eight-three-polarized-marked-gates-native/README.md) in these two orientations.

For a second test in each orientation, put **five** operations after that orientation's accelerated head, meeting the terminal row. Starting at local label 3, split at the genuine singleton \(b_*\). Use \(N\) in every slot except the following possible substitutions:
* On the input side, slot \(a-3\) is allowed to be the literal mark \(C-c_a I\).
* On the output side the two marks at labels 6 and 7 occupy slots \(6-4\) and \(7-4\), since the covector retreats from above. Their actual clocks are \(1-g(1+2u')\) and \(1-g(1+u')\), where \(u'\) is the *other* orientation's opening. These are fixed singleton consequences, not free fitting parameters.

Use \(W_{ij}\) for the four readings with the input mark either absent or present (\(i=0,1\)) and the two output marks either both absent or both present (\(j=0,1\)). “Absent” here means that the slot remains a strict hop \(N\). Every input column starts at or above \(b_*\), and every output covector ends at or below \(b_*\), at the cut after the appropriate number of slots. Skipping edges do not change these support inequalities. Their overlap is exactly the one allowed stage, so \(W_{00}W_{11}-W_{10}W_{01}=0\). These are original one-head plus five-operation words of grade seven.

In the two entries with \(i=1\), substitute the homogeneous operator \(DC-AI=D(C-c_a I)\). The resulting determinant is just \(D\) times the true vanishing determinant, even when \(D=A=0\). This gives the second and third equations \(F=0,H=0\), computed with the short and long input respectively. They are separate directional tests, not the previously imposed two-ended mixed equation. No nonzero intermediate path sum, individual interior weight, or difference of clocks is used.

## The elimination is in the original ring

For each \(s=1,2\), \(M,F,H\) are univariate in the opposite ratio \(v\) over \(\mathbb Z[g]\). The exact bidegrees \((\deg_g,\deg_v)\) are respectively \((6,3),(15,5),(17,9)\) for \(s=1\) and \((7,3),(18,5),(18,9)\) for \(s=2\). The two **padded** \(v\)-resultants of \(M\) with \(F,H\) have respective \(g\)-degrees 59,84 and 73,93. After integer contents are removed their gcds over the rationals are \(g^{30}\) and \(g^{45}\). Their integer extended-Euclid target scales have 676 and 353 bits.

More directly, [the coefficient archive](witness.json) includes original integer polynomial multipliers \(U,V,W\) and positive integers \(c_s\) satisfying
\[
   MU+FV+HW=c_s g^{e_s}, \qquad e_1=30,\quad e_2=45.
\]
The scales have 709 and 400 bits; the respective multiplier degrees in \(v\) are at most 8, 2, 2. These are identities *before* any physical specialization and are checked by multiplying out every coefficient. Thus even a simultaneous leading drop, a vanishing homogeneous pair, or an extension-field root cannot escape: a common finite point at \(g\ne0\) contradicts the displayed equality. There is no modular, numerical, or irreducibility transfer.

## Independent replay

Using python-flint, from this packet:
~~~
python3 -B certify.py | cmp - original-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
python3 -B physical.py | cmp - physical-exact.txt
~~~
The original generator obtains cofactors by exact integer-section interpolation and checks the resulting coefficient identities over the original ring. The independent route instead starts with the normalized rooted-tree terminal read \(1/n\), applies shifted extensions and marks in physical order, and builds the padded integer Sylvester matrices directly. It verifies their complete \(g\)-polynomials at 106 and 118 points, including a leading drop at zero in each case; these grid sizes exceed the respective determinant degree bounds. It also checks the full original three-input identity by a separate convolution. The standard-library support control checks 360 sparse fixtures in both orientations, including 190 zero-slope instances. These geometric fixtures are not assumed to be order-eight methods.
