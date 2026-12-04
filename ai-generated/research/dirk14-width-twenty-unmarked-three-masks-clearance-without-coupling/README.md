# Three actual masks can be cleared without a weighted coupling assumption

**Theorem.** Consider a real ordinary lower triangular Runge–Kutta tableau of order at least fourteen with 20 physical stages, original ranks \((e_6,e_7,e_{11})=(13,14,20)\), three genuine nonzero quadratic-defect classes, and \(f_4=4\). The moving head in the genuine pure grade-four space is constant on each of the three mask classes. Subtracting three constant multiples of their genuine indicators therefore clears it on all masks while preserving the original pure bands and the weighted coupling, even if that coupling is zero. This proves that an uncleared-head case is not a separate survivor in these ranks. No zero-coupling tableau exclusion, terminal trim, or unconditional stage lower bound is claimed.

## 1. An uncleared head would give a genuine scalar quadratic that matches every mask

Grades are rooted-tree sizes minus one. Use the three literal mask indicator vectors from the [three-mask theorem](../dirk14-width-twenty-unmarked-full-eleven-quadratic-masks/README.md); their span is \(U_f\), and every original ordinary weight on them is zero. Write \(g=A c-c^{\odot2}/2\) for the original grade-two pure defect, constant and nonzero on each mask and zero outside them. A representative \(w\in F_4\) for the moving line gives the exact original bands
\[
                       F_{4+j}=U_f+w\mathcal P_j(C),\qquad 0\le j\le3 .
\]
These bands and the [forward one-exit theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) hold before any clearing of the head. The numerical support of \(w\) modulo the literal invariant \(U_f\) has at least five different clocks. Here a local component of \(w\) gives a nonzero quotient value when it has a nonzero exterior value or when it varies within a mask class at that clock. The five-clock conclusion is the genuine noninvariance of the grade-seven head band: a band of four independent clock powers on just four effective sites would exhaust those quotient fibres and be invariant.

Suppose \(w\) is not constant on some mask. The actual rooted product \(g\odot w\) is a pure grade-**six** vector, since the grades are two and four. Thus
\[
                          g\odot w=u+w\odot Q(c),\qquad
                         u\in U_f,\quad \deg Q\le2.
\]
If \(Q=0\), the left side being constant on each mask and \(g\) nonzero there would make \(w\) constant on each mask, contrary to the assumption. At every exterior clock where any actual \(w\) value is nonzero, the left side and \(u\) both vanish; hence that clock is a root of \(Q\). There are at most two such exterior labels. As there are at most three distinct mask clocks, the genuine support of at least five leaves exactly two exterior \(w\)-live labels and three **different and disjoint** mask clocks. On each of those three masks \(w\) must vary, or its clock would not contribute to this support. Comparing two different \(w\) values inside that same physical mask (where \(g\) and \(u\) are constant) gives \(Q(c_i)=g_i\) on the class. In particular
\[
                             Z=Q(c)-g
\]
vanishes on all actual masks and on both exterior \(w\)-live numerical clocks. This argument does not assume the masks have distinct clocks at ingress: the three distinct clocks were forced by putative uncleared variation.

## 2. The first actual nonzero row refunds its diagonal and sees a positive square

There is an exterior physical row with \(Z_i\ne0\). If none existed, \(Q(c_i)=0\) on every weighted row (all masks have zero weight), giving \(\sum b_i Q(c_i)^2=0\). The exact ordinary scalar moment of this degree-at-most-four polynomial is the strictly positive integral \(\int_0^1 Q(t)^2\,dt\), impossible since \(Q\ne0\). Let \(i\) be the **first original physical** nonzero entry of \(Z\), and \(z=c_i\). By the preceding structure it is exterior and \(w_i=0\). Also \(z\ne0\): the exterior relation \(L_7(c)=w S(c)\) has \(L_7(0)\ne0\), so any exterior physical origin has \(w\ne0\) and was already killed by \(Z\). No sign or numerical ordering of the actual other clocks is used.

The true commutator \(K_A=CA-AC-A^2\) sends this grade-two input to \(F_4\), since the scalar ideal identity is \(xJQ-J(xQ)-J^2Q=0\). At the row \(i\), every grade-four pure value vanishes (exterior and \(w_i=0\)). Also \(Z\) is zero at every physical predecessor; hence the commutator value at \(i\) is exactly \(-a_{ii}^2 Z_i\) by lower triangularity. Thus the actual diagonal \(a_{ii}\) is zero.

Now use the genuine grade-four input \(Q(c)\odot Z\). Every physical predecessor of \(i\) has \(Z=0\), so its input component is zero regardless of its clock. The \(i\)-th input need not be zero, but its coefficient \(a_{ii}\) has just been proved zero; no later input can contribute to row \(i\). Therefore the literal numerical value of \(A[Q(c)\odot Z]\) at \(i\) is zero. Its ideal scalar primitive, however, is \(J[Q^2](z)\), with a pure discrepancy in \(F_5=U_f+w\mathcal P_1(C)\). That pure discrepancy also vanishes at the same row. The actual identities would therefore give
\[
                0=J[Q^2](z)=z\int_0^1 Q(zt)^2\,dt .
\]
The inner integral is strictly positive: \(z\ne0\) and \(Q(zt)\) is a nonzero polynomial. The right side is nonzero, including if \(z<0\) (the orientation factor is then negative, not zero). This contradiction gives the claimed within-mask constancy. The literal indicator subtraction changes neither the bands nor \(b\odot w\), since all mask weights are zero. The proof used no terminal partner or pooled-weight cancellation.

## Replay

Both exact modes check the effective-clock support count and the triangular degree-two commutator refund, then independently test the shifted square integral for both signs of its actual upper limit. The true pure-band and head-support hypotheses are the pinned mathematical inputs.
