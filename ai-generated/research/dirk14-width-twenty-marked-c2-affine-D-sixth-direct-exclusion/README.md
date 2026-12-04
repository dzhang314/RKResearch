# Two marked sixth reads exclude the entire real affine-\(D\) chart

**Scope.** In a real width-20 order-14 \(C(2)\) lower triangular tableau with marked flag \(c_s=1,\ b_s\ne0,\ e_6=13,\ e_7=15,\ e_{11}=19\) and live numerical \(q\)-pools, neither of the following can occur: the sole nonterminal weighted clean row is the literal origin; or there are no nonterminal weighted clean rows and dirty numerical clock zero repeats. This closes the affine-\(D\) marked chart in these exact senses. It does not exclude the neighboring no-clean chart with no repeated zero, or tighten the unrestricted real width-20 bound.

The [dead-fourth exclusion](../dirk14-width-twenty-marked-c2-dead-fourth-direct-exclusion/README.md) and [live explicit-fourth stop](../dirk14-width-twenty-marked-c2-live-explicit-fourth-direct-stop/README.md) give an implicit live fourth and explicit live fifth. The [affine-\(D\) first-five packet](../dirk14-width-twenty-marked-c2-affine-D-fifth-quartics/README.md) gives the fourth-head refund, the five specific first-four quartics, actual fifth clock one, and no repeated proper dirty clock anywhere in this branch. These results do not require that the four ghosts be all early or interposed. Let \(U_4\) be the corresponding monic first-four hull and \(V=(t-1)U_4\) the monic first-five hull. There are at least thirteen dirty numerical labels, so a sixth distinct proper dirty debut necessarily exists.

Choose the head scale so that \(w_iR(c_i)=D(c_i)\) on all proper dirty clocks, using the primitive affine \(R\) from the finite five-mesh table and \(D=L_7'/56\). The same choice applies at every proper dirty row, not just the first five. Let \(T\) be the physical principal array after omitting the four actual masks; in this proof it is used only through the sixth proper debut.

## 1. No additional zero can intervene before the sixth proper debut

The scalar profile \(tV(t)\) has degree six and vanishes at the literal origin and all first five proper dirty clocks. Its true principal primitive discrepancy lies in \(w\mathcal P_2\) by the grade-six mask refund. Its multiplier \(Q_1\) is the remainder of \(J(tV)R/D\) modulo \(V\), since the actual \(T\)-image is zero on the first five. This division is only in the monic five-node quotient; \(D\) is nonzero on those nodes by the live heads and the affine product.

If an additional numerical zero were to occur between the fifth and sixth proper debuts, take the first such row. Its head is nonzero: by unequal true heads when the literal origin is dirty, or by \(wR=D(0)=1\) when the literal origin is clean. Both the actual input and its principal image are still zero through this extra row, since the earlier positive-degree scalar values are zero and its own clock is zero. Therefore \(J(tV)(0)=0\) there forces \(Q_1(0)=0\). But the exact values in the five meshes are respectively
\[
              -127/3432,\quad -428/10725,\quad -32/4455,
                    \quad -17/17325,\quad -17/327600 .
\]
This is impossible. No proper copies can intervene either by the already paid proper-repeat exclusion. Thus the actual next retained row after the fifth is the sixth distinct proper debut.

## 2. A supported origin input makes two genuine sixth comparisons

After actually clearing its mask coordinates, the grade-six vector
\begin{equation}
              \mathbf u_0\coloneqq D(\mathbf c)-\mathbf w R(\mathbf c)
\end{equation}
has scalar model \(D\). It is one at the literal origin (whose head is zero), and zero at all proper dirty clocks. In the cleanless repeated-zero case, it may be nonzero at later numerical zeros. This does not affect any read through the sixth, since those zeros have just been excluded from the prefix. Its terminal value also need not be zero, and is not read by earlier rows. This is a true supported stage input, not a physical deletion or a substitution of a virtual clean row.

Use the grade-six inputs
\[
        V(\mathbf c)-V(0)\mathbf u_0,\qquad (tV)(\mathbf c),
\]
with their literal masks cleared. Their scalar models are
\[
                    F_0(t)= V(t)-V(0)D(t),\qquad F_1(t)=tV(t).
\]
Both actual inputs vanish at the literal origin and the first five proper dirties. At the sixth proper clock \(z\), their actual principal reads are \(\delta V(z)\) and \(z\delta V(z)\) for its unknown diagonal \(\delta\). The true grade-seven discrepancies yield the quadratic multipliers \(Q_0=\operatorname{rem}_V(JF_0\,R/D)\), \(Q_1=\operatorname{rem}_V(JF_1\,R/D)\), determined by the zero principal reads at the first five. Subtracting removes the actual diagonal and gives
\begin{equation}
                 G(z)\coloneqq z JF_0(z)-JF_1(z)
                              =w_z(z Q_0(z)-Q_1(z)).
\end{equation}

Let \(H(t)\) be the scalar polynomial of degree at most five, zero at the literal origin and matching the genuine head on the first five proper nodes. It is obtained by interpolating \(D/R\) modulo \(V\), then subtracting its constant at zero times \(V/V(0)\). The true head vectors \(\mathbf w,C\mathbf w\) belong to \(F_6\). Comparing them against \(H,tH\) gives true quadratic multipliers \(Q_H=\operatorname{rem}_V(JH\,R/D)\), \(Q_{tH}=\operatorname{rem}_V(J(tH)\,R/D)\); the comparison differences vanish on the first five and at the literal origin. At the sixth the two actual difference reads are \(\delta(w_z-H(z))\) and \(z\delta(w_z-H(z))\), and again cancel under subtraction:
\begin{equation}
                  J^2 H(z)=w_z(z Q_H(z)-Q_{tH}(z)).
\end{equation}
No comparison drops an unmodeled earlier tap: every prior retained input is either the literal origin or one of the first five proper dirty nodes.

## 3. No sixth clock can meet both equations and the affine mesh

Cross-eliminate \(w_z\). Put \(A_0=tQ_0-Q_1\), \(A_H=tQ_H-Q_{tH}\). At a genuine sixth clock both \(G A_H-(J^2H)A_0\) and \(R G-D A_0\) must vanish. The latter is divisible by \(V\) by the first-five interpolation. After removing only the known nonzero factors \(t^2 V(t)(t-1)\) from the first at a distinct nonzero sixth clock, and removing one additional \(t-1\) in the first four cases, the primitive remaining polynomials are:
\[
\begin{array}{c|l}
 \sigma&\text{cross-elimination condition}\\\hline
 -7&31t-28\\
 -6&9t-7\\
 -5&2t-1\\
 -4&13t-4\\
 -3&156t^2-169t+28
\end{array}
\]
Each entry is coprime over \(\mathbb Q\) to the corresponding quotient \((R G-D A_0)/V\). Thus it has no common root with it even over an algebraic closure. Every actual sixth clock must satisfy both, giving a contradiction. The early ghost equations are irrelevant to this obstruction once the five fixed affine-\(D\) clocks are paid.

## Replay

Fast mode computes all primitive multipliers by polynomial inversion and checks the final gcds. Direct mode uses actual multiplication matrices in the monic quotient, followed by exact substitution at the linear roots and the Sylvester determinant in the quadratic case. This is a mathematical marked-chart exclusion with two exact arithmetic checks, not a Lean-native proof or unrestricted stage-count result.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
