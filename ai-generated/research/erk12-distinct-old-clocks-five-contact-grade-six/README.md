# An exact five-contact rank drop with three distinct old abscissae

There is a real ten-row prefix of the proposed 19-stage two-pole architecture in which the first five honest rows have all the required size-six primitive traces. Unlike a generic prefix of this architecture, the first six raw donors have rank five on the weight vectors through size five. The remaining direction is visible at size six.

For the fixed clocks constructed here there is nevertheless no admissible sixth honest row. This is an exact obstruction from the *lower* and nonunary size-six profiles alone; changing the silent helper's arbitrary kernel tap cannot remove it. Neither the construction nor the obstruction changes an unrestricted stage-count bound.

## The physical prefix and its true lower profiles

Use reflected clocks \(T=1-X\) and the normalized original Butcher weight vectors
\[
 \boldsymbol\Psi_t \coloneqq \frac{t!}{|t|}\boldsymbol\Phi_t(A).
 \tag{1}
\]
The first three physical rows are the following three-stage inlet, with distinct abscissae:
\[
 A_{\mathrm{old}}=
 \begin{pmatrix}0&0&0\\2/3&0&0\\1/4&3/4&0\end{pmatrix}.
\]
For the three old values use the quadratic interpolation decoder
\[
 D(X)\coloneqq
 \left(\frac{3X^2-5X+2}{2},\frac{9X(1-X)}2,3X^2-2X\right).
 \tag{2}
\]
Thus a subsequent row has its actual first three coefficients equal to the integral of \(D\) from \(0\) to its abscissa, minus the contribution of its strictly earlier raw coefficients. Equivalently, its primitive on \(\boldsymbol\Psi_t\) is that old integral plus its raw row applied to
\[
 \mathbf S_t\coloneqq
 \boldsymbol\Psi_t\vert_{\mathrm{raw}}-
 D\,\boldsymbol\Psi_t\vert_{\mathrm{old}} .
 \tag{3}
\]
In the expression \(D\boldsymbol\Psi_t\vert_{\mathrm{old}}\), \(D\) has one row evaluated at each raw abscissa.

The raw stage order is as follows. The helper is intended to have zero scalar output and mirror mass in the eventual architecture, but may have nonzero causal coefficients.

| Physical row | Role | Reflected clock |
|---:|---|---:|
| 1,2,3 | Old inlet | \(1,\ 1/3,\ 0\) |
| 4 | Rough row | \(a\) |
| 5 | First honest | \(b=101/110\) |
| 6 | Second honest | \(x=19/30\) |
| 7 | Third honest | \(y=19/44\) |
| 8 | Silent helper | \(h=7/10\) |
| 9 | Fourth honest | \(z=-1/15\) |
| 10 | Fifth honest | \(s=7/12\) |

The rough row has zero raw coefficients. Let \(Jf(T)=\int_T^1 f(u)\,du\) and \(K(T)=T(T-1)\). The actual size-three compensated weight vectors span \(\mathbf K\). Through size four the span is
\[
 \mathbf K,\quad \mathbf T\odot\mathbf K,\quad
 \mathbf S\coloneqq \mathbf X^{\odot3}+6(JK)(a)\mathbf e_a ,
 \tag{4}
\]
where each scalar polynomial is evaluated at the raw clocks, \(\odot\) denotes entrywise multiplication, and \(\mathbf e_a\) is the rough-coordinate basis vector. In particular the rough value of \(\mathbf S\) is \(3(1-a)K(a)\). The replay verifies the claims on the actual rooted profiles, including the rough and helper entries.

Impose \(B\mathbf K=JK\) on each honest and helper row. Write the next two actual primitive errors as
\[
 \begin{split}
 U_i&\coloneqq [B(\mathbf T\odot\mathbf K)]_i-J(TK)(T_i),\\
 V_i&\coloneqq (B\mathbf S)_i-\frac{(1-T_i)^4}{4}.
 \end{split}
 \tag{5}
\]
At the first honest row there is one raw donor. Its coefficient is \(JK(b)/K(a)\). Set \(\rho\coloneqq V_b/U_b\). The second row solves \(B\mathbf K=JK\) and \(V_x=\rho U_x\) with its two available raw donors. Require \(U_i/(1-T_i)\) to fit the affine interpolant of the first two values and \(V_i=\rho U_i\). The third row meets these three actual conditions with three raw donors. The helper has \(U_h=1\), \(V_h=\rho\) and satisfies the same \(K\) condition, but need not lie on the honest interpolation. Use the first three donors for its initial row.

At the fourth honest row, prescribe for each original size-five tree the primitive error divided by \(1-T\) to be the quadratic interpolation through the first three honest clocks. On its five actual donors the lower equations and nine size-five primitive targets have a rank-five pivot. Their nonzero compatibility residuals have common numerator factor
\[
 189573017920a^2-1337156190254a+1146514246897.
 \tag{6}
\]
This irreducible quadratic has two real roots, one in \((0.998,1)\) and one in \((6,6.1)\). The replay checks that all lower pivots and trace denominators are nonzero at both roots, as well as \(U_b,U_x\), \(JK(a)\), and the fourth row's coefficient on the helper. Thus the fourth row is a literal real row, not a fitted projection.

## Why the fifth honest row can meet every size-six condition

The important choice is the *mesh*, not another kernel fit. Let
\[
 \begin{split}
 H_5(T)&\coloneqq\prod_{u\in\{b,x,y,z,s\}}(T-u),\\
 J_5(T)&\coloneqq
 \frac{(2T-1)(66T^4-132T^3+84T^2-18T+1)}{132}.
 \end{split}
 \tag{7}
\]
The five-clock sum is \(5/2\) and \(H_5(1)=1/132=J_5(1)\). Therefore
\[
 R(T)\coloneqq T^2-\frac{346978}{231345}T+\frac{453227}{925380}
 \tag{8}
\]
is the monic normalization of \((J_5-H_5)/(1-T)\). It is coprime to \(J_5\). If \(\beta\) is the nonzero leading coefficient before monic normalization, then the quotient \(\mathcal W(T)\coloneqq J_5(T)/R(T)\) satisfies
\[
 \mathcal W(u)=\beta(1-u)\qquad (H_5(u)=0).
 \tag{9}
\]
In particular the two lower error interpolations already earned are also the desired \(\mathcal W\)-cofactor interpolations on the five-clock mesh.

Let \(\boldsymbol\gamma\) be the five cardinal interpolation weights at \(T=1\), namely
\[
 \gamma_i\coloneqq\frac{H_5(1)}{(1-T_i)H_5'(T_i)}.
 \tag{10}
\]
For polynomials, write \(\Gamma(f)\coloneqq\sum_i\gamma_i f(T_i)\). Polynomial division by \(H_5\) gives
\[
 \Gamma(T^k)=1\ (0\leq k\leq4),\qquad
 \Gamma(T^5)=\frac{131}{132},\qquad
 \Gamma(T^6)=\frac{257}{264}.
\]
On the ten physical coordinates define a row \(\mathbf L^\top\) supported on the old origin and the first four honest coordinates:
\[
 \begin{split}
 L_i&\coloneqq-\frac{T_i-s}{5}\gamma_i
       \quad(i\text{ among the first four honest rows}),\\
 L_1&\coloneqq -\sum_{i\ne1}L_i .
 \end{split}
 \tag{11}
\]
The coefficient at the fifth honest row is zero. The above seven moments give
\[
 \mathbf L^\top\mathbf T^{\odot j}=\Gamma(JT^j)
        \qquad (0\le j\le5).
 \tag{12}
\]
Moreover \(\mathbf L^\top\) annihilates the vector supported on the five honest coordinates with entries \(\mathcal W(T_i)f(T_i)\) for every \(f\in\mathbb R[T]_{\le2}\): its evaluation is \(-\beta\Gamma((T-s)(1-T)f)/5=0\). It also annihilates the two nonorigin old coordinates, the rough coordinate, and the helper coordinate.

Write \(A_i\) for the actual row at the honest clock \(T_i\). Define the physical fifth honest row by
\[
 A_s\coloneqq
 \frac{\mathbf L^\top-\sum_{i=1}^{4}\gamma_i A_i}{\gamma_5}.
 \tag{13}
\]
All its entries lie in preceding coordinates, and (12) for \(j=0\) gives its required row sum \(1-s\).

For every original tree with \(|t|\le6\), the normalized profile on the first four honest rows has ideal component \(X^{|t|-1}\) plus a component \(\mathcal W f\) of degree \(\deg f\le2\). To see this, the children of \(t\) have total size at most five; at most one child has size at least four. Its primitive error has the already imposed affine or quadratic cofactor, while all other child primitives are pure powers. At the old origin the profile is the ideal component. There is no need to presume any truthful profile at the rough coordinate, helper, or nonorigin old coordinates.

Applying (12) and the annihilations of \(\mathbf L^\top\), equation (13) therefore gives
\[
 \sum_{i=1}^{5}\gamma_i
 \left(A_i\boldsymbol\Psi_t-\frac{(1-T_i)^{|t|}}{|t|}\right)=0
 \qquad(|t|\le6).
 \tag{14}
\]
By (9) and (10), this is, up to a nonzero factor, the fourth divided difference of the actual primitive error divided by \(\mathcal W\). All twenty size-six cofactor traces fit cubics; all seventeen lower traces retain their required degrees (or vanish where required). This holds in the actual tableau at both real roots of (6), as checked by both the normalized and ordinary Butcher recursions.

## What the rank drop does and does not buy

The literal compensated input ranks are

| Input sizes through | First five raw donors | First six raw donors | First seven raw donors |
|---:|---:|---:|---:|
| 3 | 1 | 1 | 1 |
| 4 | 3 | 3 | 3 |
| 5 | 5 | 5 | 5 |
| 6 | 5 | 6 | 7 |

The fourth and fifth rows really use the helper. The fifth row also has a nonzero coefficient on the immediately preceding honest row. The one- and two-dimensional kernels on the six and seven donors through size five are genuine lower freedoms: a nonzero vector in either kernel changes some size-six primitive. The replay in fact checks that each vector of its chosen kernel bases has a nonzero evaluation on every original size-six input. All twenty size-six cofactor cubics have nonzero cubic coefficient. Thus the size-five rank drop does not make the new grade trivial.

For this fixed prefix, a sixth distinct honest clock \(T\) still cannot preserve the complete trace. Indeed, in the same two-pole continuation the size-four, size-five and size-six primitive errors divided by \(\mathcal W\) must keep their affine, quadratic and cubic polynomials, respectively. The trees of size at most three must retain zero error. Let \(F_t\) denote these earned polynomials (zero for the latter trees). After multiplying by \(R(T)\) the actual raw row compatibility target is
\[
 R(T)\left(\frac{(1-T)^{|t|}}{|t|}
      -\int_0^{1-T}D(X)\,dX\
                 \boldsymbol\Psi_t\vert_{\mathrm{old}}\right)
       +J_5(T)F_t(T).
 \tag{15}
\]
Use only the 17 lower trees and the 11 nonunary size-six trees. The seven physical raw columns have rank six on these inputs. Choose a nonsingular minor, solve its six equations, and take the consistency residuals on all the remaining actual inputs. The replay gives their exact common polynomial factor, over the quadratic field of (6),
\[
                    H_5(T)(T-1).
\]
Every possible real root repeats an honest clock or is the forbidden origin. This is a rank-six *rectangular* compatibility calculation, so it does not inadvertently pick a value of the free seventh coefficient. The replay also does not use any unary size-six equation in this calculation.

One may add an arbitrary kernel tap at the helper preserving its three size-four and lower inputs. This does not change any profile through size five or any nonunary size-six profile in these donor rows: a nonunary tree of size six has no child of size five. The actual first four honest neighboring rows keep their raw coefficients, and (13) is unchanged. Hence the sixth-row veto includes every such helper tap, not just the representative initially selected.

## Context and replay

This local inlet fits the stage allocation of three old rows, one rough row, twelve distinct honest rows, one output-silent helper, one mirror and one retained endpoint. In the standard two-pole constant-multiplier continuation, the size-six cubic trace is a necessary consequence of the actual first marked adjoint and the elementary order-twelve pairings (see the preceding silent-helper construction). The ten-row prefix constructed here has neither a scalar quadrature nor a tail assigned. Its successful conditions are literal primitive interpolation conditions, not ordinary order conditions for a ten-stage method.

Run with Python 3 and SymPy:

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
python3 -B replay.py | cmp - replay.expected.txt
~~~

The arithmetic and real-root guards are exact. No Lean formalization or unrestricted impossibility is claimed.
