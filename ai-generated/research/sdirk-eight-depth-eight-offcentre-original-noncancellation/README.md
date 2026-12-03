# The two-hop sandwich is nonzero at both off-centre middle placements

**Theorem (original characteristic-zero certificate).** Let a rooted-tree order-eight Runge–Kutta tableau have at most ten original stages, be lower triangular with common nonzero diagonal \(g\), and have no strict nine-edge path to an individually nonzero output weight. On the actual eight-edge spine of the [native physical reduction](../sdirk-eight-depth-eight-three-polarized-marked-gates-native/README.md), suppose the cover admits a doubled label at 3 or 5. The two-ended two-hop read \(D\) of the two genuine accelerated heads is nonzero. Consequently the two intervening singleton clocks are individually recovered from their original uncentered one-mark numerators divided by \(D\).

Together with the [separate central result](../sdirk-eight-depth-eight-central-original-noncancellation-native/README.md), the same sandwich is nonzero at *each attained placement* 3, 4 or 5. This packet neither rules out these placements nor asserts that other placements admit the same recovery. It gives no separate conclusion about cancellation of the eight-hop output mass at an off-centre placement, and makes no nine-edge assertion.

## Physical reduction

Orient the attained cover so its doubled label is 5 and its middle singleton labels are 3 and 4. Call the opening in that orientation \(v\), and the opposite opening \(u\). If the original cover doubles at 3, this is the reflected orientation with original initial weight column \(b\), strict operator \(N^{\mathsf T}\), clock \(I-C\), and terminal row \(\mathbf1^{\mathsf T}\). These are genuine physical vectors. No division by an output weight, a clock difference, or a two-hop or edge weight is used.

Take the normalization of the [original head formulas](../sdirk-eight-depth-eight-short-head-direct-trilinears/README.md), multiplying each raw scalar by \(8!\) and each accelerated head by \(2/g^3\). In the divided-power basis the coefficient vector at opening \(t\) is
\[
  h(t)=\bigl(2g^2t^2(t-1),\ -2gt(2t-1)(t-2),\ 2(t-1)^2(t-2)\bigr).
\]
It is nonzero: the last coefficient is nonzero except at \(1,2\), where respectively the middle or first coefficient is nonzero. A word records letters in order from input to output; \(N\) is a strict hop and \(C\) the clock of the chosen orientation. The [paid clock identities](../sdirk-eight-depth-eight-physical-five-flags-native/README.md) give
\[
 M=W_{NNN}=0,\qquad
 D=W_{NN},\qquad W_{CNN}=c_3D,\qquad W_{NCN}=c_4D .
\]
The three-hop read vanishes by separation of the two accelerated heads. Each of the marked words has total grade seven, and centering at the indicated singleton forces zero. Equivalently, reversal sends the two genuine numerators to \(D-B,D-A\) in their reversed order. Assume \(D=0\) only now. The four displayed word evaluations all vanish, regardless of the individual middle clocks.

For each of the four words \(w\), apply \(J-gI\) or multiplication by \(X\) to the left profile \(h(v)\) from input to output, where \(Jf(X)=\int_0^X f(t)\,dt\). If the resulting divided-power coefficients are \(a_i\), put
\[
  r_w(j)=\sum_i \frac{8!a_i}{(i+j+1)!},\qquad 0\le j\le2.
\]
Thus \(r_w h(u)=W_w=0\) for all four rows. The right profile is nonzero, so **all** four \(3\times3\) minors vanish, not just one pivot minor. The proof uses no nonvanishing minor or choice of a physical kernel coordinate.

## A single unlocalized diagonal obstruction

Let \(K_0,K_1,K_2,K_3\) be the \(3\times3\) minors in lexicographic row-subset order for \(NNN, NN, CNN, NCN\), removing only their nonzero integer contents, signs and powers \(g^{2,2,3,2}\), respectively. Each complete \(K_i\) has bidegree \((9,9)\) in \((g,v)\). In particular, \(K_0\) retains **all** its \(v\)-factors, including \(v^3(v-1)^2(v-2)\) and the remaining \((9,3)\) factor. None of those is canceled or assumed nonzero.

The necessary common right head must also come from the physical scalar \(u\), rather than an arbitrary projective vector. Use just the original two reads \(M,D\), both cubics in \(u\), and retain the whole resultant
\[
 T(g,v)=\operatorname{Res}_{u}(M,D).
\]
It has bidegree \((31,18)\). At a common physical finite point, \(T\) vanishes. Form
\[
 R_i=\operatorname{Res}_{v}(K_0,K_i) \quad (i=1,2,3),
 \qquad R_4=\operatorname{Res}_{v}(K_0,T).
\]
Their actual \(g\)-degrees are 126, 126, 126 and 369. In each case the fixed-size Sylvester determinant vanishes whenever its two operands have a common finite root: the shared root's vector of consecutive powers is a nonzero kernel vector, even if one or both leading coefficients vanish after specialization. The same argument applies first to \(T\). No specialized degree, factor irreducibility or modular lifting is required.

Write \(\overline R_i\) for \(R_i\) with its nonzero integer content and sign removed. The [original coefficient archive](original.json.gz) gives integer polynomials \(U_i\) and a positive 7,466-bit integer \(c\) for which
\[
 \sum_{i=1}^{4} U_i(g)\overline R_i(g)=c\,g^{17}.
\]
Their degrees are \(396,396,-\infty,62\); the third multiplier is zero, but its full operand and resultant are independently checked. All the resultants vanish at a hypothetical physical point. The identity therefore contradicts \(g\ne0\) in any characteristic-zero field. In particular, no exceptional line \(v=0,1,2\), degree-dropping fiber, or intersection of factors requires a separate inference.

## Replay

From this directory with python-flint:
~~~
python3 -B certify.py | cmp - original-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
~~~
The first route works over the original integer polynomial rings and multiplies out the full univariate Bézout identity. The second reconstructs the literal rows by ordinary monomial integration against \((1-X)^j/j!\), checks the complete minors on a \(14\times10\) integer grid (raw bounds 13 in the diagonal and 9 in the ratio), then rebuilds 1,691 padded integer Sylvester matrices. For \(R_{1,2,3}\) the degree bound is \(9\cdot9+9\cdot9=162\); for \(T\) it is \((7\cdot3+6\cdot3,3\cdot3+3\cdot3)=(39,18)\). Once the entire \(T\) is verified, its actual bidegree bounds \(R_4\) by \(9\cdot18+31\cdot9=441\). The grids contain one more point than each bound in each variable. An independent integer convolution checks the final identity. This packet is a written physical consequence with exact original-field arithmetic, not a new end-to-end Lean theorem.
