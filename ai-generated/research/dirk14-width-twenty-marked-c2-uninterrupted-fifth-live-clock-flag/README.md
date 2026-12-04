# Live uninterrupted first-five DIRK14 prefixes have a fixed explicit-fifth endpoint

**Scope.** Use the real marked width-20 order-14 \(C(2)\) chart with four literal ghosts \(K\), \(F_5\subset K\) of rank three, and actual \(F_6=K+\mathbf w\mathcal P_1(\mathbf c)\), \(F_7=K+\mathbf w\mathcal P_2(\mathbf c)\). Assume the first five proper dirty rows have distinct nonzero clocks, the first four heads are nonzero, and there is no other retained row in this physical prefix except the literal origin with head zero. Suppose the fixed dirty relation is \(wR=D(c)\) with \(\deg R\le1\) (sole clean origin), or \(wR=cD(c)\) with \(\deg R\le2\) (no clean origin), where \(D=L_7'/56\). Then precisely one of the fourth and fifth diagonals is zero. If it is the fifth, its true clock is one and the first-four recurrence parameter lies in the explicit set \(\{-7,-6,-5,-4,-3\}\). These are necessary conditions, not exclusions of either surviving prefix type.

The [fifth zero-head obstruction](../dirk14-width-twenty-marked-c2-fifth-head-hypergeometric-stop/README.md) pays the nonzero fifth head on this scope. For an implicit fourth, the usual grade-five affine cut forces the input \(xV_4\), with \(V_4\) the original first-four proper hull, to be on the cut: the kernel of the cut on \(xV_3\mathcal P_1\) must vanish at the fourth clock. The zero quadratic commutator of \(xV_4\) makes the actual fifth explicit. Conversely, an explicit fifth forces a nonzero fourth diagonal by the [direct comparison of the four- and five-node recurrences](../dirk14-width-twenty-marked-c2-fourteen-live-one-proper-clean-complete/README.md#1-an-explicit-fifth-forces-the-resonance-directly). This yields the stated dichotomy. Neither step needs a rational head at extraneous clocks.

## 1. The explicit fifth must be at the terminal clock

Let \(d\ne0\) be the actual fifth clock and normalize \(t_i=c_i/d\) for the first five proper nodes. The actual four- and five-node recurrences in this branch have effective endpoint \(t_5=1\), and reciprocal parameters \(\sigma,\sigma+1\) with \(\sigma\ne0,-1\). The [finite moment and Rolle argument](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-silent-late-exclusion/README.md) excludes \(\sigma=1,\ldots,7\), and the exact relation of the four and five weights pays the normalized five-node moments
\[
                  \mathcal M(t^j)=(2)_j/(1-\sigma)_j,
                           \qquad 0\le j\le7 .
\]
The parentheses here denote rising factorials, and \(\mathcal M\) is the true normalized five-node sum with weights proportional to \(t_i/(w_iV_5'(t_i))\), where \(V_5\) is its monic hull.

Under \(wR=D(c)\), multiplication of these weights by \(D(dt_i)\) leaves weights proportional to \(t_iR(dt_i)/V_5'(t_i)\), of numerator degree at most two. Under \(wR=cD(c)\), the result is proportional to \(R(dt_i)/V_5'(t_i)\), also of degree at most two. Thus five-node interpolation kills their constant and linear moments, giving
\[
                         \mathcal M(D(dt))=\mathcal M(tD(dt))=0 .
\]
These two moments alone forced \(d=1\) and \(\sigma\in\{-7,-6,-5,-4,-3\}\) in the elementary differential-equation proof in the preceding link. In particular the fifth proper dirty row genuinely shares the terminal clock one, but is not identified with the terminal row.

## 2. The first four clocks are a one-parameter Jacobi pencil

At these negative values, the normalized four-node moments are
\[
                  (2)_j/(2-\sigma)_j,\qquad 0\le j\le6,
\]
the moments of the positive probability measure proportional to \(t(1-t)^{-\sigma-1}dt\) on \([0,1]\). These normalized four-node weights are individually positive: evaluate the square of each four-node cardinal, of degree six, in this positive functional. Their monic quartic \(U_4\) is orthogonal to \(\mathcal P_2\) for the same measure, because it vanishes at those four nodes. Consequently \(U_4\) is the monic degree-four Jacobi polynomial plus a scalar multiple of the monic degree-three polynomial for that weight. There are at least three roots in \((0,1)\): otherwise multiply by the hull of all its sign-changing roots in \((0,1)\), of degree at most two, to contradict the positive integral. The proof does not numerically order the physical rows.

Equivalently, writing \(h=(\sigma-7)[t^3]U_4\), its lower coefficients are
\[
 \begin{split}
 [t^2]U_4&=\frac{12(h-10)}{(\sigma-7)(\sigma-6)},\\
 [t^1]U_4&=\frac{12(3h-40)}{(\sigma-7)(\sigma-6)(\sigma-5)},\\
 [t^0]U_4&=\frac{24(h-15)}{(\sigma-7)(\sigma-6)(\sigma-5)(\sigma-4)} .
 \end{split}
\]
The identities follow by testing against \(1,t,t^2\); the positive Gram makes these three coefficients unique for each \(h\). Thus in this branch only a single quartic shape parameter and the physical ordering remain in the first-five clocks. It is not a construction of an actual tableau.

## 3. The complementary explicit-fourth branch has one fixed-head constraint

If instead the fourth is explicit, normalize its clock to one. The normalized four-node moments are again \((2)_j/(2-\sigma)_j\) through degree six from the direct first-four recurrence. The actual fourth absolute clock \(d=z_4\ne0\) then satisfies
\[
                     \sum_{j=0}^6
                       \frac{(-6)_j(9)_j}{(2-\sigma)_j\,j!}\,d^j=0 .
\]
Indeed multiplying those four normalized masses by \(D(dt_i)\) gives barycentric numerators of degree at most two in either fixed mesh relation, so their sum is zero. The denominators are the guarded ones of the explicit-fourth cubic calculation (the three other actual normalized nodes are distinct, nonzero and different from one). At the sole intervening parameter value 4, that cubic has only one real root, so no denominator exception is introduced. This is one polynomial constraint of degree six on \(d\), not an exclusion or assertion that its roots lift.

## Replay

The two exact modes verify the rational quartic pencil and the moment identity used in the complementary branch. The chronological and root conditions are stated precisely above. No standalone Lean theorem or new unrestricted stage-count bound follows.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
