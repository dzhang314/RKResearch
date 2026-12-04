# The non-C(2) extra-seventh two-clean chart cannot straddle the fourth/fifth dirty gap

**Scope.** Use the [marked non-C(2), extra-seventh, singleton two-clean width-20 chart](../dirk14-width-twenty-marked-extra-seventh-clean-prefix-ranks/README.md), with thirteen actual dirty clocks, four literal joint-zero ghost axes \(K\), and two actual nonterminal clean rows at \(a,b\) in physical order. The exact spaces are \(F_5=K+\mathbb R\mathbf w\), \(F_6=K+\mathbf w\mathcal P_1\), and \(F_7=K+\mathbf w\mathcal P_2+\mathbb R L_7(c)\). We prove \(a\ne0\), the first three actual dirty heads are nonzero, and the earlier clean cannot precede the fourth dirty while the later clean follows the fifth. Thus if \(a\) has exactly three preceding dirties, \(b\) must enter before the fifth. The rest of this chart remains open.

Let \(P=S/((x-a)(x-b))\) be the reference polynomial of the pinned mesh, chosen so that the true grade-five \(\mathbf w\) has value \(P(c)\) at all dirty rows and vanishes on \(K\), both clean rows, and the terminal. In particular \(P(a),P(b)\ne0\) and \(L_7(a)\ne0\). As usual \(Jf(x)=\int_0^x f(t)\,dt\). The original clean scalar primitives through degree five are exact, since \(F_6\) vanishes at both clean rows, and all clean \(AK\) taps are zero.

## 1. No earlier clean at numerical zero, and no dead head in the first three dirties

A row whose literal \(A\)-row is zero has \(c_i=0\) and its rooted stage values equal the scalar profiles at zero in every grade: the constant leaf has value one and every nontrivial rooted evaluation is zero. It therefore annihilates every genuine pure vector. In this chart such a row cannot occur because \(L_7(c)\in F_7\) and \(L_7(0)\ne0\).

Suppose \(a=0\). The actual compensated grade-five vector \(\mathbf Z=P(c)-\mathbf w\), with its \(K\)-values cleared, is supported on the two actual clean rows and terminal. At the earlier clean row, causality gives \(A\mathbf Z(a)=A_{aa}P(a)\), while its clean primitive is exactly \(JP(a)\). Thus \(a=0\) forces \(A_{aa}=0\). There are at most six distinct dirty predecessors of this row by the proved earlier-clean prefix bound. All ghost taps are zero, no other clean row precedes it, and its own diagonal is zero. The exact scalar reads through degree five at zero force every tap to those at-most-six distinct donors to be zero by Vandermonde. This would be a literal zero row, impossible. Hence \(a\ne0\).

At \(a\), if there were at most two distinct earlier dirty clocks other than \(a\), \((x-a)\) times the square of their monic hull would have degree at most five, vanish at every accessible clock, and have nonzero integral from \(0\) to \(a\) by its constant sign on the oriented interval. This contradicts scalar exactness and pays at least three actual dirty predecessors. If any one of the first three dirties had zero head, it would itself integrate through degree five exactly with no ghost taps (all \(F_6\) is zero there). There is no earlier clean and at most two preceding dirty labels. At a nonzero clock the same squared-hull sign test contradicts exactness. At clock zero the exact scalar reads through degree five on the distinct prior dirty clocks and itself make its entire row zero by Vandermonde, again impossible. Thus all three first dirty heads are genuinely nonzero.

## 2. The earlier clean zero removes the seventh leakage before the pivots

Suppose that the earlier clean precedes the fourth distinct dirty row while the later clean follows the fifth. Clear the genuine \(K\) axes in grade five and above and restrict to the original nonterminal array. This is a causal projection on the actual low scalar profiles: the masks are genuine pure, and the terminal never affects earlier rows. Its commutator \(CA-AC-A^2\) on a grade-five input has pure seventh trace \(\mathbf w Q_2+\kappa L_7(c)\) on the retained rows. Apply the scalar identity \(xJ-Jx=J^2\), with the mask refund separately earned at each intermediate operation.

For any dirty polynomial \(v\) of degree at most five, use scalar profile \(f=v-v(a)P/P(a)\) and the true pure addition \(v(a)\mathbf w/P(a)\). This equals \(v\) on dirties and is zero at the earlier clean. Take \(v\) first the hull of the first three dirties, then the hull of the first four. In the proposed chronology both inputs are zero through the earlier clean and first three dirties. Their commutator has actual zero value at the earlier clean, forcing \(\kappa=0\). Its three earlier dirty values are zero, and all three heads are live, so its quadratic multiplier is zero. This forces the fourth and fifth literal diagonals to vanish. Evaluating the first zero commutator at the fifth forces the literal fourth-to-fifth tap zero, because those two pivots are consecutive after the ghost masks are cleared and the second clean is later. They share only the first three dirties and the earlier clean as possible predecessors.

## 3. The scalar first jet makes the common-predecessor rank impossible

Use true grade-six inputs \(f(c)+\mathbf w q(c)\), \(f\in\mathcal P_6,\ f(a)=0,\ q\in\mathcal P_1\), and clear \(K\). Impose zero numerical inputs at the first three dirties. This has dimension at least \(6+2-3=5\), and its projection to \(f\) is injective by the three distinct nonzero heads. The actual \(A\)-images vanish through the first five dirties and at \(a\). At \(a\), the actual leakage coefficient of the seventh pure part is therefore \(-Jf(a)/L_7(a)\). On the five dirty labels the scalar polynomial
\[
                  T_0 f \coloneqq Jf-\frac{Jf(a)}{L_7(a)} L_7
\]
lies in the trace of \(\mathbf w\mathcal P_2\). It also satisfies
\[
                  T_0 f(a)=0,\qquad
                  (T_0 f)'(a)=\frac{L_7'(a)}{L_7(0)}\,T_0 f(0),
\]
using \(f(a)=0\) and \(Jf(0)=0\). The map \(f\mapsto T_0f\) is injective, since \(Jf(0)=0\) and \(L_7(0)\ne0\).

Let \(V_5\) be the monic hull of those five distinct dirty clocks. If \(a\) is different from all five, an evaluation-kernel polynomial \(T_0f\) must be \((x-a)V_5\) times an affine, by degree at most seven. The displayed jet cuts this two-dimensional space independently: the affine \(x\) gives nonzero derivative at \(a\) (since \(a\ne0\) and \(V_5(a)\ne0\)) and zero value at zero. Hence the kernel is at most one-dimensional, and the rank is at least four, more than the available three.

If \(a\) is already a dirty label, the initial kernel bound is three dimensions (\(V_5\mathcal P_2\)); the same jet is independent, using multiplier \(x\), \(a\ne0\) and \(V_5'(a)\ne0\). Hence the kernel is at most two-dimensional. But the dirty head at that numerical label is \(P(a)\ne0\), so \(T_0f(a)=0\) forces the actual quadratic multiplier to vanish at \(a\). Its rank is at most two, versus the scalar lower bound three. This contradicts the proposed chronology in both cases.

## Replay

Both exact modes check the origin/early-clean jet and the two finite-dimensional rank differences. The physical prefix arguments are exact mathematics using the earlier pinned mesh. No native Lean or unrestricted stage-floor claim is made.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
