# No real marked width-20 DIRK14 tableau fails C(2)

**Scoped theorem.** Suppose a real ordinary lower-triangular order-14 tableau of physical width 20 has \(b_s\ne0\), \(c_s=1\), and genuine ranks \(e_6=13\), \(e_7=15\), \(e_{11}=19\). Then its original tableau satisfies \(C(2)\), that is, \(A\mathbf c=\mathbf c^{\odot2}/2\). There is no sign restriction on the output weights and there is no nonzero-diagonal assumption. This does not rule out the marked \(C(2)\) branch or improve the unrestricted stage floor.

Grade is tree order minus one. The [non-\(C(2)\) classification](../dirk14-width-twenty-marked-live-nonc2-final-mesh/README.md) already forces the extra-seventh branch, thirteen singleton \(q\)-dirty rows, four literal joint-zero ghost coordinate axes spanning \(K\), and exactly two weighted nonterminal \(q\)-clean rows. It also gives the genuine spaces
\[
  F_5=K+\mathbb R\mathbf w,\qquad
  F_6=K+\mathbf w\mathcal P_1(\mathbf c),\qquad
  F_7=K+\mathbf w\mathcal P_2(\mathbf c)+\mathbb R L_7(\mathbf c).
\]
Here \(\mathcal P_d\) denotes polynomials of degree at most \(d\), and the products with \(\mathbf w\) are entrywise. Use the terminal-normalized representative, which preserves genuine vectors through grade twelve, abscissae, weights, and triangularity. The [two-clean mesh](../dirk14-width-twenty-marked-extra-seventh-two-clean-mesh/README.md) gives \(\mathbf w\) zero on the ghosts, the clean rows and the terminal, and equal on the dirties to the common scalar polynomial \(P\). Its values at both distinct clean clocks are nonzero, and both clean clocks differ from one. The dirty abscissae are pairwise distinct; a clean row may share a numerical clock with a dirty row.

## 1. The first three dirty heads precede the earlier clean and are nonzero

At any row where \(F_6\) is zero, all taps on \(K\) vanish because \(AK\subset F_6\), and genuine scalar inputs through degree five are integrated exactly at that row. In fact, with \(Jp(x)=\int_0^x p(t)\,dt\), the primitive discrepancy \(A p(\mathbf c)-(Jp)(\mathbf c)\) belongs to \(F_6\) when \(\deg p\le5\).

Let \(i\) be the first actual clean row, at clock \(a=c_i\). It cannot be at zero. The [true grade-five supported direction](../dirk14-width-twenty-marked-extra-seventh-clean-prefix-ranks/README.md#2-the-actual-dirty-prefix-before-the-earlier-clean-has-at-most-six-rows) \(\mathbf Z\) has scalar profile \(P\), is supported on the two clean rows and the terminal, and has value \(P(a)\) at this row. Lower triangularity and vanishing \(F_6\) at this row give \(A_{ii}P(a)=JP(a)\). If \(a=0\), then \(A_{ii}=0\). There are at most six dirty predecessors by that same prior result. All ghost taps are zero, and no other clean row precedes it. Scalar integrals through degree five at zero are all zero; Vandermonde on those at-most-six distinct dirty donors forces every remaining tap to vanish. A literal zero row at clock zero annihilates every pure vector: the one-vertex tree has stage value one, and all nontrivial trees have stage value zero, exactly their scalar profiles at zero. This is impossible here because \(L_7(\mathbf c)\in F_7\) and \(L_7(0)=-1\).

Since \(a\ne0\), at least three distinct dirty clocks different from \(a\) must precede the earlier clean. If there were at most two, the product of \(x-a\) and the square of their monic hull would have degree at most five. It vanishes at every accessible non-ghost clock, including the clean diagonal, but has nonzero integral from zero to \(a\) by its constant sign off finitely many roots. This also works for negative \(a\), with reversed integral orientation. Scalar exactness at the clean row gives a contradiction.

If one of the first three dirty heads were zero, \(F_6\) would vanish at that row. No clean row precedes it. At a nonzero abscissa the same degree-five sign argument uses the at-most-two earlier dirty clocks and excludes the row. At clock zero the available dirty clocks, including its own, are distinct and number at most three. Scalar exactness and Vandermonde again force a literal zero row, already impossible. Thus the first three dirty heads all have nonzero \(\mathbf w\)-value.

## 2. A three-dimensional polynomial space is too large for the available pure values

Let \(u_1,u_2,u_3\) be the first three dirty abscissae in physical order, and put
\begin{equation}
  V(x)\coloneqq\prod_{i=1}^{3}(x-u_i).
\end{equation}
For each \(p\in V\mathcal P_2\), start with the true grade-five scalar vector \(p(\mathbf c)\) and subtract its values on the four literal ghost axes. The resulting vector still has scalar profile \(p\) because all of \(K\) is genuinely pure in grade five. It vanishes at every row through the third dirty, including all ghosts in that prefix. Lower triangularity makes its \(A\)-image vanish on the same prefix. Consequently the three values of \(Jp\) at \(u_1,u_2,u_3\) must be the restrictions of a genuine \(F_6\) vector, up to sign. At dirty rows the available values are those of \(\mathbf w\mathcal P_1(\mathbf c)\).

If none of the three abscissae is zero, a primitive in the evaluation kernel has three double roots, since \(p(u_i)=0\), and also the distinct root zero. Its degree is at most six, so \(Jp=0\) and \(p=0\). The three evaluations thus have rank three, whereas \(\mathbf w\mathcal P_1(\mathbf c)\) on those rows has dimension at most two.

If one of the three abscissae is zero, its \(\mathbf w\)-value is nonzero, but \(Jp(0)=0\) for all inputs. The available affine multiplier must vanish at zero, leaving dimension at most one. A primitive in the evaluation kernel is still divisible by \(V^2\) and has degree at most six. Such primitives therefore form a space of dimension at most one, so the rank of the three evaluations on \(V\mathcal P_2\) is at least two. This is again impossible.

These cases exhaust the extra-seventh branch of the marked non-\(C(2)\) classification. No subsequent dirty or clean positions, clock sorting, or moving resultants are needed. In this same branch the earlier clean-gap jet exclusion is superseded by the full exclusion here.

## Replay

The two exact modes independently verify determinant factorizations for the three evaluations and for a two-row minor in the origin case. The root-count proof above does not require these calculations. The scoped proof is mathematical, not a new standalone Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
