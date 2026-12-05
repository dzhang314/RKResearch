# Complete nonterminal four-ghost extreme exclusion

**Scoped theorem.** An original real ordinary order-fourteen lower triangular, width-20 tableau in the nonterminal rank window \((e_6,e_7,e_{11})=(13,15,19)\), with \(C(2)\) failing, cannot have either eight numerical \(d\)-support labels with all signed pools zero or sixteen such labels with live pools. Here \(d\) is the original quadratic adjoint defect. Both grade-seven pure allocations are excluded, with no restrictions on individual ordinary weights, repeated labels, or their signs. Together with the separate seven-zero-pool exclusion this eliminates the entire zero-pool alternative **when \(C(2)\) fails**. Other live-pool counts and the \(C(2)\) chart remain separate.

The key new argument is a general low-rank origin restriction on the forward pure flag. It replaces the longer preliminary pair-structure and extra-zero-pair calculations; neither numerical pair geometry nor modular arithmetic on Gauss roots is needed.

## 1. A general restriction from two exterior pure directions

Let \(E_j,F_j\) be the numerical rooted and pure spaces, with grade one less than tree order and the exact-integration scalar-profile convention. For clarity, the scalar profile of an individual numerical weight vector is a constant times \(X^{\operatorname{ord}(t)-1}\), and pure vectors are numerical evaluations of zero-profile combinations of these weights. In particular \(E_j=\mathcal P_j(\mathbf c)+F_j\).

Suppose a literal coordinate subspace \(K\) is contained in the genuine \(F_5\); its axes are supported on selected individual physical rows. Call all remaining physical rows exterior. Assume:
\[
 \dim(F_6|_{\mathrm{exterior}})\le2,
 \qquad
 \text{at least three distinct nonzero exterior clocks exist.}
\tag{1}
\]
We prove that there exists an exterior row at clock zero at which **all** vectors of the genuine \(F_7\) vanish. This conclusion uses neither a pair-support assumption nor the decomposition of the exterior pure space as a head times affine polynomials.

Let \(T\) be the principal lower triangular subarray on the exterior rows, in original physical order. Write \(Jp(X)=\int_0^X p(x)\,dx\), and let polynomials denote their actual scalar evaluations on the chosen array. For every \(\deg p\le5\), the omitted mask input is in \(K\) and its actual image under \(A\) is in \(F_6\). The true scalar discrepancy is also in \(F_6\). Thus
\[
                 Tp-Jp\in F_6|_{\mathrm{exterior}}.
\tag{2}
\]
No RK order has been asserted for this principal array.

Let \(a_1,a_2,a_3\) be the first three distinct nonzero exterior clocks in physical chronology, take their first physical occurrences as witnesses, and put \(V_3(X)=\prod_{j=1}^3(X-a_j)\). First suppose that no exterior zero occurs through the third witness. The three-dimensional polynomial space \(V_3\mathcal P_2\) then has zero numerical inputs throughout that exterior prefix. Its \(T\)-outputs are zero there by triangularity. The three primitive evaluations at \(a_1,a_2,a_3\) have rank three: a kernel primitive would have degree at most six, a zero at zero, and a double root at each of the three nonzero clocks, hence is the zero polynomial. By (2) these evaluations are restrictions of the exterior \(F_6\) trace, which has rank at most two. This is impossible. Hence some exterior zero occurs strictly before the third proper witness.

Now use the two-dimensional polynomial space
\[
                              X V_3\mathcal P_1 .
\tag{3}
\]
Again all actual exterior inputs and their \(T\)-outputs vanish through the third witness, now including every possibly repeated zero. Its primitive evaluations at the three witnesses have rank two, by the same root-count argument (zero is now an additional double root). Choose a basis of (3); their two discrepancy vectors in (2) are independent on these three witnesses and therefore span the **entire** exterior \(F_6\) trace by (1). On every row through this third witness, each of these vectors has value \(-Jp(c_i)\). In particular, every exterior \(F_6\) vector is constant on each numerical clock within this physical prefix, and vanishes on all its exterior zero rows. This conclusion concerns actual values on repeated physical positions, not pooled weights or the numerical dimension of a reduced tableau.

Take the first actual exterior zero row \(i\) in this prefix. Its physical taps to all selected mask coordinates are zero because \(A K\subset F_6\) and the exterior \(F_6\) trace is zero at \(i\). By (2), its actual row in \(T\) kills every scalar polynomial of degree at most five, since \(c_i=0\) and \(Jp(0)=0\). In its prefix there are at most two distinct nonzero exterior labels and the zero label. Their scalar Lagrange cardinals have degree at most two, so the sum of its physical taps at **each** such numerical label is zero (including its own diagonal in the zero-label sum). This argument need not imply individual taps vanish when earlier rows repeat.

Every vector of \(E_6=\mathcal P_6(\mathbf c)+F_6\) is constant on each numerical clock among the exterior prefix through \(i\), by the proved \(F_6\) trace property. The grouped tap sums just obtained, no mask taps, and actual physical causality show that the original row \(i\) of \(A\) kills **every** vector of \(E_6\), not merely scalar polynomials through degree five.

For every nonleaf rooted tree of order at most eight, each child weight vector has grade at most six; its extension under \(A\) therefore vanishes at \(i\). The weight vector of the tree itself vanishes at \(i\), by the entrywise product at its root. The single-vertex tree contributes the constant vector, and its scalar profile is the constant one. Every zero-profile combination has zero coefficient on this vertex tree, since all other tree profiles have positive degree. Consequently all actual \(F_7\) vectors vanish at \(i\), as claimed.

This proves the restriction without assuming a zero original row, an origin weight of zero, or equal complete tree behavior of all repeated rows beyond grade six. In particular, under (1) and \(K\subset F_5\), the inclusion \(L_7(\mathbf c)\in F_7\), where \(L_7\) is the ordinary shifted Legendre polynomial, is impossible: \(L_7(0)=-1\).

## 2. Apply the restriction to both actual extreme charts

The [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md) pays exactly four literal joint-zero axes \(K\) in both scoped non-\(C(2)\) configurations and the actual pure spaces
\[
                F_5=K+\mathbb R w,\qquad
                F_6=K+w\mathcal P_1(C),\qquad f_6=6.
\]
In particular (1) holds: the exterior \(F_6\) trace has rank two. Every ordinary weight on \(K\) is zero, and ordinary quadrature through degree thirteen ensures at least five distinct nonzero exterior labels. Otherwise, if \(V\) is the hull of their at most four distinct nonzero labels, the polynomial \(XV^2\) has degree at most nine and vanishes on all ordinary-weighted clocks, whereas its integral on \([0,1]\) is strictly positive. This includes the possible exterior origin and signed ordinary weights.

The true grade-seven rank relation is \(f_7=7+\delta\) with \(\delta\in\{0,1\}\), and \(\delta=1\) implies \(L_7(\mathbf c)\in F_7\). Section 1 excludes that allocation. If instead \(\delta=0\), the actual \(F_6\) is not invariant, so its unit clock advance gives
\[
                           F_7=K+w\mathcal P_2(C).
\]
All literal mask axes already belong to grade five, and the true head \(w\) can be cleared on them by subtracting a member of \(K\). This is exactly the premise of the [refunded five-debut obstruction](../../lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md). Each literal axis is itself a disjoint single-clock class, whether or not two mask clocks coincide. Its proof permits repeated exterior labels and arbitrary interposed physical mask rows, and uses only these genuine forward pure data through grade seven. The five proper exterior clocks just earned give its contradiction. Thus \(\delta=0\) is excluded as well.

Both non-\(C(2)\) extrema are impossible. No pair-elimination guard, no fixed Gaussian mesh, and no new real-parameter arithmetic certificate is needed.

## Replay

The mathematical proof above accounts for all degree and chronological restrictions. The compact replay pins the inherited results and checks the degree/dimension budgets and the Legendre endpoint using exact arithmetic; its two modes do not constitute a native Lean formalization.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
