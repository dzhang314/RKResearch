# The forward fourth pure space cannot already be invariant in the (13,14) rank window

**Theorem (real, scoped).** In an original ordinary real lower triangular 20-stage Runge–Kutta tableau of order fourteen with true numerical ranks \((e_6,e_7)=(13,14)\), the true fourth pure space \(F_4\) is not clock-invariant. In particular this excludes the \(f_4=3\) branch in which \(F_4\) equals the invariant pure core. It does not exclude \(f_4=3\) in general. The argument has no premise on \(e_{11}\), the output signs, terminal clock, or weighted moving coupling. It gives no new unrestricted stage interval.

Grade is rooted tree size minus one. Use \(F_j\) for the true pure spaces, \(C\) for the physical diagonal clock, and \(U_f\) for the maximal invariant subspace of \(F_6\). The [paid forward band and rank theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) gives \(\dim U_f\le3\), \(f_3=2\), strict pure growth, and \(L_7(\mathbf c)\in F_7\) for the shifted Legendre polynomial. If \(F_4\) is invariant, then \(F_4=U_f\) of dimension three. The same true band theorem now gives
\[
                  F_6=U_f+\mathbf w\mathcal P_2(C),\qquad
                  F_7=U_f+\mathbf w\mathcal P_3(C)
\]
on at least five effective numerical head labels. Any original grade-five numerator in the quotient has degree at most one: otherwise its first advance raises the degree from two to three while still in \(F_6\). Comparing at the effective labels rules this out. Thus \(F_5\subset U_f+\mathbf w\mathcal P_1(C)\); equality is not needed.

## 1. Projected forward quadrature and the two primitive budgets

Causally project \(U_f\) by earliest pivots independently in each numerical clock block. Denote reduction by \(\pi\), zero reinsertion by \(E\), \(Q=I-E\pi\) onto \(U_f\), and let \(A'=\pi AE\), \(X=\pi CE\), \(\mathbf v=\pi\mathbf1\), and \(\mathbf h=\pi\mathbf w\). This is the [causal same-clock projection](../dirk14-width-twenty-rank-nineteen-reverse-core-four-exclusion/README.md#1-a-rank-one-projected-scalar-error-cannot-pass-two-physical-pivots) used on the forward side instead. In particular \(X\pi=\pi C\), \(Q C=C Q\), and \(A'\) is lower triangular: subtracting an earliest pivot uses that coefficient only in later rows of its fibre. This is a linear test, not a smaller tableau.

The scalar functional on retained rows is \(\ell=\mathbf b^{\mathsf T}E\), **not** ordinary summation. For every scalar polynomial \(P\) of degree at most thirteen,
\[
 \ell\bigl(\mathbf v\odot P(X)\bigr)
   =\mathbf b^{\mathsf T}E\pi P(\mathbf c)
   =\mathbf b^{\mathsf T}(I-Q)P(\mathbf c)
   =\int_0^1 P(x)\,dx .
\]
The last equality uses \(QP(\mathbf c)\in U_f\subset F_6\), so its ordinary weighted sum vanishes, and the original scalar order conditions. Thus exact moments precede any projected witness choice. The retained base \(\mathbf v\) need not be all ones nor have a sign restriction.

Write \(JP(x)=\int_0^x P(t)\,dt\). The original scalar discrepancy \(AP(\mathbf c)-(JP)(\mathbf c)\) belongs to \(F_{m+1}\) for \(\deg P\le m\), by the original scalar profile of a unary extension. The projected discrepancy is the projection of this vector minus \(\pi A QP(\mathbf c)\). For \(\deg P\le3\), the first term projects to zero because \(F_4=U_f\), and the correction map has rank at most one: \(AF_3\subset F_4=U_f\) and \(\dim F_3=2\). For \(\deg P\le4\), the original error and the projection correction both lie in the projection of \(F_5\), the latter since \(AU_f=AF_4\subset F_5\). Thus the degree-four error is in \(\mathbf h\mathcal P_1(X)\). These are respectively a rank-one error map on **all scalar cubics** and an affine head budget on **all scalar quartics**.

## 2. Choose the first two base-live proper rows, not the first two clock occurrences

There are at least two nonzero numerical labels where some retained \(v_i\ne0\); otherwise the exact projected quadrature of \(x^2(x-a)^2\) would be zero for the only possible such label \(a\), while its integral is strictly positive. Choose the first two distinct nonzero **base-live** labels \(a,b\) and their first \(v_i\ne0\) rows, in retained physical order. Rows with \(v_i=0\) do not supply a base-live witness, even if they have nonzero head, and \(\ell_i\ne0\) is not required at a witness. Before the second witness the only base-live labels can be \(0,a\), and at that witness the new value \(b\) occurs.

If no base-live origin precedes the second witness, the unanchored subspace \((x-a)(x-b)\mathcal P_1\) of cubics has zero numerical input on the whole prefix through the second witness. Its two-dimensional space has a nonzero member in the rank-one projected error kernel. Both primitive values would then vanish, contradicting the exact determinant \(a^2b^2(a-b)^3/24\).

Otherwise let \(o\) be a retained base-live origin before that witness. Project the true identity \(L_7(\mathbf c)=\mathbf u+\mathbf w S(\mathbf c)\) with \(\mathbf u\in U_f\). Exact clock commutation gives \(L_7(0)v_o=h_o S(0)\); since \(L_7(0)\ne0\) and \(v_o\ne0\), \(h_o\ne0\). Now the two-dimensional anchored space \(x(x-a)(x-b)\mathcal P_1\) has vanishing numerical input throughout the same prefix, including all origin rows. At row \(o\) the primitive output is zero by causality, and \(JP(0)=0\) too. The affine head multiplier of every projected error on this entire space therefore has a zero at zero. Its error range is contained in the one-dimensional line \(\mathbb R X\mathbf h\). A nonzero member of its kernel would again have \(JP(a)=JP(b)=0\). The exact anchored determinant is \(a^3b^3(a-b)^3/120\), nonzero without any numerical order or sign constraint on \(a,b\). This closes the case.

## Replay

Both exact modes replay the anchored and unanchored integration determinants, and independently check that the inherited scalar functional is the weighted retained functional, with a causal projection and signed original weights. This is a written scoped proof with exact algebraic replay, not a whole-tableau Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
