# A single defect clock cannot carry three nonzero defect values

**Theorem.** In the actual original real ordinary lower triangular 20-stage order-fourteen Runge–Kutta cell \((e_6,e_7,e_{11})=(13,14,20)\), suppose the quadratic pure defect \(g=Ac-c^{\odot2}/2\) is supported on only one numerical clock \(a\). Then the physical values of \(g\) on its support take at most two distinct nonzero values. No clearing, fourth-pure-rank or weighted moving hypothesis is imposed; no assertion about the one- or two-value cases is made.

## 1. The sole-clock restriction makes the actual cubic pure space local

The genuine \(g,g^{\odot2},g^{\odot3}\) belong to \(F_2,F_4,F_6\) respectively. They are supported at \(c=a\), so their span is clock-invariant. If there are at least three distinct actual nonzero values of \(g\) on that support, these three vectors are independent: divide a proposed dependence at each of the three values by that nonzero value and apply the real quadratic Vandermonde argument. The [forward invariant cap](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) gives \(\dim U_f\le3\) in the original \((13,14)\) rank window, so these three vectors form all of \(U_f\). In particular all of \(U_f\) vanishes at every row with \(g=0\).

With the now earned invariant rank three, that same one-exit theorem gives the direct moving bands \(F_6=U_f\oplus w\mathcal P_2(C)\) and \(F_7=U_f\oplus w\mathcal P_3(C)\). If a genuine \(f\in F_3\) had a nonzero moving numerator \(P\) of degree \(r\le2\) in the former band, the vector \(C^{3-r}f\) would still be in \(F_6\) by actual grade advance. Its quotient would have numerator \(x^{3-r}P(x)\) of degree three, impossible by the injectivity of the true one-exit band in \(F_7/U_f\). Thus \(F_3\subset U_f\), and in particular \(Ag\) is literally zero outside the actual defect support. This did not invoke any multi-clock mask theorem or its indicators.

## 2. The first exterior row contradicts that local cubic

We have an actual exterior row: the original final weight is nonzero by the [real width-nineteen exclusion](../dirk14-width-nineteen-original-complete-audit/README.md), and \(bg=0\) because \(E_{11}\) is full by [the original quadratic ingress](../dirk14-width-twenty-unmarked-full-eleven-quadratic-support-three/README.md). That ingress also gives \(a=c_1=a_{11}\ne0\) and \(g_1=a^2/2\): if the original first row were zero, every true positive-grade weight there would vanish and so would the pure \(L_7(c)\), contrary to \(L_7(0)\ne0\). No ordering of the numerical clocks is assumed.

Take the very first exterior physical row \(i\), with clock \(z\), and write \(T=\sum_{j<i}a_{ij}\). All preceding physical rows have clock \(a\), hence on each of them \(Ac=a^2\) by its row sum, and \(g=a^2/2\). More generally all such rows have the same actual Butcher weight for each individual rooted tree: at grade \(m\) it is \(a^m\). This is induction from the constant one at grade zero, unary application of \(A\) with those identical preceding inputs and row sum \(a\), and addition of grades for a rooted sum.

At the exterior pivot, \(Ag=0\) by §1, and \(g_i=0\) by the definition of exterior. Therefore
\[
                       0=(Ag)_i=T\,a^2/2 ,
\]
so \(T=0\). The literal row sum gives \(a_{ii}=z\). Consequently \((Ac)_i=T a+a_{ii}z=z^2\). But \(g_i=0\) requires \((Ac)_i=z^2/2\); thus \(z=0\) (in particular the pivot could not have had \(z=a\)). Its diagonal is zero. Every true positive-grade Butcher weight then vanishes at this pivot: any unary application there receives one common value on the entire earlier prefix and the taps sum to zero; rooted sums preserve vanishing for any positive grade. The scalar profile at zero of each positive-grade rooted weight is likewise zero, since these profiles are homogeneous positive powers. The grade-zero weight is the constant one both actually and in the scalar model. Thus every genuine pure grade-seven vector must be zero there, including \(L_7(c)\). This contradicts \(L_7(0)\ne0\).

The contradiction excludes all sole-clock cases with at least three nonzero defect values, even where the set of values was not independently bounded in size. More generally the first exterior-row argument itself shows that, for any number of nonzero defect values on a single clock, the genuine \(Ag\) cannot be supported entirely on the defect support. Hence \(g,Ag\) are independent and form \(F_3\) in this rank window; no subsequent stage lower bound is inferred from that fact alone.

## Replay

The same hashed verifier is reused. Two elementary exact paths check the Vandermonde factor, moving degree cap, and literal operator identities. The mathematical scope follows from the original rank and chronology argument above.
