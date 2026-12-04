# Exact first-five dirty clock restrictions in the marked fifteen-label DIRK14 chart

**Scope.** In the [marked \(C(2)\) fifteen-label width-20 DIRK14 case](../dirk14-width-twenty-marked-c2-fifteen-live-mesh/README.md), first take the actual fifth-rank-four alternative \(F_5=K\) for the four literal ghost axes. Let \(a,b,c,d,e\) be the first five distinct nonzero dirty clocks in actual forward order. The actual fourth and fifth dirty diagonals are zero. The first three clocks determine the nonconstant head data projectively, the fourth obeys a quadratic (with one explicit normalized exceptional triple), and the fifth has at most three choices after the first four. A separate final cut also forces at least one of these two zero diagonals when the original fifth rank is three. These are necessary prefix restrictions, not an assertion that a stage pair can be removed or that the width-20 chart is empty.

The true scalar mesh proof pays fifteen distinct dirty labels, \(S=xL_7'\), and a rational head \(w_\xi=S(\xi)/R(\xi)\) at dirty coordinates, where \(\deg R\le2\), \(R\) is coprime to \(S\) and nonzero at every actual dirty label. The exact pure spaces are \(F_5=K,\ F_6=K+w\mathcal P_1,\ F_7=K+w\mathcal P_2\). Choose \(w\) zero on \(K\); it is also terminal-zero. The dirty origin is the actual first row, and the first three proper dirty rows have nonzero \(w\) by the [actual grade-seven detector](../dirk14-width-twenty-marked-c2-fifteen-live-mesh/README.md#3-two-restrictions-on-actual-forward-chronology).

## 1. The principal dirty array proves two literal zero diagonals

Let \(T\) denote the principal lower triangular array on the fifteen dirty rows in original physical order. No ordinary RK order for \(T\) is asserted. For scalar polynomials \(g\) of degree at most five, the true \(Ag(c)-(Jg)(c)\) outside \(K\) belongs to \(w\mathcal P_1\); the contribution from the omitted \(K\)-coordinates is also in \(w\mathcal P_1\) since \(A K\subset F_6\). Thus \(Tg-Jg\) is in that same affine head space, where scalar polynomials stand for their actual dirty evaluations. For \(g\) of degree at most six it lies in \(w\mathcal P_2\). Also \(T w,T(Cw)\in w\mathcal P_2\), since these inputs are both genuine grade six and vanish on the omitted ghost axes. It follows directly by expansion that
\[
                       (CT-TC-T^2)g\in w\mathcal P_2
                             \qquad(\deg g\le5).
\]
Indeed the scalar primitive operators cancel by \(xJ-Jx=J^2\); the error from \(Tg\) can be advanced by \(C\) or by \(T\) within the asserted quadratic bound, and the scalar inputs \(xg,Jg\) are of degree at most six.

Use \(g=x(x-a)(x-b)(x-c)\) for the fourth proper dirty row \(d\), or \(g=x(x-a)(x-b)(x-c)(x-d)\) for the fifth \(e\). The input is literally zero before the selected row. Hence the commutator is zero at the first three proper dirty clocks, so its entire quadratic multiplier is zero by their distinct clocks and nonzero head values. At the selected actual pivot its causal value is \(-T_{ii}^2 g(c_i)\) with \(g(c_i)\ne0\). This forces its actual diagonal to vanish, which is also the original diagonal in \(A\). No diagonal hypothesis was used in the original full tableau.

## 2. The fourth clock has a quadratic restriction

Let \(p(x)=x(x-a)(x-b)(x-c)\), and write \(I=Jp,\ I_1=J[xp]\). On the first three proper dirty clocks the actual \(T\)-images of these two inputs vanish through the third, so there are affine polynomials \(\ell_0,\ell_1\) with
\(I(\xi)=w_\xi\ell_0(\xi),\ I_1(\xi)=w_\xi\ell_1(\xi)\) there. The two primitive columns have rank two: a combination in their kernel gives a degree-at-most-six primitive with four double roots. Consequently the three reciprocal head values \(1/w_\xi\) satisfy two independent homogeneous equations, obtained by applying the degree-one interpolation annihilator to \(I/w\) and \(I_1/w\). Thus the quadratic denominator \(R\) is projectively fixed by \(a,b,c\) (since \(R(\xi)=S(\xi)/w_\xi\) at these three distinct clocks).

The same affine equations apply at the fourth row because its actual diagonal was just proved zero, even though the two inputs need not vanish at its own clock. In particular the four columns \(I,xI,I_1,xI_1\) on \(a,b,c,d\) are each \(w\) times a quadratic and their determinant is zero. With \(s_1=a+b+c,\ s_2=ab+ac+bc,\ s_3=abc\), cancellation of the nonzero distinct-clock factors in that determinant gives
\[
                                      A_2 d^2+A_1 d+A_0=0,
\]
where
\[
\begin{aligned}
 A_2&=s_1s_2^2-9s_1^2s_3+18s_2s_3,\\
 A_1&=18s_1^3s_3-3s_1^2s_2^2-69s_1s_2s_3+10s_2^3+108s_3^2,\\
 A_0&=3s_3(-s_1^2s_2-6s_1s_3+5s_2^2).
\end{aligned}
\]
The exact determinant identity checked here is
\[
 \det[I,xI,I_1,xI_1]_{a,b,c,x}
 =-\frac{a^3b^3c^3(a-b)(a-c)(b-c)x^2(x-a)(x-b)(x-c)}{129600}
                                  (A_2x^2+A_1x+A_0).
\]
It is polynomial in all four clocks; no hypothesis on the fourth head value is used.

If \(s_1=0\) and \(A_0=0\), then \(s_2=0\) and \(A_1=108s_3^2\ne0\). Otherwise set \(U=s_2/s_1^2,\ V=s_3/s_1^3\). If \(A_0=0\) then \(V=(5U^2-U)/6\); \(A_2=0\) reduces to \(U(3U-1)(10U-3)=0\). The root \(U=0\) would give \(s_3=0\), while \(U=1/3\) gives the repeated normalized triple \((1/3,1/3,1/3)\). At \(U=3/10,V=1/40\) also \(A_1=0\), and the normalized clocks are the three distinct roots of \((2x-1)(20x^2-10x+1)/40\). Thus the only allowed identically zero quadratic occurs for
\[
                  \{a,b,c\}/s_1=\left\{
                            \tfrac12,\tfrac{5-\sqrt5}{20},\tfrac{5+\sqrt5}{20}
                                        \right\}.
\]
Outside that exception the fourth dirty clock has at most two real choices.

## 3. The fifth clock is drawn from at most three further roots

Since the fifth proper dirty diagonal is zero, the actual \(T\)-image of \(p(x)(x-d)\) vanishes through that debut, including the fifth row. This scalar input has degree five, so its primitive is \(w\) times an affine polynomial on all five proper dirty clocks. The affine multiplier is already fixed from the first three as \(\ell_1-d\ell_0\). Consequently
\[
             R(x) J[p(x)(x-d)] - S(x)(\ell_1(x)-d\ell_0(x))
\]
vanishes at the origin and the first four proper dirty clocks, and also at the genuine fifth. Its degree is at most eight. It is not identically zero: otherwise \(S\mid J[p(x)(x-d)]\) by \(\gcd(S,R)=1\), impossible since \(S\) has degree seven and the nonzero primitive degree six. Thus there are at most three remaining roots for the actual fifth clock, even in the exceptional first-triple case once \(d\) is specified.

## 4. With fifth rank three, at least one of these two dirty diagonals is zero

When \(f_5=3\), \(A K\subset F_7\), so a ghost input can have an additional quadratic head coefficient on the outside. Let \(\lambda\) be the linear functional on \(K\) which reads that coefficient. It is well-defined since \(w\) is nonzero at the first three distinct proper dirty clocks. Set \(L(g)=\lambda(g(c)|_K)\) for scalar polynomials \(g\). On \(L(g)=0,\ \deg g\le5\), the \(AK\) contribution is again affine, thus the true \(Tg-Jg\) is in \(w\mathcal P_1\). There is no restriction on \(L(xg)\) or \(L(Jg)\) needed: those degree-at-most-six inputs have their unrestricted errors in \(w\mathcal P_2\). Both \(Tw,T(Cw)\) still belong to \(w\mathcal P_2\). Therefore the exact commutator bound \((CT-TC-T^2)g\in w\mathcal P_2\) holds on this one-cut domain.

Take a nonzero \(g=x(x-a)(x-b)(x-c)q(x)\) with \(\deg q\le1\) and \(L(g)=0\), which exists by the one linear constraint. If \(g(d)\ne0\), its first nonzero dirty input is the fourth proper row and the same causal proof makes that diagonal zero. Otherwise \(q\) is a nonzero multiple of \(x-d\), so the first nonzero input is the fifth proper row and its diagonal is zero instead. In the full \(F_5=K\) case, \(L\) vanishes and both choices are available, as above. No affine moment bound outside this cut is assumed at fifth rank three, so the quadratic and finite-recursion conclusions of §§2–3 are not transferred to that case.

## Replay

The two modes verify the determinant and exceptional-triple factorization as exact polynomial identities, not numerical evaluations of candidate clocks. The causal block and primitive rank proofs above are mathematical. No new native Lean theorem or stage-floor increase is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
