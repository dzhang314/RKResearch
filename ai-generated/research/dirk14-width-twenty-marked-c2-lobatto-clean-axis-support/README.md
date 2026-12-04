# The marked full-eleven C(2) case has at least fifteen terminal-zero live rows

**Necessary conditions.** Use the actual real ordinary lower triangular 20-stage order-14 window \((e_6,e_7,e_{11})=(12,14,20)\) with \(\mathbf e_s\in E_7\). Its terminal-zero signed space \(M_7^0=(\operatorname{Ann}E_6)\cap\{v_s=0\}\) has at least fifteen nonterminal physical rows in its union of supports. If equality holds, the four clean rows (the other nonterminal coordinates) consist of two actual zero-weight pure axes and two weighted lifted axes, one at the physical first clock zero and one at a proper interior Lobatto clock. This needs no hypothesis on the reverse invariant core or on the original numerical scalar pools. The fixed weights and cardinal profiles for individual weighted clean lifts below are local consequences, not a claim that all the original pools lie on this grid.

We use the [marked full-eleven ingress](../dirk14-width-twenty-marked-c2-core-coupling-lobatto/README.md): original \(C(2)\) gives the literal first zero row, original \(D_1=D_2=0\) gives \(c_s=1,A\mathbf e_s=0\), and the actual \(E_7\) terminal mark makes \(F_6,F_7\) terminal-zero. The terminal axis is not in \(E_6\). The true invariant pure cap is two. Let \(D=L_7'/56\) be the positive-endpoint normalization of the degree-six shifted Jacobi polynomial for \(x(1-x)\,dx\), and write the true grade-seven terminal profile as \(\mathbf e_s=xD(c)+f_s\) where \(xD(c)\) means the coordinatewise evaluation of \(xD(x)\) at \(c\). The scalar lift is the fixed \(xD\) by the marked weighted scalar tests, irrespective of the original scalar pools.

## 1. Genuine lifted axes and their exact scalar profiles

Remove the terminal coordinate only by linear projection. Its projected grade-six space has annihilator exactly \(M_7^0\) with the terminal coordinate omitted. Thus on every clean nonterminal index \(i\) there is a unique actual lift
\[
                         v_i=\mathbf e_i+\gamma_i\mathbf e_s\in E_6 .
\]
Write its scalar profile \(H_i\in\mathcal P_6\). The original pure weighted tests against \(b(1-c)q(c)\), for \(q\in\mathcal P_6\), give exactly
\[
             \int_0^1 (1-x) H_i(x)q(x)\,dx
                      =b_i(1-c_i)q(c_i).
\]
The terminal contribution to the discrete left functional vanishes because \(c_s=1\). This formula uses order fourteen at its grade-thirteen limit. If \(b_i=0\), the positive scalar Gram implies \(H_i=0\), so the lift is pure and its terminal coefficient \(\gamma_i=0\) because \(F_6\) vanishes there. Such an axis is a genuine invariant pure direction.

For \(b_i\ne0\), actual pairings of \(v_i\) with both \(bF_6\) and \(bF_7\) show that those pure values vanish at row \(i\): the terminal evaluations already vanish and the total grades are paid. Evaluating the grade-seven terminal lift at that coordinate forces \(xD(c_i)=0\), so \(c_i\) cannot be one, and is either zero or one of the six interior Lobatto roots. Its own scalar profile is normalized by \(H_i(c_i)=1\). At the true first row all pure values vanish and \(H_i(0)=\mathbf1_{i=1}\), so zero is possible only at index 1. Different weighted clean rows have different clocks, since each other's scalar profiles vanish at the other clean weighted row.

For an interior Lobatto root \(a=c_i\), the unique scalar candidate is
\[
                  H_i(x)=\frac{xD(x)}{(x-a)aD'(a)},qquad
                  \gamma_i=H_i(1).
\]
Indeed this polynomial vanishes at the other five interior nodes and at zero, and equals one at \(a\). The fixed Lobatto quadrature is exact up to degree thirteen (divide by \(x(1-x)D\)); hence its scalar functional with weight \((1-x)q\) evaluates this polynomial exactly as the Lobatto weight at \(a\) times \((1-a)q(a)\), for all \(q\) through degree six. Thus the positive Gram and normalization yield the formula, and \(b_i\) itself is the positive fixed Lobatto weight at \(a\). At the initial origin the same reasoning gives \(H_i=D,\gamma_i=1\), and the positive Lobatto endpoint weight. These are exact Riesz profiles of the individual lifts, not substituted global quadrature assumptions.

## 2. Physical chronology permits at most one proper weighted clean lift

For an interior weighted clean row \(j\) its actual lift satisfies \(Av_j=A\mathbf e_j\), since the original terminal column is zero. At another interior weighted clean row \(i\) physically earlier, this entry is zero by triangularity, whereas its genuine grade-seven scalar profile is \(JH_j(c_i)\) and the pure value at the earlier row is zero. This would make the primitive at one proper Lobatto root of the other's function \(xD(x)/(x-c_j)\) vanish. The fixed 30-role gate below shows each such primitive nonzero.

Thus there are at most two weighted clean rows (the initial origin and at most one proper). There are at most two unweighted clean rows by the invariant pure cap on their actual axes. Consequently at most four nonterminal coordinates are clean, as required. If exactly four, both possibilities saturate and the claimed clean allocation follows.

## Replay

The two exact paths check every distinct ordered pair of the six fixed algebraic roots. At split primes 1237 and 1493 the leading coefficient and primitive denominators are units, all roots distinct, and the symmetric whole products are respectively 263 and 969. No arbitrary real tableau parameter is reduced modulo a prime. The proof uses the stated actual low grades, not a whole-tableau Lean-native theorem. The unrestricted interval stays \(20\) to \(21\).
