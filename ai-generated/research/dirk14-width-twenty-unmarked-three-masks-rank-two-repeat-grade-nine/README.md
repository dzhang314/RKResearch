# Two rank-two repeat pairs agree through grade nine and have a reflected clock-doubling constraint

**Scope.** In the real actual order-14 width-twenty cell \((e_6,e_7,e_{11})=(13,14,20)\), take the cleared three-mask \(f_4=4\) case with nonzero moving coupling and invariant signed rank \(k=2\); assume the exterior terminal clock is a singleton. The [physical rank-two chronology](../dirk14-width-twenty-unmarked-three-masks-rank-two-two-reflected-repeats/README.md) gives two genuine equal-clock and equal-head pairs at the first two distinct reflected weighted proper clocks. Their differences in fact annihilate \(E_9\), so actual rooted stage profiles agree through grade nine on both pairs. The true operator sends their invariant core out by exactly one moving direction, along the genuine quotient of \((I-C)bw\), with kernel the line of \(D_3\).

If the first pair is completed before the second distinct reflected weighted proper clock, its ordinary weights are opposite and the actual linear numerator \(T\) vanishes at its clock. If the second pair is also completed before the third distinct reflected weighted proper clock, the second reflected clock is exactly twice the first. In particular both clocks then cannot be actual denominator poles. These are conditional restrictions, not a full stage bound or an assumption that chronological and numerical order agree.

## 1. Genuine repeat differences lie in \(M_4\)

Let \(u_0,u_1\) be the sum-zero covectors on the two actual physical pairs at distinct clocks. They span \(U_r\). We know \(D_3\in M_3\subset U_r\), and its component on \(u_0\) is nonzero at its first reflected weighted proper row. If both components are nonzero, \(D_3,CD_3\) are independent and span \(U_r\) inside \(M_4\). If only the first component is nonzero, the genuine \(D_2,D_3\) elimination at the second proper row gives a nonzero \(ND_3\) there. It lies in \(U_r\) because the actual terminal is a singleton and the moving part of \(M_4\) is along \(bw\) with nonzero terminal entry. Thus \(D_3,ND_3\) span \(U_r\) in this case. Hence \(U_r\subset M_4=\operatorname{Ann}E_9\), proving the true profile equality through grade nine on both pairs.

The terminal-singleton rank bound gives \(\dim M_3=1\), so that its true line is \(D_3\). Also \(N U_r\subset M_5\), and its terminal entry is always zero. Since the only moving directions of \(M_5\) are in the genuine plane of \(bw,Cbw\), their zero-terminal restriction is the quotient line of \((I-C)bw\). The image modulo \(U_r\) cannot be zero (else the true causal quotient by \(U_r\) erases \(D_3\) while retaining \(D_2=0,Yb\ne0\)). Its kernel contains \(D_3\) by the known \(ND_3\in U_r\), hence the kernel is exactly that line. Also \(D_4\in M_4\) is zero at the actual terminal row, so \(D_4\) is local as well.

## 2. The first two completed chronological pairs

Use reversed physical order and actual \(Y=I-C\); write \(y_0\ne y_1\) for the first two distinct nonzero reflected clocks with nonzero ordinary weight. There is also a third distinct such label: the positive definite ordinary scalar Gram \(\int_0^1 yq(y)^2\,dy\) on \(\deg q\le2\) cannot have support on only two distinct proper weighted labels.

If both first-pair rows lie before the first occurrence of weighted proper \(y_1\) in reverse, exact \(D_2=0\) says each of their actual \(D_3\) entries is \(b_i y_0^3/6\). Their local sum is zero, so their ordinary weights cancel. The moving coupling \(bw\equiv\eta T(c)\pmod{U_r}\) has nonzero effective \(\eta\)-pool on this actual equal-head class. At an off-pole group this is the ordinary barycentric pool; at a regular simple pole both shifted head values are nonzero and their weighted shifted first moment vanishes with nonzero total, so each class pool is nonzero. At a varying multiple pole the total is zero but its actual first head moment is nonzero, again giving two nonzero class pools. The sum of \(bw\) on the first pair is zero, hence \(T(1-y_0)=0\).

If the second pair is completed before the third distinct weighted proper label, all weighted proper inputs to each second-pair row have clock \(y_0\) or \(y_1\). Write \(S_j\) for its actual weighted read of \(Y^j b\) under \(N\), including its own diagonal. Therefore \(S_3=(y_0+y_1)S_2-y_0y_1S_1\). The exact \(D_2=0\), the actual definitions of \(D_3,D_4\), and the physical clock \(y_1\) give
\[
                 (D_4)_i=(y_0+y_1)(D_3)_i+
                                     b_i y_1^3(y_1-2y_0)/12 .
\]
Both \(D_3,D_4\) annihilate the sum on the second pair because both are genuinely local in \(U_r\). Its ordinary weight pool is therefore zero or \(y_1=2y_0\). If its weight pool were zero, the same nonzero head-pool conclusion would give \(T(1-y_1)=0\), contradicting \(T\ne0,\deg T\le1\) and \(T(1-y_0)=0\) at the distinct first clock. Thus the exact clock doubling holds.

If the two clocks are both actual denominator poles, their original clocks are roots of \(L_7\), and by the shifted Legendre symmetry \(L_7(1-y)=-L_7(y)\) the reflected clocks are roots too. The fixed polynomials \(L_7(x)\) and \(L_7(2x)\) are coprime (checked below with nonzero leading coefficients and exact Sylvester determinant), so that subcase is impossible. This last implication does not require any numerical order hypothesis on the two roots.

## Replay

Separate exact paths check the original moment recurrence and the fixed Gaussian no-doubling determinant at two primes. The genuine repeat ranks and nonzero head pools come from the pinned prior scope. Neither repeat pair is removed in this theorem.
