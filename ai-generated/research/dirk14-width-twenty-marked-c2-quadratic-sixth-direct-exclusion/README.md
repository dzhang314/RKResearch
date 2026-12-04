# Two sixth proper reads exclude the remaining quadratic marked mesh

**Scope.** There is no real width-20 order-14 \(C(2)\) lower triangular tableau with \(c_s=1,\ b_s\ne0,\ e_6=13,\ e_7=15,\ e_{11}=19\), live numerical \(q\)-pools, and no nonterminal weighted clean row. The earlier [affine-\(D\) sixth stop](../dirk14-width-twenty-marked-c2-affine-D-sixth-direct-exclusion/README.md) already excludes a repeated dirty zero in this situation and also excludes a sole clean origin; this packet handles the remaining quadratic numerator without a repeated dirty zero. It does not exclude other ordinary rank flags at width twenty.

In this remaining no-clean chart the [mark and rank dispatch](../dirk14-width-twenty-marked-c2-live-fifth-rank-dispatch/README.md) gives the true bands \(F_6=K+\mathbf w\mathcal P_1\), \(F_7=K+\mathbf w\mathcal P_2\) on the four literal masks and the fixed product \(wR=tD(t)\) on the dirties, with \(\deg R\le2\), \(D=L_7'/56\). Equal-clock dirty copies have unequal heads. The [completed fourth-head and diagonal analysis](../dirk14-width-twenty-marked-c2-dead-fourth-direct-exclusion/README.md) and the [uninterrupted fifth flag](../dirk14-width-twenty-marked-c2-uninterrupted-fifth-live-clock-flag/README.md) pay five distinct proper dirty clocks, their nonzero heads, and an explicit fifth at clock one. There are at least thirteen dirty numerical labels, so the sixth proper debut exists. We first rule out any extra retained row before it, then use two independent sixth comparisons.

## 1. Fixed numerator, one Jacobi parameter, and the true heads

For one of \(\sigma=-7,-6,-5,-4,-3\), the actual hull of the first four proper clocks is
\[
                U=P_4+\alpha P_3 ,
\]
where \(P_3,P_4\) are the monic orthogonal polynomials for \(t(1-t)^{-\sigma-1}\,dt\) on \([0,1]\). Let \(V=(t-1)U\), the monic first-five hull. The true first-four head values are proportional to \(t_iP_3(t_i)\): their normalized quadrature weights \(\mu_i\) are proportional to \(t_i/(w_iU'(t_i))\) and integrate this positive Jacobi density through degree six. The polynomial \(P_3(t)U(t)/(t-t_i)\) has degree six; its integral is the positive squared norm of \(P_3\), and its quadrature value is \(\mu_iP_3(t_i)U'(t_i)\). This gives the common scaling.

Use that scaling so \(w_i=t_iP_3(t_i)\) through the first four. Since \(wR=tD\), the same actual quadratic denominator must be
\begin{equation}
                    R\coloneqq\operatorname{rem}_U(D/P_3) .
\end{equation}
The quotient inversion is valid on the four nonzero live heads. The fifth head is \(1/R(1)\), since \(D(1)=1\), so \(R(1)\ne0\). Also \(U(1)\ne0\) by distinctness. Thus the matching scalar polynomial of degree at most five with zero origin value is
\begin{equation}
                 W\coloneqq tP_3(t)
                       +\frac{1/R(1)-P_3(1)}{U(1)}\,tU(t).
\end{equation}

## 2. A proper repeat cannot intervene before the sixth

There is no extra dirty zero in this chart, since the literal origin is dirty and the zero clock does not repeat. If the first extra retained row between the fifth and sixth proper debuts copies a proper dirty clock \(r\), that clock has already occurred among the first five. The unequal true heads and the product \(wR=tD\) give \(D(r)=0\); hence \(r\ne1\), and \(U(r)=0\).

Let \(f=tV\), of degree six, and clear its actual mask coordinates. This input vanishes through the first five proper nodes and at the extra copy, as well as at the literal origin, so its principal image also vanishes there. The band \(F_7\) then gives \(Jf=wQ_f\) at both copies with the same quadratic \(Q_f\), forcing \(Jf(r)=0\) by their unequal heads. However \(P_3(r)U(t)=P_3(r)P_4(t)-P_4(r)P_3(t)\), with \(P_3(r)\ne0\) at the first live head. In each of the five \(\sigma\) cases the exact polynomial
\[
        \left. J\!\left(t(t-1)
               \big(P_3(r)P_4(t)-P_4(r)P_3(t)\big)\right)\right|_{t=r}
\]
is coprime to \(D(r)\). Thus it cannot vanish, contradicting the extra copy. This test does not require a census of repeats later in the tableau. It pays the uninterrupted actual sixth proper debut.

## 3. The sixth diagonal and two head marks yield incompatible equations

Let \(T\) be the principal array on the retained origin and the proper dirty nodes through the sixth, excluding the actual masks. Put \(S=tD\), let \(y\) be the sixth proper clock, and let \(\delta\) be its actual diagonal. The profiles \(f,W,tW\) have degrees at most six. Their true scalar primitive discrepancies belong to \(w\mathcal P_2\) by the grade-six refund of the masks. Both \(\mathbf w,C\mathbf w\) are in \(F_6\) with the masks cleared, so their images also have quadratic head multipliers. The surviving multipliers in the following comparisons are
\[
              Q_f=\operatorname{rem}_V(Jf/W),\qquad
              Q_W=\operatorname{rem}_V(JW/W),\qquad
              Q_{tW}=\operatorname{rem}_V(J(tW)/W).
\]
The polynomial \(W\) is invertible in the monic quotient because it matches the live heads on all five proper nodes. The first-five comparisons pay these remainders: \(f\) is zero through the fifth, and the head inputs agree with \(W,tW\) through the fifth and at the literal origin.

At the sixth these true original comparisons give
\[
 \begin{aligned}
 Jf(y)-w_yQ_f(y)&=\delta f(y),\\
 w_yQ_W(y)-JW(y)&=\delta(w_y-W(y)),\\
 w_yQ_{tW}(y)-J(tW)(y)&=\delta y(w_y-W(y)).
 \end{aligned}
\]
The last two use actual differences only at the receiving row. Eliminate the actual diagonal using first the scalar and first marked equations, and then the two marked equations. The product \(w_yR(y)=S(y)\) lets us clear \(w_y\) **without division at the sixth**; the two polynomial equations there are
\[
 \begin{aligned}
 \mathcal A&= fR(SQ_W-RJW)-(RJf-SQ_f)(S-RW)=0,\\
 \mathcal B&= RJ^2W-S(tQ_W-Q_{tW})=0 .
 \end{aligned}
\]
The first polynomial is exactly divisible by \(f^2=t^2V^2\), and the second by \(f\), by their defining remainders and zero-at-origin factors. Their quotient assignments are exact, and all the divided factors are nonzero at the distinct proper sixth.

Independently divide the two quotients by their known factors \((t-1)^{k_A},(t-1)^{k_B}\) from the following table. These factors also cannot vanish at the sixth. The resulting polynomial degrees and exact Sylvester resultants, in the order \(\mathcal A,\mathcal B\), are:
\[
\begin{array}{c|c|c|l}
\sigma &(k_A,k_B)&\text{degrees}&\text{resultant}\\\hline
-7&(2,2)&(2,1)&52270200125/[3919104(21\alpha+2)^2]\\
-6&(2,2)&(2,1)&301558846875/[153664(91\alpha+10)^2]\\
-5&(2,2)&(2,1)&69590503125/[134456(39\alpha+5)^2]\\
-4&(1,1)&(3,2)&-2296486603125/[686(33\alpha+5)^3]\\
-3&(0,1)&(4,2)&304839807129/[64(11\alpha+2)^4]
\end{array}
\]
In each row the displayed linear factor is a nonzero constant times \(R(1)\), so the result is nonzero.

The coefficient identities specialize at every actual pencil. In detail, the inverse of \(P_3\) modulo \(U=P_4+\alpha P_3\) can be obtained from the fixed Bezout relation of \(P_3,P_4\), so introduces no moving pole. The construction of \(W\) divides only by \(R(1),U(1)\ne0\), and its inverse in the five-node quotient is regular at the actual pencil because the multiplication matrix is invertible there. Dividing by the monic hull factors preserves regular specialization. The displayed rational resultant is the determinant of the generic-degree Sylvester matrix, so a nonzero evaluation still excludes a common root even if one specialized degree drops. Thus no sixth proper clock can exist, a contradiction.

## Replay

Fast mode uses Jacobi Gram systems, exact polynomial gcd for the repeated-clock primitive and subresultants for the full symbolic \(\alpha\)-pencil. Direct mode uses Rodrigues differentiation, nonzero fixed-place checks at two split primes for the repeated-clock primitive, and the actual Sylvester determinant matrices over \(\mathbb Q(\alpha)\). This excludes the remaining marked no-clean \(C(2)\) case, not the whole order-14 width-20 problem or a standalone Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
