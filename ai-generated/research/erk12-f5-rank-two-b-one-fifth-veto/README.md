# No fourth honest clock in the regular quadratic rank-two slice \(b=1/5\)

This is an exact exclusion of the **entire fixed first-clock slice** \(b=1/5\) of the regular quadratic rank-two F5 Jacobi sheet, not a theorem about variable \(b\), a resonant cofactor, another topology, or arbitrary nineteen-stage methods. Use the necessary augmented transfer and fourth-clock polynomial gate from the corresponding rank-two packets. Regular here means the quadratic cofactor \(R\) has no common factor with \((1-T)k_5(T)P_{11}(T)\). The forced scalar relation \(\lambda_i(1-T_i)k_5(T_i)P'_{11}(T_i)=\varepsilon R(T_i)^2\) excludes an honest Jacobi root automatically.

## Exact early elimination, without a possibly singular third-row solve

Normalize \(C_i=-Q'(a)L_i\), and put \(\alpha'=-\alpha/Q'(a)\), \(\beta'=(K(a)-\beta)/Q'(a)\) for the affine-over-\(T\) primitive relation \(U/L=\beta+\alpha/T\). The grade-four \(Q'\) and forced rank-one \((TQ)'\) equations give
\[
 C_b=Q(b),\qquad w_{xb}=(b-x)Q(x)/Q(b),\qquad
 C_x=Q(x)+Q'(b)w_{xb}.
\]
Write \(r(T)=\beta'+\alpha'/T\). The first two actual honest rows give \(r(b)=-JK(b)/C_b\) and \(r(x)=(w_{xb}K(b)-JK(x))/C_x\). Here \(C_x\ne0\): a zero away from the forbidden endpoints would require a Jacobi honest clock by \(RL=A_*Kk_5\), impossible on the regular sheet. The same holds for \(C_y\).

The normalized quadratic \(\widetilde R=R/(-Q'(a)A_*)\) is specified by
\[
      \widetilde R(0)=6\alpha',\qquad
      \widetilde R(b)=K(b)k_5(b)/C_b,\qquad
      \widetilde R(x)=K(x)k_5(x)/C_x .
\]
In all subsequent identities substitute the direct \(C_y=K(y)k_5(y)/\widetilde R(y)\). In particular do **not** divide by the determinant of the literal third-row moment system. Eliminating its two earlier honest entries by the degree-two polynomial with roots \(b,x\) gives
\[
 K(y)k_5(y)\,[b-A-Br(y)]
  =\widetilde R(y)[(y-A)Q(y)+BJK(y)],
 \qquad
 A=(5(b+x)-3)/4,\quad B=(5(b+x)-3)/2-5bx .
\]
This is valid also if the pivot \(b-A-Br(y)\) is zero.

As the other early gate use \(g=T^2(T-1)(T-b)(T-x)\), whose augmented inputs vanish at \(b,x\). The ordinary three-row transfer requires its corrected integrated output to be in \(\operatorname{span}\{L,TL\}\) at \(b,x,y\). Explicitly, if \(P_3\) is the monic polynomial on \(b,x,y\), this gives
\[
        \sum_{t=b,x,y}\frac{Jg(t)}{C_t P_3'(t)}
                 +\frac{6\alpha'}{P_3(0)}Jg(0)=0 .
\]
Again use the direct \(C_y\) expression. The replay checks the exact denominator-cleared numerators of these two equations at \(b=1/5\). It drops only the factors for forbidden honest collisions \(y=0,1,x,b\) in the second equation, not a third-row determinant.

The exact resultant in \(y\) has rational factors in \(x\) of degrees \(1,2,8,10\). The degree-one factor is \(x-1\), forbidden. The exact gcd in \(y\) modulo either the degree-two or degree-eight irreducible factor is linear, and substituting its root into \(k_5(y)\) gives zero in the respective quotient field. These would put an honest clock at a Jacobi root, excluded by the regular scalar shape. The remaining degree-ten irreducible factor has **exactly six real simple roots**, isolated by rational Sturm intervals. In its degree-ten quotient the gcd in \(y\) is again linear, so each real \(x\) gives only one corresponding \(y\). This is an exhaustive finite dispatcher, not a multistart search.

## All six fourth-clock systems fail

For each of the six algebraic pairs the remaining first-three condition fixes \(\eta=1/(2a-1)\) by a linear equation (with nonzero coefficient guarded). The tested polynomial \(g\) has \(g(0)=1,g(b)=6U_b,g(x)=6U_x\) and degree at most three, obtained by interpolating \(g/(T-1)\) at \(0,b,x\). Recover the physical rough data and use the two cubics from the fourth-clock gate. Every associated Sylvester determinant is nonzero by interval evaluation of exact algebraic inputs:

| \(x\) (approximate) | \(y\) (approximate) | Fourth-clock determinant (approximate) |
|---:|---:|---:|
| \(0.05792635\) | \(0.99980542\) | \(-1.48269\cdot 10^9\) |
| \(0.17381188\) | \(0.16817386\) | \(+9.49315\cdot 10^7\) |
| \(0.57361101\) | \(0.98896636\) | \(+1.93805\cdot 10^{19}\) |
| \(0.69237671\) | \(-0.19462960\) | \(-8.22769\cdot 10^3\) |
| \(0.94571660\) | \(0.91554820\) | \(+2.53603\cdot 10^5\) |
| \(0.99957522\) | \(0.06493102\) | \(-3.37342\cdot 10^9\) |

The left two columns and decimals are diagnostic only. The empty fourth-clock solution set follows from the guarded interval determinants and exhaustiveness of the rational dispatcher. The replay `erk12-f5-rank-two-b-one-fifth-veto-20261204.py` uses exact polynomial arithmetic, Sturm refinement and outward intervals, with mpmath 1.3.0 and SymPy 1.14.0. No unrestricted stage-count claim follows.
