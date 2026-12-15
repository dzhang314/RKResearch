# Affine old pair: exclusion of the second live label 1

Keep the affine-old-pair hypotheses and scope, including nonzero
\(M\mathbf g\), \(g_2\ne0\), no length-three mean kernel,
\(b=2a-1\), both terminal labels outside the old block, and no masks.
The separately checked \(g_b=0\), \(\gamma=0\), old \(C=0\),
vertical, and leading exceptions are understood as excluded.
First live \(w\), second live clock \(1\), is now impossible:
both orientations for the third old label \(j=a,b\) are covered.
This does not exclude the generic second-label choices \(a,b\).

## The two cubics

Use \(S=a^2-4a+2\), \(D=a^3-7a^2+10a-2\) in this proof
(the scalar \(S\) here is not the grouped primitive).
Write
\[
 N_K=2DK,\quad N_C=3SDC,\quad
 \Gamma=3SD^2\gamma=(a-3)(a-2)^2(a-1)^3.
\]
For this second-label choice the affine companion's clock gate
becomes, after multiplication by \(12D(4a^3-24a^2+39a-17)\),
a cubic \(H(a,w)\). Its coefficients in ascending \(w\)
are the exact integer rows \(\mathrm{HC}\) in the source.
They are obtained by substituting the old interpolation of
\(-J(XK)(i)/g_i\) into
\[
 (1-(w+1)C(1))[(C(w)/\gamma) B_X(w)-p_X(w)-w]
               +p_X(1)+1-wC(1).
\]
No clock roots are used to derive these coefficients.

Let \(t=V_w/Q(w)=\gamma/C(w)\). The old-null input whose mean
is \((X-1)V-(w-1)t E Q\) vanishes in both early live slots.
Its model \(f=(X-1)K-(w-1)tQ\) has length at most three;
one primitive is therefore paid through length four.
At the first two zero inputs and the third old label \(j\),
the primitive agrees with the input in those live rows. At
the second row and at row three, the old-row relation for
the primitive yields
\[
 (Jf(j)-(j-1)g_j)R_T(1)-Jf(1)R_T(j)=0 .
\]
Here the common coefficient of the old-null pure line has
been eliminated without dividing by either \(R_T\) evaluation.

Project \(T=E_1/E_0\) as in the affine companion, and
let \(R_i^h=E_0^2R_T(i)\). After clearing the other model
denominator the third gate is the cubic in \(w\)
\[
 F_j=L_jR_1^h-L_1R_j^h,\qquad
 L_i=N_C(w)[J(XN_K)(i)-JN_K(i)-(i-1)N_K(i)]
                         -2(w-1)\Gamma JQ(i).
\]
The clearing factor on the original equation is
\(6 S D^2 C(w) E_0^2\), all guarded. As polynomials in \(a\),
\(L_1\) has degree at most eight and \(L_a,L_b\) degree at
most twelve. The corresponding \(R_i^h\) have bounds four
for \(i=1\) and eight for \(i=a,b\). Thus \(F_j\) has
\(a\)-degree at most sixteen; \(H\) has \(a\)-degree at
most six. The padded cubic/cubic Sylvester determinant
has degree at most \(3(16+6)=66\).

## Exact guard saturation

For \(\rho=a-1\), \(F_j\) is divisible by \(\rho\) as a
polynomial in \(w\): at \(a=1\) the two old evaluations
\(j,1\) coincide. It is also divisible by \(S\).
Indeed in the quotient modulo \(S\) the old defects
at \(a,b\) vanish after clearing \(D\), so
\(N_K(X)=\beta(X-a)(X-b)\) with \(\beta\) a unit there
(evaluate the equality at \(X=1\), where \(N_K(1)=D\)
and \(D\equiv 4(1-a)\)). The polynomial identity
\(JK+cK=\gamma Q\) gives \(N_C(X)N_K(X)=2\Gamma Q(X)\)
modulo \(S\). Therefore \(N_C(w)=2\Gamma(w-1)/\beta\)
there, and \(J(XN_K)-JN_K=\beta JQ\) in that quotient.
These terms cancel in \(L_i\), leaving the factor
\((i-1)N_K(i)\), zero at each old label. Thus \(L_i\equiv0\)
and \(F_j\equiv0\pmod S\).

Write \(\widetilde F=F_j/(\rho S)\). The original
resultant acquires the exact scalar factor \(\rho^3S^3\).
Additional factors come from common roots modulo the
guard polynomials. If \(P(w),Q(w)\) share a root \(\omega\)
in a coefficient quotient ring, the padded Sylvester
determinant is zero there: replace its constant-term
column by the linear combination of columns evaluating
at \(\omega\), whose constant-term coefficient is one.
Thus these are polynomial factor claims, not inferred from
small interval values at those old frames.

Write \(N_C(w)=c_0+c_1w\) and \(\omega=-c_0/c_1\).
At \(a=1,2,3\), \(c_1\) is invertible modulo the
corresponding powers of \(a-i\). The exact integer
coefficient check in the replay verifies that
\(c_1^3 H(a,\omega)\) is divisible by
\(\rho^3(a-2)^2(a-3)^2\).
From the displayed \(L_i\), express
\[
 F_j=N_C(w)U_j-2(w-1)\Gamma W_j,\qquad
 W_j=JQ(j)R_1^h-JQ(1)R_j^h .
\]
Each of \(U_j,W_j\) has factor \(\rho\) by equality of the
evaluations at \(a=1\). Hence \(\widetilde F(\omega)\)
vanishes modulo \(\rho^3\) and \((a-2)^2\) by the powers
of \(\Gamma\). At \(a=3\) there is one additional factor:
\(c_0+c_1=N_C(1)=(a-3)S(4a^2-7a+1)\),
so \(\omega-1\) supplies a second factor \(a-3\).
Finally modulo \(4a^2-7a+1\) both \(H(a,1)\) and
\(F_j(a,1)\) vanish (these are also direct coefficient
checks). The factors removed so far are units in this
last quotient ring. All guard polynomials used as separate
factors are coprime.

The resulting valid divisor of the raw degree-66
resultant is therefore
\[
  (a-1)^6(a-2)^2(a-3)^2S^3(4a^2-7a+1).
\]
Every divided factor is forbidden on this scoped slice
or excluded by the affine exceptional proofs.
The degree-48 quotients are formed by sequential exact
divisions, not one high-degree interval division, to keep
the enclosures narrow.

## Exact closing cuts

The two quotients, for \(j=a,b\), have 24 and 20 covering
boxes in \(a\). The corresponding real \(w\) covers of
\(H\) have 70 and 56 boxes in total; exactly 24 and 20
respectively still enclose a possible zero of \(F_j\).
On all retained boxes, recover \(T,\tau\) by their two
projectors and use the same commutator reconstruction
as the affine companion:
\[
 D_w t R_T(1)/g_1
 +(1-(w+1)C(1))\sum_i\frac{R_T(i)}{Q_i(i)}
       \left[\frac{D_w}{g_i}(k_i^*(w)-tQ_i(w))+N_i\right]=0 .
\]
All necessary divisors and clock distinctness checks separate.
The residual margins are \(>2^{-13}\) and \(>2^{-11}\)
for the two orientations. This proves the stated exclusion.

Run `python3 -B sdirk16-nonsparse-affine-second-one.py` beside
the affine C-zero, affine zero-third, affine, and complementary
providers. This is an exact directed replay of a written
argument, not a Lean proof or a global width exclusion.
