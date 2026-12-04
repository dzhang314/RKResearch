# The both-endpoint moving live grid requires a genuinely quartic ghost model

Use the real 25-stage paired invisible order-sixteen chart left by the [fixed-grid exclusion](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-fixed-grid-exclusion/README.md). Assume the both-endpoint moving alternative: six live true seed sites in three pairs, nine singleton \(G\)-sites carrying the silent pure column \(\mathbf g\), and ten distinct live nonseed labels including the literal endpoints. These exhaust 25. The forward quadratic support \(Q\) is the true seed support; its physical numerical indicators are in \(F_4\). The actual \(\mathbf g\) equals a nonzero polynomial \(R(\mathbf c)\) on \(G\), with \(\deg R\le4\). **Claim:** \(\deg R=4\). This does not close the last quartic case or change the unrestricted bound.

The ten-node nonseed quadrature is exact through degree fifteen (true seed ordinary pools cancel). Its eight proper (nonzero and nonunit) labels have a degree-eight nodal polynomial \(T_8\) orthogonal for \(X(1-X)dX\) through degree five. Write \(L=L_8\) for shifted Legendre degree eight and \(F=L'_8\). The indicated orthogonality space is spanned by \(L,F,XF\): integration by parts and ordinary Legendre orthogonality verify each, and they are independent by the degrees and the distinct roots of \(L\). Thus \(T_8\) is proportional to \(L+(u+vX)F\). The coefficient of \(L\) cannot be zero by the live pure read below.

On the nine nonzero live nonseed sites every \(F_7\)-read is zero, by weighted moments through eight on those distinct labels (true seed pairs agree through \(E_{11}\), and the origin is zero). A pure \(F_8\)-read on those sites is a constant times the barycentric row \(1/(b_i\Pi'_9(c_i))\), where \(\Pi_9\) is their monic nodal polynomial; the \(F_9\)-read is that row times an affine polynomial in the clock. This follows by the leading-coefficient interpolation identity and the actual scalar moment windows through seven and six. The actual terminal pure cardinal reads \(-b_t c_i L'_8(c_i)\) at every proper live site. It is nonzero at some such site because there are eight and \(F\) has degree seven, so every proper live nonseed label has \(F(c_i)\ne0\). On these labels the rank-one ratios are those of \(\beta(x)=xF(x)\). In particular a degree-eight \(T_8\) with all roots proper cannot be an affine multiple of \(F\).

Let \(a,b,c\) be the first three physical proper live nonseed clocks. For a scalar mask \(J\) with factor \(X\), use the actual \(J(C)(R(\mathbf c)-\mathbf g)\), with its \(Q\)-values cleared by their literal indicators. It vanishes on \(G\) and at the origin, and earlier proper live inputs disappear if their clock factors are in \(J\). Thus its strict \(A\)-advance at a stopped receiver is zero. The scalar primitive error and the removed pure corrections advance into \(F_{\deg J+5}\) or earlier. Use \(X,X^2\) at \(a\), and \(X(X-a)\) at \(b\); these give three zero stops by the grade-seven law. The common mask \(X(X-a)(X-b)\) stopped at \(a,b,c\) gives equal primitive ratios to \(\beta\) by grade eight. The common mask with further factor \(X-c\), evaluated at the same three receivers, gives affine ratios by grade nine. All these clocks are distinct and proper, with arbitrary physical order.

The eight-root polynomial \(T_8\) is determined by its roots \(a,b\), since \(F(a)F(b)\ne0\) and \(a\ne b\). A scale-free form is
\[
       (b-a)F(a)F(b)L(X)
        -\big((b-X)L(a)F(b)+(X-a)L(b)F(a)\big)F(X).
 \tag{1}
\]
Its division by \((b-a)(X-a)(X-b)\) is an exact polynomial identity; at an actual pair it is a nonzero polynomial with root \(c\).

## 1. Degree at most two fails

By the two first stops, \(R(aX)\) of degree at most two is a nonzero scalar multiple of \(J_2(X)=10X^2-12X+3\) (weight \(X\,dX\)). This follows by rescaling and positivity on the unit interval, for either sign of \(a\). In particular degree zero or one is impossible. With \(s=b/a\), the second stop gives
\[
          \int_0^s X(X-1)J_2(X)\,dX=s^2(s-1)^2(4s-3)/2=0 .
\]
Thus \(s=3/4\). The next normalized primitive is
\[
 \Phi(w)=\int_0^w X(X-1)(X-3/4)J_2(X)\,dX
      =w^2(200w^4-708w^3+945w^2-570w+135)/120 .
\]
Because \(\Phi(3/4)/\Phi(1)=1053/1024\), the grade-eight comparison at \(a,b\) implies \(256F(3a/4)-351F(a)=0\). The comparison at \(a,c\) is \(\Phi(c/a)\beta(a)=\Phi(1)\beta(c)\). Clear powers of \(a\) and the known factors \(a,c,c-a\). Substituting \(b=3a/4\) into the quotient of (1) and taking its resultant in \(c\) with the cleared comparison gives a polynomial of degree 132 in \(a\). The exact rational computation has gcd one with the degree-seven condition from \(a,b\).

## 2. Degree three fails

The first two stops put \(R(aX)\) in the span of \(J_2\) and \(J_3=35X^3-60X^2+30X-4\). The second stop uses the factor above and
\[
       \int_0^s X(X-1)J_3(X)\,dX=s^2(s-1)^2(5s-2)(7s-6)/6.
\]
The two factors remaining after \(s^2(s-1)^2\) have no common zero, so the actual model is proportional to
\[
                  R_s=3(4s-3)J_3-(5s-2)(7s-6)J_2.
\]
Let \(w=c/a\), \(\Phi(y)=\int_0^y X(X-1)(X-s)R_s(X)\,dX\), and \(\Psi(y)=\int_0^y X(X-1)(X-s)(X-w)R_s(X)\,dX\). Write \(A_0=F(a),\, A_1=sF(as),\, A_2=wF(aw)\), removing the common factor \(a\) in \(\beta\). The actual grade-eight and grade-nine comparisons give
\[
 \begin{split}
 \Phi(s)A_0-\Phi(1)A_1&=0,\\
 \Phi(w)A_0-\Phi(1)A_2&=0,\\
 (s-1)A_0A_1\Psi(w)-(w-1)A_0A_2\Psi(s)+(w-s)A_1A_2\Psi(1)&=0 .
 \end{split}
\]
Their exact polynomial divisions by \(s(s-1)\), \(w(w-1)\), and \(s(s-1)w(w-1)(w-s)\), respectively, remove only nonzero factors at the actual distinct proper labels. Substitute \(b=as,\ X=aw\) in the quotient of (1). Its two resultants in \(w\) with the second and third divided comparisons give necessary equations on \(a,s\). Their respective exact removed factors are \(a^6 F(a)^6\) and \(a^{12}F(a)^6F(as)^6\), all nonzero on the actual pair. Take the two outer resultants in \(s\) against the first divided comparison. The characteristic-zero integer computations have degrees 1002 and 1050, and their exact gcd is a nonzero constant times \(a^{96}F(a)^{30}\) (degree 306). It has no admissible root. This is an exact calculation without modular degree transfer.

Thus the remaining two-parameter moving grid needs \(R\) of degree exactly four. The current proof does not exclude that case.
