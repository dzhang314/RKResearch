# Constant nonzero F, eight clocks: quartic split and five-singleton restriction on repeated fibres

Assume a strict ten-stage SDIRK method over any characteristic-zero field, ordinary order at least eight, exactly eight distinct clock labels, and all literal quadratic defects nonzero. Use the [eight-clock decomposition](../sdirk-eight-all-dirty-eight-clock-rank/README.md). This packet assumes the coefficient \(F\) in \(V=L_3-g(D_3+Fg)\) is **constant and nonzero**. It excludes six consecutive S labels at either end, and additionally excludes five consecutive S at either end if the quartic \(Q=B L_3-FL_4\) has a repeated root. It does not exclude the whole constant-\(F\) chart.

Set \(f=F/B\ne0,\ x=t/m,\ s=mf\ne0\). The normalized quartic is \(q_s=\ell_3-s\ell_4\), with monic centered \(\ell_3=x^3-3x/5\), \(\ell_4=x^4-6x^2/7+3/35\). The two actual D labels are two different roots of this quartic, possibly one of them repeated as a quartic root. The remaining normalized quadratic factor \(N\) need not split over the coefficient field and may have a repeated root. In the original centered coordinate \(t\), with \(D(t)\) monic on the actual two D labels,
\[
       L_3-f L_4=D N,\qquad D_3-f A_2=D M .
\]
Then \(N\) is quadratic and \(M\) is affine with nonzero slope; \(M,N\) are coprime. A D can have canceled grouped \(b g\), and we do not divide by \(M\) or \(N\) at a D. The [uniform trace row on paid coefficients](../sdirk-eight-all-dirty-uniform-trace/README.md) has the same scope including repeated quartics.

## Basic exact restrictions and a one-parameter split frame

A centered root \(0\) is never a root of \(q_s\). No opposite pair \(x,-x\) can both be roots: \(\ell_3\) is odd and \(\ell_4\) even, so the two equalities would force a common root of the consecutive Legendre polynomials. Therefore both physical endpoints cannot be D, since their centered clocks are \(1-m,m-1\). At least one endpoint is S, and \(m\ne1\) since coincident physical endpoint clocks would form a D at zero. These restrictions do not use ordering.

A convenient normalized root-free split frame writes the monic quartic \(\ell_4-\eta\ell_3\), \(\eta=1/s\ne0\), as
\((x^2-bx+p)(x^2-cx+r)\), with the first factor the two D roots. Vieta gives
\[
 b+c=\eta,\quad p+r+bc=-6/7,\quad
 b(r+3/5)+c(p+3/5)=0,\quad pr=3/35 .
\]
Neither factor has opposite roots, so \(b,c\ne0\) and \(p,r\ne0\). The cases \(p=-3/5\) or \(r=-3/5\) force the corresponding sum \(b=0\) or \(c=0\) by the displayed linear equation and \(pr=3/35\); these are impossible. Thus
\[
 r=\frac{3}{35p},\quad c=-b\,\frac{r+3/5}{p+3/5},
 \quad b^2=(6/7+p+r)\frac{p+3/5}{r+3/5}.
\]
The already nonzero \(\eta\) also requires \(p\ne r\). This parametrization includes a repeated \(N\) root and includes a repeated quartic root shared by \(D,N\). Only the actual D quadratic itself has nonzero discriminant, \(b^2-4p\ne0\).

## The true six- or five-S causal test

In the original centered coordinate put \(S=L_4 M^2-A_2 M N-BN^2\), of exact degree six with the six distinct S roots. The actual sparse grade-three vector
\[
             \mathbf e=M(\mathbf t)\odot\mathbf g-N(\mathbf t)
\]
vanishes there. By the [actual ordinary primitive congruence](../clock-localized-tail/tied-stage-floor/EXACT-PREFIX-DIAGONAL-RECONSTRUCTION.md), for a quadratic \(p_2\) and scalar \(\alpha\),
\[
 A\mathbf e=-(J N)(\mathbf t)+\mathbf g
                          \odot\big(p_2(\mathbf t)+\alpha\mathbf g\big),
 \qquad (J N)(t)=\int_{-m}^t N(z)\,dz .
\]
The first literal S rows before a D all have \(A\mathbf e=0\) by lower triangularity. With \(g=N/M\) on S, their clocks are roots of
\[
       P_5=M^2 JN-MN p_2-\alpha N^2,\qquad \deg P_5\le5.
\]
This polynomial is not identically zero: evaluation at the root of \(M\) forces \(\alpha=0\) if it vanishes identically, and then \(N\mid JN\) by coprimality. If \(N\) has distinct roots, each would have to be a double root of the cubic \(JN\), since \((JN)'=N\). If \(N\) has a double root \(\rho\), that divisibility requires \(JN\) be proportional to \((t-\rho)^3\), and \(JN(-m)=0\) yields \(\rho=-m\). A repeated quartic root there is impossible: the normalized Wronskian at \(-1\) is nonzero. Consequently six initial S are impossible.

For five initial S, the nonzero \(P_5\) has exact degree five and those five roots. Thus \(S=k(t-s_6)P_5\) for the actual remaining singleton \(s_6\), \(k\ne0\). Reducing modulo \(N\) and canceling the unit \(M^2\) gives the **affine primitive congruence**
\[
             L_4=k(t-s_6) JN \pmod N .
\]
This comparison remains valid in the nonreduced quadratic quotient. It forces \(JN\) invertible there by coprimality of \(N,L_4\); in the normalized variable it determines \(s_6/m\) from the root of the affine remainder of \(\ell_4/Jn\) modulo the monic unused quadratic \(n\), with \(Jn(x)=\int_{-1}^x n(y)\,dy\). All nonzero scaling factors are absorbed into \(k\).

The last three actual labels must then contain the two D and this remaining S: literal distinctness holds by the [end-prefix ledger](../sdirk-eight-all-dirty-eight-clock-fzero-two-d/END-COUNT-LEDGER.md), and at most one S is available there. If their D coordinates divided by \(m\) are \(x_1,x_2\), the opposite true phase therefore requires \(s_6/m\) be one of
\[
 (x_1+x_2)/2,\quad 2x_1-x_2,\quad 2x_2-x_1,\quad
 (x_1+x_2+2)/4,\quad 4x_1-x_2-2,\quad 4x_2-x_1-2 .
\]
The first three are the arithmetic roles. The last three are the star roles in the original centered chart, since after reflection the last two normalized star readings satisfy \(x_{\rm second}+x_{\rm third}=4x_{\rm first}-2\). This follows from the actual phase, not row permutation. Reversing the direction by the genuine weighted mirror replaces \(q_s(x)\) by \(-q_s(-x)\), up to the harmless normalization, and preserves the assumptions. Thus the same test holds for a suffix.

## Repeated quartic: complete exact comparison

The normalized monic Wronskian is
\[
 W=x^6-33x^4/35+9x^2/35+9/175.
\]
The replay checks that \(W\) is squarefree and coprime to \(\ell_3,\ell_4,\ell'_4,x,x\pm1\). The critical resultant \(\operatorname{Res}_x(W,\ell_3-s\ell_4)\) and the quartic discriminant are nonzero scalar multiples of the squarefree polynomial
\(20480s^6+26880s^4+49392s^2+84035\).
Hence a quartic with any repeated root has exactly one double root \(z\), a root of \(W\), and two distinct other roots: the linear critical-value factors are simple and the critical Wronskian root itself is simple. In an ordered field the discriminant polynomial is strictly positive, but the repeated case is not discarded over general fields.

The two simple-root sum and product are
\[
              S_1=\ell_4(z)/\ell_3(z)-2z,\qquad
              S_2=3/(35z^2)
\]
by the monic quartic coefficients. All shown divisors are units in the quotient by \(W\).

* **Double quartic root not D.** The unused \(n\) has double root \(z\). Evaluate the affine primitive congruence and its derivative there. Since \(Jn'(z)=n(z)=0\), it forces \(s_6/m=z-\ell_4(z)/\ell'_4(z)\). Compare with the six literal possibilities above; in the nonsymmetric roles take the product over both orders of the two simple D roots. For role \(a x_1+b x_2+c\) and target \(y\), the product is \((y-c)^2-(a+b)S_1(y-c)+abS_1^2+(a-b)^2S_2\). Each of the four exact reductions (symmetric roles counted once) has unit gcd with \(W\).
* **Double quartic root is D.** The other D is a root \(w\) of \(w^2-S_1 w+S_2\); the remaining simple root is \(r=S_1-w\). The unused \(n\) has roots \(z,r\), so its two primitive equations give
  \(\ell_4(z)Jn(r)(r-y)-\ell_4(r)Jn(z)(z-y)=0\), \(y=s_6/m\).
  This comparison uses no division by either primitive value. Compute its norm in the exact quadratic algebra in \(w\) over \(\mathbb Q[z]/(W)\): for a linear representative \(C_0+C_1w\) the norm is \(C_0^2+C_0C_1S_1+C_1^2 S_2\). A zero under any field specialization forces this norm to vanish. For each of the six physical roles on \(z,w\), its gcd with \(W\) is a unit.

Thus there is no five-S initial or terminal run in either repeated-quartic case. The roles and exact algebra arguments encompass all splitting extensions, regardless of whether a repeated root is a literal doubled clock.

Run **python check_repeated_five.py** (SymPy 1.14). This is a characteristic-zero source proof with exact rational arithmetic replay. It makes no finite characteristic assertion, and is not an end-to-end Lean theorem. The squarefree quartic with five leading S satisfies the affine primitive projection but is not excluded here; shorter openings and nonconstant \(F\) remain separate.
