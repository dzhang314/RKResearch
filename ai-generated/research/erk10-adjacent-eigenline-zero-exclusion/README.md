# The adjacent eigenline terminal multiplier cannot be zero

In the [adjacent two-invisible eigenline chart](../erk10-adjacent-eigenline-dual/README.md) over the reals, or any characteristic-zero field, the terminal relation \(H(c)=\alpha s+Q(c)p\) on nonterminal live stages **cannot have \(Q=0\)**. Here \(H=XL,\ L=42X^4-84X^3+56X^2-14X+1\). This closes exactly the last quartet left by the [previous zero-multiplier reduction](../erk10-adjacent-eigenline-three-site/README.md), not an arbitrary fourteen-stage tableau. No positivity is needed.

## 1. Two physical three-site tests

**Forward or abstract affine bank.** In the [three-point identity](../erk10-adjacent-eigenline-three-site/README.md#1-three-active-nonzero-clocks-with-no-rational-profile-hypothesis), the three numerical abscissae \(x,y,t\) are distinct and nonzero, but **only one of the three actual \(r_i\) need be nonzero**. Indeed \(M_j=\sum r_i x_i^j/D'_3(x_i)\) need not have full-support masses: \(V=0\) would still give zero positive moments through three, killing all three masses by the nonzero-node Vandermonde matrix. Likewise the backwards recurrence and the exit at \(S=5\) only require not *all* masses zero. The cubic hull vanishes at every node regardless of zero individual mass. Thus the exact identity for \(t(x^2-4xy+y^2)+xy(x+y)\) and the proved no-three-distinct-\(L\)-roots conclusion hold with this weaker amplitude premise. If all \(r_i\) vanish they give no such conclusion.

**Nested grade-two/grade-three bank.** Suppose on the same three distinct nonzero sites the affine-error upper bank instead uses only pure input \(1\) and power inputs \(r,Xr,X^2r\), while the same strict matrix has a lower bank with no pure input, powers \(r,Xr\) and constant errors. The \(j\)-th power output in both cases is \(X^{j+1}r/(j+2)\) modulo its allowed error. Then there cannot be three such sites unless **all \(r_i=0\)**. Again use the literal three-node masses \(M_j\), and let \(z=x_2,\ t=x_3\). The upper three-site functional, killing affine errors and the incoming zeroth moment, gives the constant \(V_3\ne0\) and
\[
 (j+2-S)M_{j+1}=(j+2)tM_j,\quad 0\le j\le2,\quad S=1/V_3 .
\]
The proof that the constant is nonzero is the same three-site Vandermonde test. In particular \(M_3\ne0\) by backwards solution at \(t\ne0\). The lower two-site functional kills constants and its single incoming weight has parameter \(w=V_2\). Its moments are \(N_j=M_{j+1}-tM_j=SM_{j+1}/(j+2)\) through \(j=2\); the middle equality is the exact two-point relation \(D_3=(X-t)D_2\). Its equations are \(((j+2)w-1)N_{j+1}=(j+2)w zN_j\) for \(j=0,1\). The [nested elimination identity](../../lean/RKCert/ReviewedNative/ERK10AdjacentEigenlineNested.lean) therefore gives
\[
 [((j+2)w-1)t-(j+3-S)wz]M_{j+2}=0 \quad(j=0,1).
\]
The lower equation at \(j=1\), after substituting \(N\), would kill \(M_3\) if \(w=0\). Thus the bracket has nonzero slope \(w(t-z)\); it vanishes at \(j=1\) and hence is nonzero at \(j=0\). This gives \(M_2=0\), then \(M_1=M_0=0\) at nonzero \(t\), contradicting three-site Vandermonde. This argument needs no rational profile or numerical root polynomial.

## 2. Each end of the genuine quartet needs two distinct eigenclock readings

The sole remaining \(Q=0\) chart has \(\alpha=0\), exactly four nonterminal rows of the interior Lobatto clock \(\theta\), with local rank \(\operatorname{rank}(1,s,p)|_\theta=3\). Write \(A,B,C\) for the three other interior labels. Each has exactly two rows, both \(p\)-active with unequal values, and old 1 is the only zero-clock row. The earlier cardinal taps imply every pair interval among \(A,B,C\) overlaps each other interval. Hence the order of these six positions is **three first occurrences, then three second occurrences**, independently permuted.

On \(N=\{1,4,\ldots,13\}\), \(E_7\) contains \(\mathcal P_{\le7}+sK+p\mathcal P_{\le3}\). Its clock polynomials give all five label functions. Its \(p\)-terms add four independent local variations (one per interior label), since \(p\) is nonuniform also at \(\theta\); \(s\) adds another by local rank three. This fills the ten-dimensional restriction. The paid row \(bs\) kills it, the two ghosts and the terminal, so \(V_1=Kbs\). The actual reduced reverse quadratic is proportional to \(s\), and physical 13 is a carrier. The true \(W_2\) is \(\langle s,v\rangle,\ v=A^\vee s\), and \(v_{13}=0\) by the reverse entrance. It is not clock-invariant: the old \(E_6\) contains all five block indicators, plus \(p\) on each local restriction and \(s\) on \(\theta\). A localized annihilator must be zero at the origin and all three unequal pairs; the quartet, with rank-three restriction, has only one such direction. All the annihilators vanish at 14. Invariance would therefore leave at most a line rather than two dimensions. It follows that \(W_3=\langle s,v,Cv\rangle\). Since \(p\in W_3\),
\[
                     p=\lambda s+T(c)v,\qquad \deg T\le1 .
\]
The factor \(T\) is nonzero at all three other labels since \(p_i\ne0\) there; \(v_i\ne0\) there as well. At \(\theta\), \(T(\theta)\ne0\) by the rank-three premise. Thus comparisons of local pairs \((s,p)\) and \((s,v)\) are equivalent there (an invertible linear change of two coordinates).

Consider the **early** interval ending at the third newly seen non-\(\theta\) label, and the **late** interval in reverse order ending at the third newly seen non-\(\theta\) label. Their interiors are disjoint since all three first occurrences precede all three second occurrences. In the early interval at least one \(s\)-carrier occurs (one of old 4,5 by the actual entrance cut). If all its \(\theta\)-rows had identical coordinates \((s,p)\), their common \(s\) would be nonzero. A shift of \(p\) and correction of each ghost-cleared \(X^k\) by \(\theta^k s/s_i\) erase those rows at grade four. On the three noncarriers the true old outputs have affine errors times \(p\). The first test of §1 then rejects the three distinct \(L\)-roots. There must be **two distinct** early \(\theta\)-readings, not just two occurrences.

In reverse, if all \(\theta\)-readings up to the third other label were identical, they would have \(s=s_{13}\ne0,\ v=v_{13}=0\). Correct \(Y^k\) to \(Y^k-Y_{13}^k s/s_{13}\) (\(Y=1-C\)); the genuine grade-two reverse quadratic \(s\) erases all those rows and true \(v\) already vanishes there. On the three noncarriers the actual affine bank for \(v,Y,Y^2,Y^3\) is priced by \(W_3=\langle s,v,Cv\rangle\); the lower constant bank for \(Y,Y^2\) is priced by \(W_2=\langle s,v\rangle\). The true polynomial primitive errors for input \(Y^k\) lie in \(W_k\) by old integration by parts; advancing the correction uses \(A^\vee s=v\), and \(A^\vee v\in W_3\). Thus these are exactly the nested tests of §1 on division by the nonzero \(v_i\), not full reverse order. The three reflected clocks \(1-A,1-B,1-C\) are distinct and nonzero, with \(r_i=Y_i/v_i\ne0\), impossible. There must likewise be **two distinct** late \(\theta\)-readings. The quartet is exhausted: exactly two early and two late, with the two early readings different.

## 3. Subtract the first carrier's actual output row, not just its input

Let \(z\) be the last of \(A,B,C\) to occur for the first time. The grade-four cardinal \(K_z\) is supported on its two \(z\)-rows and the later terminal, and its true grade-five advance on the \(\theta\)-fibre is
\[
        (AK_z)_i=(JR_z)(\theta)+\lambda_z s_i+T_z(\theta)p_i,
        \qquad R_z=H/(X-z).
\]
It vanishes on both early \(\theta\)-rows, by causality. The constant \((JR_z)(\theta)\ne0\) by the exact Lobatto cardinal norm in the preceding packet. Thus their two distinct pairs \((s_i,p_i)\) lie on the same affine line **not through zero** and are linearly independent. This rank-two assertion does not follow from distinctness alone.

Take \(j\) to be the earliest actual nonzero \(s\), one of the early two rows (it may be 5 after a prior noncarrier, or after an \(s\)-dormant \(\theta\) at 4). Write \(l_i=s_i/s_j\) and \(P=p-(p_j/s_j)s\). At the *other* early \(\theta\)-row \(P_i\ne0\) by the two-reading independence, including if \(s_i=0\). At every off-\(\theta\) row \(P_i=p_i\). True grade-four inputs \(P\) and the four ghost-cleared \(X^k-\theta^k l\), \(1\le k\le4\), vanish at the old origin, both ghosts, and \(j\). Their models are \(0,X,\ldots,X^4\). For the common actual middle matrix change rows numerically by
\[
                         A'_{ih}=A_{ih}-l_i A_{jh}.
\]
This is **strict**: when \(i<j\), \(l_i=0\); when \(i\ge j\), a nonzero entry in row \(j\) has \(h<j\le i\). Row \(j\) may now be dropped too since all inputs vanish there. This operation is on the restricted linear bank only.

For any of the five true inputs with model \(m\), its original advance is \(Jm(c_i)+\eta s_i+P_i E(c_i)\), with \(\deg E\le1\). This is the actual \(F_5\); the numerical shift of \(p\) did not change that room. Since \(P_j=0\), the new advance is **exactly**
\[
                          Jm(c_i)-l_i Jm(\theta)+P_i E(c_i).            \tag{3}
\]
No division by \(1-l_i\), or increase in the error degree, occurs. Divide rows by \(P_i\) and conjugate the remaining strict matrix by the same nonzero amplitudes. On noncarriers let \(r_i=c_i/P_i\); at the other early \(\theta\)-row let \(r_i=(1-l_i)\theta/P_i\), possibly zero. The corrected inputs divided by \(P_i\) are precisely \(1,r,Xr,X^2r,X^3r\) at these sites, because any site with \(l_i\ne0\) has \(c_i=\theta\). For polynomial input \(X^k\), (3) divided by \(P_i\) is \(c_i^k r_i/(k+1)+E(c_i)\); for pure input \(P\) it is affine. Thus the correct \(h=3\) bank has survived at the remaining early \(\theta\) as well as the ordinary rows.

Up to, but not including, the first \(z\), the first three retained rows are precisely this other \(\theta\)-row and the first occurrences of the first two non-\(\theta\) labels, in whichever order they occur. These are three distinct nonzero \(L\)-roots with at least two \(r_i\ne0\). Section 1 excludes them. This completes the identically-zero terminal multiplier case.

The [stock Lean receipt](../../lean/RKCert/ReviewedNative/ERK10AdjacentEigenlineShift.lean) checks preservation of the strict index inequality, exact cancellation of the localized output error, and the same-clock power identity over commutative rings on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The characteristic-zero three-site norm and nested eliminant are the separately verified linked packets; the full numerical flag and tableau proof here is mathematical.
