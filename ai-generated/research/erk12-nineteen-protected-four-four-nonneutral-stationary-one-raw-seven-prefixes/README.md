# All first-seven tableaux in the one-raw chronology reduce to 372 normalized prefixes

**Theorem.** Continue the [finite first-clock spectrum](../erk12-nineteen-protected-four-four-nonneutral-stationary-one-raw-cubic-spectrum/README.md) for stationary nonneutral protected four/four real ERK12 at width nineteen in the pair normal form. Only one of the two unscored stages at \(a\) precedes the individually honest earlier \(e\)-receiver. Across all twenty chronological root orders \((e,a)\), the **original first seven rows**, including all their coefficients, lie in a list of **372 normalized prefixes, each with at most the single free nonzero scale \(\theta=c_2\)**. These are necessary alternatives, not 372 tableaux of order twelve.

| Location of the sole early \(a\)-raw | Fixed root choices and real parameters | Ordered normalized prefixes |
| --- | --- | ---: |
| Exactly one of 6,7 | 126 real roots across 20 squarefree octics, one uniquely reconstructed other clock | 252 |
| Later than 7 | 50 roots of the preceding derivative cubics admit a real pair of distinct canonical clocks | 100 |
| Physical 3 (\(t=c_3=a\)) | One explicit normalized amplitude per fixed root pair; ten of the twenty pairs admit two real canonical clocks | 20 |

In every case physical 4 is the spare raw and physical 5 is canonical. Actual equalities of the earlier honest receiver have been used in obtaining the list, but there is no assertion that every listed prefix extends to that receiver. Normalize the cubic \(P\) to the monic \(p\) for fixed arithmetic; put \(m=w_3/\operatorname{lc}(P)\). In the first two rows \(m=p(t)\); this must **not** be assumed in the last.

## The two cases with \(t\ne a\)

Use the quadratics \(f=h_0+h_1S+h_2S^2\), \(g=g_0+g_1S+g_2S^2\), common-root eliminant \(D_{11}\), and derivative cubic from [the preceding proof](../erk12-nineteen-protected-four-four-nonneutral-stationary-one-raw-cubic-spectrum/README.md). If exactly one of 6,7 is the \(a\)-raw, the normalized clock \(S\) of the *other*, canonical row is unique:
\[
      S=n/d,\qquad n=h_0g_2-h_2g_0,\qquad d=h_2g_1-h_1g_2 .
\]
Indeed the two quadratics imply this relation and the checker verifies \(\gcd(D_{11},d h_2)=1\) separately for all twenty cases. Requiring \(tS\ne a\) removes the cubic \(\gcd(D_{11},tn-ad)\): a canonical row at \(a\) is impossible. The remaining degree-eight polynomial is squarefree; on every root \(n/d\) satisfies both quadratics exactly and is not \(0,1,2,a/t\). Because this reconstruction is rational in \(t\), each real octic root gives only a real canonical-clock candidate, with the two possible orders of the pair \((a/t,S)\). The signed remainder calculation counts 126 real octic roots in all.

If 6 and 7 are both canonical, the other two roots of the previous harmonic cubic after dividing by \(S-1\) must be distinct and real. They satisfy exactly \(f(S)=0\). Across the three real roots of the derivative cubic \(B(t)\) in each orientation, the checker verifies coprimality of \(B\) with the leading coefficient, discriminant \(\Delta=h_1^2-4h_0h_2\), and the evaluations forbidding \(0,1,2,a/t\) (the constant \(h_0=-p(0)\) is nonzero). It counts the positive discriminants by
\[
 \#\{B(t)=0:\Delta(t)>0\}=
 \frac{3+\operatorname{Ind}_{\mathbb R}(B'\Delta/B)}2 .
\]
At a simple real root the local index is the sign of \(\Delta\); all signs come from exact field arithmetic and certified real interval evaluation. Fifty of the sixty derivative-cubic roots admit a positive discriminant, hence at most 100 ordered pairs. These two cases are disjoint by the preceding coprimality test.

## Physical 3 is itself the \(a\)-raw: the missing third root is fixed

Here \(t=a\), the spare clock is \(\sigma=2a\), and 6,7 are both canonical, with distinct normalized clocks \(S,Z\). The earlier census only gave \(m\ne0,p(a)\); the full fifth-grade calibration fixes \(m\). Continue to use \(I_i=\int_0^e x^i p(x)\,dx\), \(i=1,2\), \(V=w/w_3,\ W=(A/a)((c/a-1)V)\), and the genuine quadratic \(q\) with \(U_W=W-Vq(c/a)\in\langle d,u_*\rangle\). The formulas at both 4 and 5 are unchanged, but the step \(q(1)=0\) is no longer valid: at 3, \(V_3=1,W_3=0\), and \((U_W)_3=-q(1)\). The same two true earlier-receiver moments as in the preceding proof now give
\[
 \begin{split}
 q(2)&=-[4m+p(2a)]/[3p(2a)],\\
 q(1)&=2[p(a)-m](I_2-aI_1)/
                 [3p(2a)(I_2-2aI_1)] .
 \end{split}                                                 \tag{1}
\]
The spare raw may initially be either 4 or 5: the ratio of its \(U_W\)-read to \(p(2a)-w_k/\operatorname{lc}(P)\) is still \(-4/[3p(2a)]\). All fixed denominators in (1) are checked at every orientation.

Put
\[
 H(X)=p(aX)-mX^2(2-X),\quad
 E(X)=3(2-X)q(X)-(X-1)(3X-7),\quad L(X)=(X-S)(X-Z).
\]
The actual harmonic and fifth-grade formulas at 6,7 show \(L\mid H,E\). We know \(H(0),H(1),H(2)\ne0\), \(E(1)=3q(1), E(2)=1,\ E'(2)=-3q(2)-2\). Since \(E/L\) is affine, its derivative at 2 equals its difference between 2 and 1. Consequently
\[
        (-3q(2)-3)-L'(2)/L(2)+3q(1)L(2)/L(1)=0.            \tag{2}
\]
Define the two fixed numbers
\[
     K_0=-2-a p'(2a)/p(2a),\qquad
     K_1=2(I_2-aI_1)/(I_2-2aI_1).
\]
If \(H\) has degree at most two, its two distinct roots and nonzero constant imply that \(H\) is proportional to \(L\). Equation (2) then gives \(K_0+K_1=0\): substitute \(H'(2)=a p'(2a)+4m,\ H(2)=p(2a), H(1)=p(a)-m\) in (1)–(2). The checker rules this out at every orientation. Thus \(H=\gamma(X-b)L\) with a finite third root \(b\), not prematurely assumed distinct or real. The same substitution, now using \(L'/L=H'/H-1/(X-b)\), gives
\[
   K_0(2-b)+1+K_1(1-b)=0,\qquad
   b=\frac{2K_0+1+K_1}{K_0+K_1},\qquad
   m=\frac{p(ab)}{b^2(2-b)} .                              \tag{3}
\]
The unknown \(m\) cancels from the first equation. The checker verifies \(b\notin\{0,1,2\}\), \(m\ne0,p(a),-a^3\), \(p(2a)+4m\ne0\), and that \(H/(X-b)\) has two simple roots distinct from \(b,0,1,2\). In particular stage 4, of amplitude \(-4w_3\), cannot be canonical; stage 5 is. The discriminant of the remaining quadratic is positive at ten of the twenty ordered \((e,a)\); otherwise the branch is impossible over the reals. This proves the last row of the table.

## Recovering all the coefficients

For each counted choice, let \(S=c_6/t,\ Z=c_7/t\) be its ordered pair and \(k=p(2t)/m\). Then \((V_3,V_4,V_5,V_6,V_7)=(1,-4,k,S^2(2-S),Z^2(2-Z))\), with \(k+4\ne0\). In every case \(t\ne0,\ \theta=c_2\ne0,\ w_3=-\theta t^2/4\); hence the actual cubic scale is fixed as well. The actual [first-six](../erk12-nineteen-nonneutral-four-three-first-six/README.md) and [distinct seventh-row](../erk12-nineteen-nonneutral-four-three-seventh-row/README.md) formulas then specify, not merely count, the entire padded rows:
\[
 \begin{gathered}
 A_{21}=\theta,\qquad A_{i2}=t^2 V_i/(2\theta)\quad(3\le i\le7),\\
 A_{i3}=t(4-2V_i)/3,\quad A_{i4}=t(4+V_i)/12\quad (i=4,5),\\
 A_{i3}=t x_i^2(x_i-1)/3,\quad
 A_{i4}+A_{i5}=t x_i^2(x_i-1)/12,\quad
 A_{i5}=t x_i^2(x_i-1)(x_i-2)/(k+4)\quad(i=6,7),\\
 x_i=c_i/t,\qquad A_{76}=0 .
 \end{gathered}
\]
Row 3 has no additional nonfirst entry; all first-column remainders follow from the fixed clocks and row sums. The displayed \(A_{44}=0\) means the zero diagonal, not an extra tap. Thus only \(\theta\) remains free at this prefix level. The rest of a tableau is not reconstructed by this packet.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
