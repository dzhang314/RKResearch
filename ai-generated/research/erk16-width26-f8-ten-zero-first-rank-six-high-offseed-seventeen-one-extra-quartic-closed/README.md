# Three right moments close the extra-only visible quartic

This closes the [sole quartic residue of an actual nonuniform sixth extra](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-one-extra/README.md). In that original real width-26, order-sixteen, high-label seventeen-site offseed chart, the fifth seed trace is \(J\mathbb R[X]_{\le1}\) for monic quartic \(J\). The base lift is ordinary invisible but the actual extra is visible and seed-independent at a nonzero nonunit \(\xi\). The six living offseed clocks are distinct, their hull \(H\) gives degree-eight \(G=JH/[X(X-1)]\) orthogonal through degree five for weight \(X(1-X)\), and \(\xi\) precedes the first other nonzero living offseed clock.

Let \(b\) be the last actual living nonunit offseed clock. The established chronology gives \(b\ne\xi\). On seed the ordinary fit of the invisible \(J\) is \(b_iJ(c_i)=d_iP_J(c_i)\) with \(\deg P_J\le2\). The three right inputs \(X^j(1-X)J\), \(j=0,1,2\), have ordinary degree at most seven and signed seed partner degree at most five. The genuine degree-seven reflected discrepancies and \(ND_6\) lie in \(T_7\), whose only live offseed support is at \(\xi\) by the actual nonuniform seed trace and visible fit. Therefore both errors vanish at \(b\). All later living offseed input is at unit and masked. This earns three reflected primitive moments
\[
                     \int_b^1 X^j(1-X)J(X)\,dX=0
                                   \qquad(0\le j\le2).
\]
No assumption on earlier clean rows is needed after this point.

Set \(y=1-b\ne0\). Under \(X=1-yT\), the three exact tests make the monic quartic \(J(1-yT)/y^4\) orthogonal to degrees zero through two for weight \(T\) on \([0,1]\), regardless of the sign of \(y\). The unique one-parameter family is
\[
            Q_t(T)=T^4+tT^3-\frac{12t+15}{7}T^2
                        +\frac{6t+10}{7}T-\frac{4t}{35}-\frac3{14}.
\]

If \(J(0)\ne0\), the literal origin is live offseed and supplies the zero factor removed from \(H\). This is the first physical stage, not \(b\). Hence \(G\) contains the factors \(J(X)(X-b)\), while its remaining factor is monic cubic. Apply the six hull moments to its four coefficients to form a \(6\times4\) matrix over \(\mathbb Q[b,t]\). The exact replay computes the fifteen reduced minors (dividing only by powers of \(b-1\)), all of bidegree \((20,4)\) in \(b,t\). The first minor against the next three in lexicographic row order gives exact resultants in \(t\) of degree 144 in \(b\), with joint gcd the monic associate of \((b-1)^{16}\). A common finite parameter makes these determinants vanish even if a \(t\)-degree drops. This contradicts \(b\ne1\).

If \(J(0)=0\), cancel that factor from \(J\) instead of \(H\); the separate factor \(X-b\) still remains, including when a live nonliteral zero gives \(b=0\). The anchor is an affine equation \(D(b)t+E(b)=0\). The replay verifies \(\gcd(D,E)=1\), which excludes an actual zero pivot. Solve \(t=-E/D\) and build the six-by-five hull moment matrix using \(D\,J(X)/X\cdot(X-b)\) and a prospective monic quartic remainder. Its six normalized maximal minors have degree 35 in \(b\) and rational gcd one, removing only the now nonzero factors \(D,b-1\). This excludes the anchored case.

Together with the earlier dispatch, all surviving \(m=17\) high-label offseed-extra sixth/seventh branches therefore have fifth trace rank one. Consequently \(F_4\) is seed-zero: a nonzero polynomial multiple of \(J\) there would mark into the same fifth line, impossible by degree. If \(f_4=4\) it fills the fifth seed-zero kernel, hence is invariant by its true mark, but its invariant gain two contradicts \(f_5=5\). Hence \(f_4=3,f_3=2,f_2=1\) by the paid lower ranks and strict growth, and \(F_4=F_3+CF_3\) because \(F_3\) cannot be invariant by its gain two. This is a scope restriction in the original high-label offseed seventeen-site chart, not a complete width-26 lower bound.
