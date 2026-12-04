# Three reflected quartic moments exclude the no-earlier-unit ninth-rank slice

Use the [seventeenth-site full-kernel, degree-eight residue](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-maximal-hull/README.md): original real width 26, order sixteen, \(f_8=10\), zero first reverse seed, actual \(\dim L_6=6\), at least fifteen quadratic-seed labels on seventeen physical seed sites, an offseed extra, \(f_5=5,f_6=7,f_7=9\), genuine nonuniform sixth trace, and full sixth seed-zero kernel. Then the uniform rank \(v\) is at most three. If \(v=3\), a live unit-clock copy must precede the first proper nonzero live offseed row in physical order. In particular \(v=3\) is impossible for \(\lambda=0\), whose only living unit site is the last physical terminal. No restriction stronger than this is claimed at \(v=2\) or when an earlier unit copy is present.

## 1. The right test has all \(v\) available moments

Use the genuine \(F_7\) seed trace \(J\mathbb R[X]_{\le v}\) of the surviving degree-eight hull \(G=JH/[X(X-1)]\), with \(\deg J=7-v\). The actual terminal-zero \(E_7^\perp\) is seed-supported, contains \(ND_6\), and has no offseed support outside the unit clock after adding the actual extra row. Thus the reflected scalar credits through degree seven vanish offseed. The true \(J\) ordinary seed fit has degree at most \(5-v\) in the invisible and purely offseed cases, or degree at most \(6-v\) after multiplying by \(X-1\) in the visible seed-independent case. Hence on the last physically nonunit living offseed row of clock \(b\), the genuine inputs \(Q=X^j(1-X)J\), \(0\le j\le v-1\), have degree at most seven and weighted seed fits in \(D_6\). Their seed advances vanish there; the only later living input has unit clock and is masked. Therefore
\[
                             \int_b^1 X^j(1-X)J(X)\,dX=0,
                                     \qquad 0\le j\le v-1 .
\]
If \(v\ge4\) then \(\deg J\le v-1\). Test with \(J\) itself and substitute \(X=b+(1-b)T\). The resulting factor is \((1-b)^2\int_0^1(1-T)J(b+(1-b)T)^2\,dT>0\), also when the interval is negatively oriented. Thus \(v\le3\).

## 2. At rank three, two exact endpoint fits

Now \(v=3\), \(J\) is monic quartic, and \(H\) has six distinct original live offseed clocks. Let \(a\) be the first physically proper nonzero live offseed clock and assume no live unit copy precedes its row. Then \(a\ne0,1\). The actual \(X^jJ\), \(1\le j\le3\), are \(F_7\) seed traces of degree at most seven. Their true primitive discrepancies and advances vanish at the original proper row \(a\) by its earned \(F_8\)-zero property. The full silent-axis kernel supplies all silent input subtractions, and any earlier living scalar input is at zero. If a purely offseed unit contrast is present it can be subtracted from the true realization (the contrast is in the full kernel); in the other cases any living offseed pure read is only at the later unit clock. Thus
\[
                             \int_0^a X^j J(X)\,dX=0,
                                    \qquad 1\le j\le3 .
\]
If the literal origin is onseed, \(J(0)=0\) and the mask \(j=0\) is also allowed, because \(J\) itself kills any earlier zero-clock input. Then \(J=XJ_3\), and these four tests for the cubic \(J_3\) give positive weight-\(T\) orthogonality in \(X=aT\), a contradiction. The literal origin cannot be silent offseed by the full axis kernel, so it must be live offseed. In particular \(H\) has factors \(X(X-1)\), and the two actual proper nonunit clocks \(a,b\) are distinct; the literal origin is the first of the distinct live zero reads and \(H\) has four proper nonunit clocks.

Write \(y=1-b\ne0\). The left and right equations say that the monic scaled quartics \(J(aT)/a^4\) and \(J(1-yT)/y^4\), respectively, are both orthogonal to polynomials of degree at most two for weight \(T\) on \([0,1]\). For the right equations, \(X^j=(1-yT)^j\) spans those same test degrees as \(j=0,1,2\). The exact family of such quartics is
\[
 Q_u(T)=T^4+uT^3-\frac{12u+15}{7}T^2
                  +\frac{6u+10}{7}T-\frac{4u}{35}-\frac3{14}.
\]
Indeed the three lower coefficients are the unique solution of three positive Gram equations. Thus
\[
                  a^4 Q_u(X/a)=y^4 Q_t((1-X)/y).
\]
The cubic coefficient gives \(a u+y t+4=0\), so eliminate \(t\) using the genuine \(y\ne0\). The three remaining coefficient equalities are affine polynomials in \(u\), in variables \(a,y\).

## 3. Exact rational elimination and the true hull test

Take the three pairwise resultants in \(u\) of those affine equalities, canceling the factor \(a\ne0\) in each. A common actual \(y\) must annul the pairwise resultants of these resulting polynomials in the projection variable \(y\). Their exact degrees in \(a\) are \(22,16,12\). Their gcd is the monic associate of
\[
 (a-1)^4(10a-7)
 \bigl(480a^6-1680a^5-3220a^4+16324a^3-21168a^2+11662a-2401\bigr).
\]
A common finite root forces the respective Sylvester determinants to vanish even if a specialized leading coefficient vanishes; no degree preservation at that root is assumed. The guard \(a\ne1\) removes the first factor, and the sextic is irreducible over the rationals (verified).

It remains to check the genuine scalar hull moment conditions at both projected field cases. In each of \(\mathbb Q\) with \(a=7/10\) and the exact sextic field with its named root \(a\), the three first projection equations have linear gcd in \(y\). In the first case \(y=7/10\). Recover the actual \(u\) using a nonzero coefficient in an original affine equality; the replay verifies that coefficient in each field. Here \(H=X(X-1)(X-a)(X-b)S(X)\) for a nonzero monic quadratic \(S\), and \(G\) must be orthogonal to degrees through five for weight \(X(1-X)\). The three \(S\) coefficients must therefore lie in the kernel of the actual \(6\times 3\) moment matrix
\[
                     \int_0^1 X^{i+j+1}(1-X)J(X)(X-a)(X-b)\,dX,
                        \qquad 0\le i\le5,\quad 0\le j\le2 .
\]
The exact determinant of its first three rows is nonzero in both fields. This contradicts the nonzero \(S\), and excludes rank three with no earlier unit copy.

These are original physical grade-seven ports, not a formally rearranged chronology. Only rational and exact number-field arithmetic is used in the replay. No unchanged-\(v=2\) claim or unrestricted stage bound is asserted.
