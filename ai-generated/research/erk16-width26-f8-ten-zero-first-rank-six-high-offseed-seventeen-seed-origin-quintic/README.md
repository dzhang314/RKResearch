# The literal seed-origin quintic also needs an earlier unit

Use the original real order-sixteen width-26 chart with \(f_8=10\), zero first reverse seed, original \(\dim L_6=6\), at least fifteen numerical quadratic-seed labels on exactly seventeen physical seed stages, an offseed component in \(E_8^\perp\), and \(f_5=5,f_6=7,f_7=9\). In the [degree-eight residue](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-maximal-hull/README.md), assume the genuine nonuniform sixth trace has a full seed-zero kernel and uniform sixth rank two. If the literal origin is onseed and there is no earlier live unit copy before the first live proper nonzero offseed stage, this slice is impossible.

Let \(a\) be the first physically proper nonzero live offseed clock and \(b\) the last physically nonunit live offseed clock. The original hull \(H\) has five distinct live offseed clocks, with the unit as its required endpoint and its only possible physical duplicate. In particular there are at least three distinct proper nonunit clocks, so \(a\ne b\), \(a\notin\{0,1\}\), and \(b\ne1\). We do not exclude \(b=0\) as a candidate.

The actual seventh seed trace contains \(J\mathbb R[X]_{\le2}\) for the monic quintic \(J\). The pure literal anchor onseed gives \(J(0)=0\); write \(J=XJ_4\). As in the [live-origin calculation](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-live-origin-quintic/README.md#1-original-forward-and-reflected-moments), the \(F_8\)-zero row at \(a\) and full silent-axis kernel make the forward primitives of \(XJ,X^2J\) vanish there. Now \(J\) itself kills all earlier living zero clocks and its degree is within the same paid budget, so its primitive vanishes as well. Thus \(Q(T)=J_4(aT)/a^4\) is monic and orthogonal to \(1,T,T^2\) for weight \(T\) on \([0,1]\). The resulting one-parameter family is
\[
 Q(T)=T^4+uT^3-\frac{12u+15}{7}T^2
       +\frac{6u+10}{7}T-\frac{4u}{35}-\frac3{14}.
\]
The genuine reflected \(F_7\) inputs \((1-X)J\) and \(X(1-X)J\), of degrees six and seven, pay the two right primitives on the same original row at \(b\). Their weighted seed input fits lie in \(D_6\) and are advanced inside the seed-supported \(ND_6\); every later live offseed clock is unit and masked. Consequently the two normalized right equations are \(L_i(a,b)u+M_i(a,b)=0\), \(i=0,1\), obtained by dividing their integrals by \((b-1)^2\).

The actual degree-eight scalar hull \(G=JH/[X(X-1)]\) is orthogonal to all degrees zero to five for weight \(X(1-X)\). Cancel the factor \(X\) using \(J=XJ_4\) and the factor \(X-1\) using the actual terminal clock in \(H\). The further distinct hull roots \(a,b\) both remain even when \(b=0\). Therefore
\[
                  G(X)=J_4(X)(X-a)(X-b)S(X)
\]
with \(S\) monic quadratic.

No pivot choice or exceptional rank check is needed for the two right equations. If \(J_4=J_{4,0}+uJ_{4,1}\), the polynomial \(L_i J_{4,0}-M_i J_{4,1}\) equals \(L_i J_4\) at any solution, including when \(L_i=0\). Thus for each \(i\), its six hull moments against \(X^k X(1-X)(X-a)(X-b)S\) give a \(6\times3\) homogeneous matrix on the three coefficients of \(S\), and all its three-row minors must vanish. Independently, the right equations give \(L_0M_1-L_1M_0=0\).

The attached rational replay takes the minors on zero-based row triples \((0,1,2),(0,1,3)\) for each right equation. In these and in the affine compatibility polynomial, it removes only factors \(a,b-1\), which are nonzero at the original endpoints. The \(b\)-resultants of the four minors against compatibility have \(a\)-degrees \(200,201,215,216\). Their exact joint gcd is the monic associate of \((a-1)^{24}\). A common finite \(b\) forces the Sylvester determinants to vanish even if a degree falls at specialization. Since \(a\ne1\), the chart is impossible.

Together with the separate live-origin quintic and reflected quartic exclusions, this shows that the full-kernel degree-eight seventeenth-site ninth-rank chart requires an actual live unit copy before the first live proper nonzero offseed stage. This is a physical-order restriction in the stated chart, not an all-width-26 bound.
