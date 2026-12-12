# Exclusion of the equal cubic-ratio branch at physical stages 8 and 9

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock core with singleton \(d\), \(v^2=vR_3(c)\), zero terminal marker \(N_1=0\), and \(v_7=0\), suppose that \(r=X_8\) and \(y=X_9\) are distinct. In the normalized decomposition \(\mathcal V=A+\kappa J\) below, the equality \(A(r)/J(r)=A(y)/J(y)\) is impossible. This is a new scoped exclusion, not a restoration or an exclusion of the different-ratio or equal-clock branches. The unrestricted real ERK12 interval remains **19–20**. The proof and replay use exact arithmetic; they are not a native Lean certificate.

## 1. The original ninth row on the equal-ratio locus

Continue the corrected normalized data from the [fixed eighth](../erk12-nineteen-aligned-five-seven-two-escape-core-uniform-cubic-zero-marker-fixed-eighth-exit/README.md) and [fixed ninth](../erk12-nineteen-aligned-five-seven-two-escape-core-uniform-cubic-zero-marker-fixed-ninth-exit/README.md) results. In particular, \(t=c_5/2=c_3\), \(S=2c_7/c_5\), \(X=c/t\), \(V=v/v_3\), and \(W=N((X-1)V)\), with \(N=A_{\mathrm{RK}}/t\). The physical positions 5 and 7 have distinct nonzero fixed clocks \(c_5,c_7\) among the five roots of \(D_5\). At physical 8 and 9 both \(V\)-values are nonzero and \(F(tr),F(ty)\ne0\) for \(F(X)=XD_5(X)\). In particular neither abscissa is numerical zero. The old raw labels \(1,2,S\) are distinct. The earlier five-input recovery also rules out \(r=1,2,S\). For the ninth label, \(y=2,S\) would be fixed; \(y=1\) is an old repeated nonzero raw read and is excluded by the repeat gate in the fixed ninth proof (independent of \(F(t)\ne0\)). Thus \(J(r)J(y)(y-r)\ne0\), where
\[
 J(X)=(X-1)(X-2)(X-S),\qquad
 A(X)=X^2(2-X)-\frac{4(X-1)(X-S)}{2-S}.
\]
The true cubic is \(\mathcal V(X)=A(X)+\kappa J(X)\), with nonzero old raw values \(A(1)=1,A(2)=-4,A(S)=S^2(2-S)\).

Use the five-input inverse on stages 3–7 to reconstruct the base advances \(I_f(z,v),W_0(z,v)\) and use the true affine coefficient \(L_f\) and three-point quadratic \(P_{2,f}\) from the previous results, for \(f=X^5,X^2V,W\). Write
\[
 C_f(z,v)= I_f(z,v)-s_f(z)-W_0(z,v)L_f(z)-vP_{2,f}(z),
 \qquad D_f(z,k)=\frac{C_f(z,A(z)+kJ(z))}{J(z)} .
\]
Here \(s_f\) is the given scalar primitive (with the stage-2 contribution already accounted for). At each of the old paired clocks \(2,S\), the numerator \(C_f(z,v)\) vanishes identically in \(v\), from the two actual statuses and affineness. At the old label 1 it vanishes at \(v=1\). Consequently \(D_f\) is a genuine polynomial of degree at most three in \(z\) and degree at most one in \(k\).

Write \(E_f(r;y,k)\) for the corrected extra input column from donor 8 divided by \(J(r)\): the donor's actual input \(f_8\) less its old interpolation, minus \(L_f(y)\) times the analogous driver correction. The actual driver read at 8 is \((r-1)\mathcal V(r)\), while the \(f=W\) donor has actual \(f\)-read \(W_0(r,\mathcal V(r))\). The same two-status check makes the numerator vanish at the old paired labels for every prospective \(V\)-value, and the genuine status at 1 gives the third factor. Its degree bound in \((r,y,k)\) is \((2,1,1)\) after division. The normalized base residual \(D_f\) and the corrected donor \(E_f\) are derived from the actual five required advances, not from independent nominal donor data.

On the locus of the stated equality, \(\mathcal V(y)/\mathcal V(r)=J(y)/J(r)\). Calibrating the true cubic coefficient at stage 8 and then applying the true row at stage 9 gives a common proportionality between the following columns:
\[
 N'_f=\frac{D_f(y,k)J(r)-D_f(r,k)J(y)}{y-r},
 \qquad E_f=E_f(r;y,k).
\]
One can obtain this by canceling the known nonzero factor \(\mathcal V(r)/J(r)\) in the unspecialized first column. Equivalently, assemble the original five paid input rows on the six physical donors 3–8, followed by the three input rows \(f-L_f(y)(X-1)V\). Multiply the augmented right-hand-side column by \(J(r)\); the last three augmented entries are \(J(r)[s_f(y)+\mathcal V(y)P_{2,f}(y)]+D_f(r,k)J(y)^2\), since the true cubic correction at 8 contributes \(D_f(r,k)J(y)^2/J(r)\) at 9 on this locus. Eliminating only the first five donor columns leaves \(J(r)E_f\) and \(-(y-r)J(y)N'_f\). The replay independently assembles that original matrix and checks both columns as polynomial identities for every fixed residue fixture. All three minors \(M_{ij}=N'_iE_j-N'_jE_i\) must vanish. Alternation makes the division by \(y-r\) in \(N'\) exact, and lowers each spatial degree to at most two; the degree bounds in \((r,y,k)\) for \(M_{ij}\) are therefore \((4,3,2)\).

## 2. Exact elimination and old multiplicities

The marker is \((X-2)(X-S)[m_0+\eta(X-1)]\) in these normalized coordinates, with \(m_0=F(t)/(S-1)\ne0\). Put \(Q(X)=F(tX)/[(X-2)(X-S)]\), a genuine quartic with \(Q(1)=m_0\). For the both-raw pair above, the two actual marker values say \(Q(z)=\mathcal V(z)[m_0+\eta(z-1)]\), for \(z=r,y\). Eliminating \(\eta\) using the *equal* ratios, not by adding an artificial common zero of \(\mathcal V\), yields
\[
 \begin{split}
 G&=\frac{A(r)J(y)-A(y)J(r)}{y-r}=0,\\
 k_d&=m_0J(r)J(y),\\
 k_n&=\frac{(y-1)Q(r)J(y)-(r-1)Q(y)J(r)}{y-r}-m_0J(y)A(r),\qquad
 \kappa=\frac{k_n}{k_d}.
 \end{split}
\]
The displayed polynomial divided differences are exact. \(G\) has bidegree at most \((2,2)\) and \(k_d,k_n\) have bidegree at most \((3,3)\). No actual denominator here vanishes. Substitute \(k_n/k_d\) in each \(M_{ij}\) and multiply by \(k_d^2\), giving \(P_{ij}\) of bidegree at most \((10,9)\). The three resultants \(R_{ij}=\operatorname{Res}_y(G,P_{ij})\) have degree at most \(2\cdot9+2\cdot10=38\) in \(r\). An actual \(r\) is a common root of all three.

Over \(\mathbb Q(c_5,c_7)\), each \(R_{ij}\) is divisible by \(J(r)^{10}\), not merely by a residue factor. At any \(a\in\{1,2,S\}\), \(G(a,y)=A(a)J(y)/(y-a)\), with two distinct simple roots at the other old labels. Each root lifts to a formal branch \(y(r)\), and \(G\) retains a unit leading coefficient there. Along each branch \(J(y)/J(r)=A(y)/A(r)\) has a nonzero finite limit. Thus both \(J(r)\) and \(J(y)\) have order one and \(k_d\) has order two in \(r-a\). The numerator \(k_n\) has order at least one. When one of the two labels is 1, its linear term cancels: if \(r\to1\), use \((y-1)/(y-r)\to1\), \(Q(1)=m_0\) and \(A(1)=1\); the other summand in the divided difference has order two. If \(y\to1\), use \(-(r-1)/(y-r)\to1\) and \(J(y)A(r)=J(r)A(y)\) for the same cancellation. Hence \(k_n/k_d\) is regular when either label is 1. Otherwise it can have at most a simple pole, but both \(\mathcal V(r),\mathcal V(y)\) are still regular.

The corresponding \(D_f(r,k),D_f(y,k)\) and \(E_f(r;y,k)\) are regular: at 2 and \(S\) use the exact all-\(v\) vanishings, and at 1 use regular \(k\) and the actual value \(\mathcal V(1)=1\). Since \(y-r\) is a unit at these distinct old labels, \(N'_f\) vanishes to order at least one, from its two explicit \(J\) factors. Every \(P_{ij}\) therefore vanishes to order at least \(2\cdot2+1=5\) on each formal branch. The resultant product formula gives order at least ten at \(a\). The three distinct \(a\)'s give the claimed exact common divisor. This accounts for the full multiplicity used in the replay, before reducing any polynomial.

## 3. Characteristic-zero conclusion

At split prime 1609 the unit-leading \(D_5\) has the simple roots \(256,464,805,1146,1354\). For all 20 ordered distinct pairs the old scale, interpolation denominators, old inverse, and \(m_0\) are units. In all 60 resultant tests the degree is 38, and each exactly deflated polynomial has degree eight with unit leader. The three degree-eight polynomials for every pair have constant gcd modulo 1609. The quotient by the monic old divisor has integral coefficients at the place. An actual \(r\) outside \(J=0\) would be a root of a unit-leading deflated polynomial, hence algebraic and integral at a place extending the fixed-label place; its residue would be a common root of all three, which the verified gcd forbids. No reduction of an unconstrained tableau tap or use of an inequality on its numerical clock is involved. This leaves the unequal-ratio branch, and does not by itself rule out equal physical clocks outside the distinct-clock chart.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
