# 2026-11-28: D/S (1,1), true front arithmetic and the front D visible in the rear

Use the [oriented D/S assumptions](../sdirk-eight-all-dirty-eight-clock-asymmetric-endpoints-two-one/ORIENTATION-LEDGER.md) over characteristic-zero fields. The physical first endpoint is D \(a=-h\), the terminal is S \(b=h\), and the front sees two later S at \(x=a+u,y=a+2u\) in true arithmetic. The rear sees the **same** D \(a\) and one S \(z\) besides \(b\), in one of the three genuine roles. This proof excludes the chart without a fourth condition and without fixing the degree or parity of \(f=F/B\). Along with [true front star](FRONT-STAR-A.md), it closes D/S (1,1) when the front D is visible in the rear. The different other-visible-D family is not included.

## Remove the unseen doubled clock from the fit

The paired visible D fixes \(J=B\lambda=-2L_4(a)/r_a\), with actual rear-normalized D value \(r_a\). The complete intersection gives \(f(a)=L_3(a)/L_4(a)\), with denominator nonzero, and \(f(t)=f(a)+f_1(t-a)\). It is not necessary to recover the unknown other D \(d\) before enforcing the measured S rows. Define the **quadratic** \(K=(t-d)M\) and the known polynomial \(L_a=(L_3-f(a)L_4)/(t-a)\). Then at each actual S,
\[
                    gK=L_a-f_1 L_4.
\]
The trace also sees \(D_3=(t-a)K+f A_2\), so neither equation requires choosing \(d\). For a later necessary test, the actual scalar \(d\) is a common root of \(K\) and \(L_a-f_1 L_4\). No division by \(M(d)\) or \(N(d)\) occurs.

As usual, let \(F_*\) and \(T\) be the quadratic interpolants at the three actual front rows for \(L_4/g\) and \(g\). The scaled curve fit is \(\bar A=\lambda F_*-J T\). The measured S at \(b,z\) requires
\[
    E_0+\lambda E_1=0,\quad H_0+\lambda H_1=0,
    \qquad E_0=-JT(b)-2L_4(b),\quad E_1=F_*(b)+J/2,
\]
with other row \(H_0=-JT(z)-L_4(z)/g_z^*\), \(H_1=F_*(z)+Jg_z^*\). All these are pure in \((h,u)\). For rear A2 and rear star, the exact guarded numerator of \(E_0\) is constant nonzero, so the endpoint pivot \(E_1\ne0\) is forced. For rear A3, a genuine pivot loss requires \(E_0=E_1=0\). Their exact nominal projection gives one irreducible \(h\) factor of degree 28. The simple place \((p,h,u)=(17,11,10)\) forces the common integral residue of \(u\), with at least one true equation of full nominal degree. At that place the original \(H_0,H_1\) are units, so the alternate rear U row forces the integral scale \(-H_0/H_1\). The trace/graph determinant of the next fit is nonzero there. Thus this entire genuine endpoint-pivot loss is ruled out, not suppressed by the regular division.

## Regular scale and trace/graph compatibility

With \(\lambda=-E_0/E_1\) known, interpolate \(\bar K=\lambda K\) of degree at most two, affine in \(f_1\), at the three distinct actual S \(x,y,b\). At \(x,y\) the graph values are \(\lambda(L_a-f_1 L_4)/g\); at \(b\) the value is \(2(L_a(b)-f_1 L_4(b))\). This fixes \(\bar K=K_0+f_1 K_1\) without a slope assumption. The remaining actual singleton equation \(g_z^*\bar K(z)+f_1 L_4(z)-L_a(z)=0\) is one affine row \(C_0+C_1 f_1=0\). The [uniform trace](../sdirk-eight-all-dirty-uniform-trace/README.md) on \(\bar D_3=(t-a)\bar K+f\bar A\) is another \(T_0+T_1 f_1=0\). Their determinant vanishes even at affine rank loss. The other necessary pure row is \(E_0H_1-E_1H_0=0\). Denominator support is checked, including genuine phase, distinct S labels, and the regular scale requirements. No root ordering is used.

The exact nominal \(u\) projections of these two rows have degrees 309, 311, 216 for rear A2, rear A3, rear star. In rear A2 impose one more actual d-root necessity, still without cancelling a trace coefficient: \(T_1 K_0-T_0 K_1\) and \(T_1 L_a+T_0 L_4\) have an actual common root \(d\). Both identities are necessary even when \(T_0=T_1=0\). The exact guarded nominal \(t\) resultant, then its \(u\) projection against the pure row, gives a degree-1657 \(h\) polynomial, reducing the A2 h gcd to degree 33 with irreducible degrees/powers \((1,1),(1,4),(4,4),(12,1)\). Other charts need no large further rational projection.

For all smaller h fields the exact coefficient helper from [D/S (2,1)](../sdirk-eight-all-dirty-eight-clock-asymmetric-endpoints-two-one/FRONT-ENDPOINT.md) proves either an exact unit gcd after true guards or an exact forbidden line attaining a stable residue upper bound. For the degree-208 factor of rear A3 and degree-149 factor of rear star, choose the respective exact simple places \((19,1,6)\), \((29,12,2)\). A full nominal \(u\) degree makes the common residue line exhaustive. At each such forced residue the affine \(f_1\) fit has a true unit pivot, and the known \(K\), \(L_a-f_1 L_4\) have full nominal degrees 2 and 4 with unit gcd. An actual \(d\) would therefore be integral at that place and give a common residue root. The exact checks include denominators and show impossibility in any algebraic extension, not just a finite search over \(u,d\).

Run **`python check_front_arithmetic_a.py`** with SymPy 1.14 and Python-FLINT 0.8. Tableau transfer and exact field exclusion are source proofs. No general stage interval change follows.
