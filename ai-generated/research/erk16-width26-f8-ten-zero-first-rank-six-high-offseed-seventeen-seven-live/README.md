# The seventeenth-site seventh rank requires seven distinct living offseed clocks

In the [visible nonunit seventh-rank residue](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-seventh-rank/README.md), an original real strictly explicit width-26 order-sixteen tableau has \(f_8=10\), zero first reverse seed, actual \(\dim L_6=6\), at least fifteen numerical quadratic-seed labels on seventeen physical seed sites, and an offseed extra in \(E_8^\perp\). Assume \(f_7=7\). Then exactly seven offseed sites are individually living, their numerical clocks are pairwise distinct, both other offseed sites are silent and span the actual rank-two seed-zero kernel, and \(f_4=4\) with \(F_3\) equal to that kernel.

## 1. Six distinct numerical clocks is the only smaller possibility

The genuine fifth uniform seed trace is \(J\mathbb R[X]_{\le2}\), with \(\deg J\le3\). The actual visible seed-independent extra has offseed profile supported at a single live nonunit \(\xi\), and
\[
             b_i(c_i-\xi)J(c_i)=d_i S_0(c_i)\quad\text{on seed},
                         \qquad\deg S_0\le2.
\]
The physically terminal live clock is \(1\). For any polynomial \(R\) of degree at most three, consider the positive Gram integral
\[
             \int_0^1 (1-X)(X-\xi)^2 J(X)^2 R(X)^2\,dX .
\]
Its ordinary scalar degree is at most fifteen. The seed contribution is the signed quadratic moment of \((1-X)(X-\xi)J S_0 R^2\), of degree at most thirteen, so is zero. Both the \(\xi\) and unit offseed values vanish. If there were fewer than four distinct positive surviving offseed pools, take \(R\ne0\) vanishing at all their clocks: the quadrature would be nonpositive, whereas the integral is strictly positive. Thus there are at least four distinct live offseed clocks outside \(\{\xi,1\}\), and at least six distinct live offseed clocks in all. The actual rank-two seed-zero kernel vanishes on all seed sites and at every individual live offseed site, since the extra is seed-independent. There are therefore at least two silent offseed sites among the nine physical offseed sites, so the live count is at most seven.

## 2. The exact six-clock exclusion

Suppose there are exactly six distinct live offseed clocks, regardless of whether a clock has a second physical copy. Let \(H\) be their monic hull. As it includes \(\xi\), the actual scalar quadrature of \(JHR\) has zero seed contribution for any \(\deg R\le6\): use the displayed fit with multiplier \(H/(X-\xi)\cdot R\), of total signed degree at most \(2+5+6=13\). This identity is polynomial and does not divide by an individual \(c_i-\xi\). The ordinary degree is at most \(3+6+6=15\), and every live offseed contribution is zero from \(H\). Thus \(G'=JH/(X-1)\) is orthogonal for weight \(1-X\) to degrees zero through six. Its degree is seven or eight by the positive self-test. In degree seven it equals the monic degree-seven polynomial \(P_7\) of that weight, while in degree eight it is \(P_8+\eta P_7\). These conclusions need no zero factor or assumption on the literal origin.

Set \(Q=(X-\xi)J\). In degree seven or eight for \(G'\), \(Q\) has degree three or four respectively. Its roots give positions among the roots of \(G'\), together with the separate position of the clock \(b\) of the last physically living offseed site *outside* \(\{1,\xi\}\). Such a site exists from the Gram count. Its root comes from \(H\), so it is a separate position even if \(J(b)=0\); numerical \(b=0\) is allowed. Every later living offseed stage is at \(1\) or \(\xi\). On that original physical row the reflected inputs \((1-X)Q\) and \(X(1-X)Q\) have ordinary degrees at most six, and their signed seed partners \((1-X)S_0\), \(X(1-X)S_0\) have degree at most four. Hence the true reverse discrepancy is in the seed-supported \(L_6=D_6\) and the seed advance is in \(ND_5\subset D_6\). Every later living offseed source is killed by one of the two displayed factors. The actual two reflected primitives are therefore zero:
\[
         \int_b^1 (1-X)Q(X)\,dX
         =\int_b^1 (1-X)^2Q(X)\,dX=0 .
\]
The second integral is the difference of the two paid inputs.

Normalize with \(X=b+(1-b)T\), dividing by \((1-b)^2,(1-b)^3\); \(b\ne1\) is part of the physical choice. For each integral take the symmetric product over one distinguished root \(b\) and \(d=\deg Q\) other positions of the respective hull. The two products lie in \(\mathbb Q[\eta]\) for the moving hull, with coefficients integral at 4001 by the symmetric polynomial identity and the rational monic shifted Rodrigues polynomials. The moving degree bound is \(2d\binom7d=280\): as \(|\eta|\to\infty\), seven roots stay bounded near the simple roots of \(P_7\) and only one grows linearly; either the distinguished position is that one (degree at most \(d\)) or a selected \(Q\)-root is that one (degree at most one). This is the same degree argument as in the [earlier norm proof](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-zero-unit-pool/README.md#3-degree-guarded-exact-arithmetic), and positions handle repeated roots without any simplicity assumption at actual finite \(\eta\).

The exact replay verifies the shifted weight-\((1-X)\) monic polynomials and their orthogonalities. For the fixed degree-seven hull the two norm residues are \(2058,2272\) modulo 4001, so neither rational norm is zero. The moving degree-eight norms attain degree \(280\) modulo 4001 and have gcd one; a monic rational common factor would preserve degree on reduction by the leading-unit Gauss argument. Both cases contradict an actual common vanishing.

## 3. The resulting actual forward flag

There must be seven distinct living offseed clocks, necessarily from seven physical sites. The rank-two seed-zero kernel is exactly the two literal silent offseed axes, so it is invariant under multiplication by any vector. In particular the literal origin cannot be one of those axes, since every pure vector vanishes there.

If \(f_4=3\), Section 3 of the visible nonunit packet earns an actual \(\mathbf w\in F_3\) realizing \(J\); its proof there did not have the full two axes yet. Now \(K\) is automatically invariant under \(\operatorname{diag}(\mathbf w)\). The only step of that clean-row proof that used \(K\subset F_4\) in addition to this invariance was to ensure the section correction vanishes on clean rows. In this chart \(AK\subset F_6\) already follows from \(K\subset F_5\), and the correction still vanishes at every clean row of the same \(F_7\) quotient. Also \(\mathbf w^{\odot2}-J(C)\mathbf w\in K\) follows as before from the actual \(F_6\) square and \(J\)-marks. Thus the exact two-clean cubic contradiction applies also when \(f_4=3\). Consequently \(f_4=4\), and the visible nonunit packet already shows \(F_3=K\) then. This leaves only the seven-distinct-site \(f_4=4,F_3=K\) slice of seventh rank seven, not an unrestricted lower bound.
