# A zero unit pool excludes the repeated-unit full-kernel residue

Use the original real strictly explicit order-sixteen width-26 chart with \(f_8=10\), zero first reverse seed, actual \(\dim L_6=6\), and at least fifteen numerical quadratic-seed labels on seventeen physical seed sites. Assume \(E_8^\perp\) has an offseed extra, \(f_5=5,f_6=7,f_7=9\), and the genuine nonuniform sixth seed trace has the full seed-zero kernel. The [maximal-hull reduction](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-maximal-hull/README.md) puts the remaining hull at degree eight with uniform sixth rank \(v\ge2\), and the [reflected-port argument](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-reflected-quartic/README.md#1-the-right-test-has-all-v-available-moments) gives \(v\le3\). We exclude the purely offseed extra, \(\lambda=1\), with no forward chronological assumption.

## 1. The actual repeated unit allows a smaller scalar hull

Write \(H\) for the monic polynomial of the exactly \(v+3\) distinct live offseed clocks, and \(J\) for the monic cyclic seed generator of degree \(7-v\). Both endpoint factors are present in \(JH\). In this chart the physical count is \(h=v+4\) live offseed stages. The original purely offseed extra has its support only at the unit clock, so exactly two live offseed stages, the actual terminal and one other, share that clock. Every other live clock is single. The extra is supported on those two sites with opposite nonzero coefficients because it annihilates the constant vector. It belongs to \(E_8^\perp\), so both sites have equal reads on every \(E_8\) vector. The full sixth seed-zero kernel contains the actual contrast whose entries on the two live sites are the extra coefficients divided by their respective nonzero output weights. This vector lies in \(F_6\subseteq E_8\). Its equal reads force the two output weights to be opposite. Thus the *pooled* ordinary weight at unit is zero; neither physical output weight is zero.

Set \(K=H/(X-1)\). The paid ordinary seed fit of the uniform \(J\) is \(b_iJ(c_i)=d_iP_J(c_i)\) on seed, where \(\deg P_J\le5-v\) follows from the genuine \(JX^v\) mark in \(F_7\). For any \(R\) of degree at most six the signed seed contribution to the ordinary quadrature of \(JKR\) is zero: the signed degree is at most \((5-v)+(v+2)+6=13\). On the live offseed nonunit clocks \(K=0\); on the unit clock the contribution is zero by its actual pooled weight. Silent offseed sites have no output contribution. Since the ordinary scalar degree is at most \((7-v)+(v+2)+6=15\), the genuine order conditions give
\[
                 \int_0^1 J(X)K(X)R(X)\,dX=0 .
\]
This argument does not remove either row from the tableau or change any causal read.

The monic degree-eight polynomial \(G=JH/[X(X-1)]\) therefore satisfies weight-\(X\) orthogonality against all polynomials of degree at most six, because \(JK=XG\). If \(P_j\) is the monic degree-\(j\) orthogonal polynomial for weight \(X\) on \([0,1]\), then the positive Gram pairing and leading degree give
\[
                           G=P_8+\eta P_7 .
\]
The replay constructs \(P_7,P_8\) from the shifted Rodrigues formula and independently verifies their monicity and all the stated orthogonalities.

## 2. Both reflected tests hold on the same physical site

Let \(b\) be the clock of the last *physically nonunit* living offseed stage. The actual reflected degree-seven budget pays
\[
 \int_b^1(1-X)J(X)\,dX=\int_b^1 X(1-X)J(X)\,dX=0.
\]
These follow from the genuine \(F_7\) seed fits and the seed-supported advance \(ND_6\subseteq T_7\); later living offseed clocks at this row are unit and masked. The moment conditions thus also give zero with \((1-X)^2\) in place of \(1-X\).

Write \(J=X^eJ_*\) with \(e=1\) for a literal seed origin, and \(e=0\) for a literal live offseed origin. The full kernel does not allow a silent offseed literal origin. In the first case the pure origin anchor pays \(X\mid J\); in the second the zero factor instead comes from \(H\). The \(d=7-v-e\) monic roots of \(J_*\), and the further root \(b\), are positions among the eight roots of \(G\), counted with multiplicity. In the live-origin case, the zero root removed from \(H\) is the literal first stage and cannot be the last nonunit among at least four distinct nonunit clocks. In the seed-origin case \(b=0\) is allowed: the factor removed at zero came from \(J\), not \(H\). In both cases \(b\ne1\).

For a selection of \(d\) root positions \(S\) and a distinguished position \(b\) outside it, set \(X=b+(1-b)T\) and let \(L(T)\) be \(X^e\) times the product of \(X-r\) over the selected roots \(r\). The two normalized right tests are the integrals of \(L(T)(1-T)\) and \(L(T)(1-T)^2\) on \([0,1]\). This divides only by the nonzero powers \((1-b)^2,(1-b)^3\), so it preserves a vanishing test at any real \(b\ne1\), on either orientation of the interval. Taking the product of each test over all such choices yields two symmetric polynomials in the eight roots, hence two rational polynomials in \(\eta\). An actual configuration makes both vanish. Multiple roots cause no problem because the product is over positions and then specializes as a symmetric polynomial.

## 3. Degree-guarded exact arithmetic

For complex \(|\eta|\) tending to infinity the simple roots of \(P_7\) have seven bounded nearby roots of \(G\), and the eighth is \(O(|\eta|)\) by the sum of the roots. This follows by choosing disjoint small circles around the simple \(P_7\) roots and applying Rouché to \(P_7+P_8/\eta\); simplicity of \(P_7\) follows from positive weight orthogonality. When the distinguished root diverges, each integral is \(O(|\eta|^{d+e})\). When a selected root diverges and the distinguished root is bounded, each is \(O(|\eta|)\). Otherwise it is bounded. Thus each polynomial has degree at most
\[
 (d+e)\binom7d+(8-d)\binom7{d-1}
              =(2d+e)\binom7d .
\]
All coefficients are integral at 4001: the normalized integrals have only small monomial integration denominators, the monic Rodrigues polynomials have prime-to-4001 denominators, and the symmetric polynomial identity is over the localized integer ring.

The replay samples at split squarefree specializations over exact finite extensions, multiplies over all positions, verifies the resulting values in the prime field, and interpolates up to the proved degree bounds. For \((v,e)=(2,0),(2,1),(3,0),(3,1)\) both polynomials reach the respective bounds \(210,315,280,245\) modulo 4001 and each pair has gcd one. The leading-unit Gauss argument then excludes any common characteristic-zero root: a monic common divisor of two polynomials integral at 4001 is itself integral if the first leading coefficient is a unit, and its degree is unchanged on reduction. This contradicts both paid reflected tests.

Together with the separate no-earlier-unit cases, the full sixth-kernel degree-eight residue is closed. The smaller sixth-kernel unit-only case and other seventh ranks are outside this proof.
