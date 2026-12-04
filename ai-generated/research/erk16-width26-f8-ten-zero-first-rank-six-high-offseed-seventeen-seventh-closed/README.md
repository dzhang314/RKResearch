# The seventeenth-site high-label offseed chart cannot have seventh rank seven

Use the original real strictly explicit width-26 order-sixteen chart with \(f_8=10\), zero first reverse seed, actual \(\dim L_6=6\), at least fifteen numerical quadratic-seed labels on seventeen physical seed sites, and an offseed extra in \(E_8^\perp\). Then \(f_7=7\) is impossible. Together with the [ninth-rank exclusion](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-ninth-rank/README.md), only \(f_7=8\) remains at these physical counts.

## 1. The paid hull and both physical endpoints

The [seven-live reduction](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-seven-live/README.md) leaves seven distinct original living offseed clocks. Their monic hull is \(H\); the other two offseed stages are individually silent and their literal axes constitute the actual kernel \(K\subset F_5\). The actual terminal is the unique living offseed site of clock one. The literal origin is onseed or individually living offseed because all pure vectors vanish on that stage. In the first case the genuine monic cyclic cubic-or-lower \(J\) has \(J(0)=0\); in the second \(H(0)=0\). Thus \(JH\) contains \(X(X-1)\).

The original visible extra has its offseed profile at the single live clock \(\xi\ne1\), and \(b_i(c_i-\xi)J(c_i)=d_i S_0(c_i)\) on seed, with \(\deg S_0\le2\). For each \(\deg R\le5\), the scalar quadrature of \(JHR\) has zero offseed contributions and zero seed contribution, because the signed moment of \(S_0\,H/(X-\xi)\,R\) has degree at most thirteen. Its ordinary degree is at most fifteen. Therefore
\[
             G=JH/[X(X-1)]
\]
is orthogonal to degrees zero through five for weight \(X(1-X)\) on \([0,1]\), and its degree is six, seven, or eight by positivity and the bound \(\deg J\le3\).

Set \(Q=(X-\xi)J\). Let \(a\) be the first physically nonzero living offseed clock outside \(\{\xi,1\}\), and \(b\) the last physically living offseed clock outside \(\{\xi,1\}\). There are at least five distinct living offseed clocks outside these two values and at most one is zero. In particular \(a\ne b\), \(a\ne0,1\), and \(b\ne1\). The reflected proof of the six-clock packet applies verbatim to \(b\): the two inputs \((1-X)Q,X(1-X)Q\) have degrees at most six, and their seed partners degree at most four. Their actual discrepancies and seed advances are seed-supported in \(D_6=L_6\), and all later living offseed sources are killed by the two factors. Thus the right primitives with factors \(1-X,(1-X)^2\) both vanish.

At \(a\), each \(X^jQ\), \(j=1,2\), is a genuine \(F_6\) seed trace \(J\) times a multiplier of degree at most three. It has a true realization zero at every living offseed site: realize \(JX^j\) in \(F_5\), take its actual \((C-\xi I)\) mark, and use its actual offseed profile, which is supported at \(\xi\). The \(A\)-advance of that realization and of both silent axes vanishes at the original \(a\), because \(F_7\) has zero reads at living offseed sites outside \(\xi\). Its true scalar discrepancy also vanishes there, by the degree-six forward primitive law. The only earlier living offseed clocks are zero or \(\xi\), both masked by the input. Hence
\[
                   \int_0^a X^jQ(X)\,dX=0\qquad(j=1,2).
\]
If \(Q(0)=0\) the same argument also pays \(j=0\). These are original physical endpoints, with no monotonicity or positivity of individual clocks assumed.

## 2. The lower degrees and the anchored quartic

Write \(Q=X^eQ_*\), where \(e=1\) if \(Q(0)=0\) and \(e=0\) otherwise; exactly one zero factor is removed when \(e=1\). The roots of \(Q_*\) are positions in the roots of \(G\), together with the separate physical root \(b\) from \(H\). When \(e=0\), the removed \(X\) must come from \(H/(X-\xi)\); the literal origin is the living zero clock, so \(b\) is not that clock. When \(e=1\), the removed factor is supplied by \(Q\), so \(b=0\) is permitted.

If \(\deg G=6\), then \(G\) is the monic degree-six orthogonal polynomial for \(X(1-X)\). The selected degree is \(\deg Q_*=2-e\). If \(\deg G=7\), the analogous hull is \(P_7+\eta P_6\) and \(\deg Q_*=3-e\). Use the symmetric products of the two right primitives normalized by \((1-b)^2,(1-b)^3\), with \(d=\deg Q_*\) selected root positions and one distinguished root \(b\). These are characteristic-zero norms with denominators prime to 4001. In moving degree seven, the six bounded and one growing roots give each norm degree at most \((2d+e)\binom6d\): designated-root growth is at most \(d+e\) and selected-root growth at most one. The calculation is the [degree-guarded argument](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-zero-unit-pool/README.md#3-degree-guarded-exact-arithmetic) with seven roots instead of eight. Repeated roots are included by specialization of the symmetric polynomials.

The exact replay gives fixed residues \((157,1026)\) and \((3690,2601)\), according to \(e=0,1\). The moving residues give both full degrees \(120\) at \(e=0\) and \(75\) at \(e=1\), with gcd one in each case. Leading-unit reduction therefore excludes both moving cases over characteristic zero, not just at the chosen prime.

Now \(\deg G=8\), so \(Q\) is monic quartic. When \(Q(0)=0\), write \(Q=XQ_3\) with \(Q_3\) monic cubic. The three genuine left moments give \(Q_3\) uniquely by weight-\(T\) orthogonality after \(X=aT\):
\[
                Q_3(X)=X^3-\frac{12a}{7}X^2+\frac{6a^2}{7}X-\frac{4a^3}{35}.
\]
Because \(X-a\) is an actual factor of \(H/(X-\xi)\) distinct from its unit factor, \(G\) is divisible by \(Q_3(X)(X-a)\). The remaining monic quartic would annihilate the six moments. The resulting \(6\times5\) matrix of monomial integrals is exactly the [previous cubic and proper-root matrix](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-hulls/README.md#2-reduction-in-rank-qge2), and the attached replay recomputes the two degree-twenty maximal minors with rational gcd one.

## 3. The unanchored quartic

Here \(Q(0)\ne0\), so the literal origin is live offseed and supplies the factor \(X\) of \(H/(X-\xi)\). Both physical \(a,b\) are distinct from zero, from unit, and from \(\xi\). The degree-eight hull has
\[
                  G(X)=Q(X)(X-a)(X-b)S_2(X)
\]
for a monic quadratic \(S_2\); all factors count positions, including coincidences of \(J\) roots with the physical hull. The two normalized left equations allow the explicit family
\[
       Q(aT)/a^4=T^4+uT^3+vT^2
        -\left(\tfrac65u+\tfrac65v+\tfrac87\right)T
        +\tfrac25u+\tfrac3{10}v+\tfrac37 .
\]
The reflected two moments, normalized by the common nonzero \((b-1)^2\), give a \(2\times2\) affine system for \(u,v\), with determinant \(D\) and Cramer numerators \(U,V\).

For \(D\ne0\), construct the \(6\times3\) genuine matrix of hull moments on the coefficients of \(S_2\), multiplying \(Q\) by \(D\). All twenty maximal minors vanish. Strip only powers of the nonzero \(a,b-1\) and the normalized determinant \(D_0\) (itself obtained from \(D\) by removing only \(a,b-1\)). The twenty remainders have bidegree \((21,21)\). The four \(b\)-resultants of the first against the next four in lexicographic row order have degree \(630\) in \(a\) and joint gcd the monic associate of
\[
                   (a-1)^{36}(8a-5)^9 R_6(a)^9 ,
\]
where \(R_6=432X^6-1440X^5-160X^4+4840X^3-6300X^2+3250X-625\). In the alternative \(D=0\), consistency requires \(U=V=0\). Normalizing \(D,U,V\) by powers of the same endpoint guards and projecting the latter two against \(D_0\) gives degrees twelve and sixteen and gcd the monic associate of \((a-1)^4(8a-5)R_6(a)\). These resultant tests remain necessary at a degree drop. The factor \(a-1\) is inadmissible.

In each projected number field (rational \(a=5/8\) or the irreducible sextic field), the three normalized consistency polynomials have exact linear gcd \(b-b_0\). Here \(b_0=3/8\) in the rational case, and its exact representative in the sextic field is produced by the replay. The generic-pivot reduced moment minors are all exactly divisible by \((b-b_0)^3\) there. They have common residue gcd precisely this cubic at a squarefree irreducible place over \(10{,}000{,}000{,}141\), with first minor preserving degree \(21\), so their exact gcd has degree at most three. This identifies every possible generic \(b\) with the singular \(b_0\), a contradiction. The local Gauss bound uses only a unit leading coefficient and the integrality of all specialized coefficients, as in the earlier degree-guarded fibre proof.

At the actual zero pivot in either field, the reflected coefficient matrix has rank one, verified by a nonzero entry. Solve a coefficient using it, retaining the free affine parameter rather than using the degenerate Cramer-scaled matrix. Form the original \(6\times3\) hull moment matrix in that parameter. Its twenty maximal minors have exact gcd one in both fields. Thus the exceptional pivot also makes the nonzero \(S_2\) impossible.

This exhausts the original seven-distinct-site residue and proves \(f_7\ne7\). The wider width-26 chart is not closed.
