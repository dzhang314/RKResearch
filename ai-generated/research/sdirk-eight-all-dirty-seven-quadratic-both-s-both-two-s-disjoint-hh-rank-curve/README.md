# High/high disjoint \((1,1)\): the shared folded factor is impossible

Assume the same characteristic-zero regular off-diagonal A2/A2 setting as the [folded small-factor packet](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-small-factors/README.md). Write \(\Gamma,O,T\) for the folded partner and two actual graph rows, in variables \(H,s,z\). This packet excludes the explicit common projection factor \(F(H,s)=0\) of bidegree \((7,6)\). It does not assert anything about the complement \(F\ne0,\ G=0,\ C(s)\ne0\).

## Rank-root identities

Let \(A=r_0,\ B=r_1/(a-b),\ C=r_2,\ D=U+V\) be the folded graph data, with nonzero actual \(C\). From the pairs \((B,C),(D,C),(D,B)\), take their exact linear subresultants modulo \(F\), obtaining three projective forms \(L=\ell_1 z+\ell_0\). The full bidegree profiles and cleared congruences are checked by the script. In particular for each \(L\),
\[
 F\mid\operatorname{Res}_z(L,Q)\qquad
       (Q=\Gamma,A,B,C,D).
\]
A nonzero pair \((\ell_0,\ell_1)\) at the candidate gives a projective rank root; it is different from the actual finite \(z=ab\) since \(C\ne0\) there. A finite rank root may have any multiplicity in \(\Gamma\).

The true folded \(O,T\) are homogeneous quadratic in \(A,B,C\), allowing coefficients depending on \(H,s,z\). More explicitly, with \(d=(a-b)^2=s^2-4z\), and the centered cubic coefficients from the [folded graph](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-odd-pivot/README.md#mirror-folded-physical-graph), the combinations before nonzero rational scaling are
\[
 \begin{aligned}
 O&=(m_0/(a-b))C^2-\big((m_2/(a-b))C-m_3B\big)A,\\
 T&=m_1C^2-m_3CA-d\big((m_2/(a-b))C-m_3B\big)B.
 \end{aligned}
\]
The checker verifies that no further rank-dependent factor was divided out. In \(z\), the degrees of \(m_0/(a-b),m_1,m_2/(a-b),m_3,A,B,C\) are \(2,3,2,3,4,3,4\). The degrees of the products displayed above do not exceed the declared \(O,T\) degrees \(10,11\). Thus the degree-declared projective reverse preserves their quadratic form in the reversed rank entries.

## Why the residual projected rows must also vanish

This is a local resultant argument, not an inference from its bivariate gcd or from a simple spurious root. Take the formal power series ring \(K[[X,Y]]\) at the actual base \((H_0,s_0)\), with \(H=H_0+X,s=s_0+Y\), where \(K\) contains the actual data. If \(\ell_1\ne0\) at the base, the rank root \(z_r=-\ell_0/\ell_1\) is formal. The exact identities give \(\Gamma(z_r),A(z_r),B(z_r),C(z_r)\in(F)\). If instead \(\ell_1=0,\ell_0\ne0\), choose a rational \(c\) different from the physical \(z\) and from the finitely many identically forbidden \(\Gamma\) or graph evaluation points. Reverse coordinates via \(z=c+1/w\) with the same nominal degrees. The new linear rank root is formal with unit slope \(\ell_0+c\ell_1\), and both actual and rank roots are finite and distinct. Fixed-degree resultants are invariant up to sign under this unimodular change. The congruences and quadratic rank structure of the reversed graph row are retained. In either chart denote the appropriate graph row by \(E\), its actual finite root by \(z_*\), and the distinct rank root again by \(z_r\). Thus
\[
 \Gamma(z_r)\in(F),\qquad E(z_r)\in(F^2),\qquad \partial_z E(z_r)\in(F).
\]

If at least one of \(\Gamma,E\) is not identically zero in the fibre, split from that polynomial a monic formal factor \(W\) which reduces to the full power of \(z-z_*\) at the base. This is the usual local monic-factor lifting: the complementary factor in the fibre is a unit modulo that power; successive corrections in \((X,Y)\) use its inverse, and monic long division gives a polynomial complement. It applies even when the top nominal coefficient vanishes in the fibre. Since \(W(z_r)\) is a unit, the same three ideal containments hold after dividing out \(W\) from the chosen polynomial (use the derivative product rule if it is \(E\)). In the shifted variable \(z-z_r\), the first coefficients of the remaining pair are \(\Gamma_0\in(F)\), \(E_0\in(F^2)\), \(E_1\in(F)\). In their Sylvester determinant, expansion on the first column gives either a factor \(E_0\) or a factor \(\Gamma_0\). In the latter minor the next column has only multiples of \(F\), so in both cases the determinant belongs to \((F^2)\). If one remaining factor is constant, the same divisibility follows by the resultant power formula. The other determinant involving \(W\) vanishes in the actual fibre at \(z_*\). Multiplicativity therefore forces the residual quotient \(\operatorname{Res}_z(\Gamma,E)/F^2\) to vanish there.

If both \(\Gamma,E\) specialize identically to zero, every entry of their unreversed Sylvester matrix lies in \((X,Y)\). Its determinant has order at least \(17\). The order of \(F\) is at most \(7\): the \(H\)-coefficients of the rational irreducible \(F\) have unit gcd in \(\mathbb Q[s]\), so \(F(H,s_0)\) is a nonzero \(H\)-polynomial of degree at most seven. The residual quotient still has positive order. This completes all degree drops when at least one projective form is nonzero.

Hence in these cases \(F=P_1=P_2=0\), with the graph quotients of the [small-factor packet](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-small-factors/README.md). Project both pairs in \(s\). After the true nonzero \(H,H+2\) factors, the exact univariate degrees are \(952,1019\) and the gcd is a unit.

## Simultaneous loss of every projective rank form

If all three forms have both coefficients zero, project their six coefficient rows with \(F\) in \(s\). The guarded univariate degrees are \(73,66,112,105,85,78\), with sole joint irreducible \(H\)-factor of degree \(18\) and multiplicity \(2\). Its abstract characteristic-zero field has linear joint \(s\)-gcd. At this exact \(s\), the gcd of \(\Gamma\) with the true forbidden \(C=0\) gives degree \(2\) and divides every exact folded row. The specified simple place \((p,H\bmod p)=(1009,322)\) has \(s\bmod p=775\), stable \(z\)-degrees, and joint \(z\)-gcd of degree \(2\). Lead stability bounds the exact common degree by two: monic divisors of a unit-leading integral polynomial are themselves integral, and monic division preserves integrality. The exact \(C\)-divisor exhausts the common locus. This does not assume a nonzero characteristic-zero guard remains a unit at this place.

Run `SYMPY_GROUND_TYPES=flint python check_rank_curve.py` with SymPy 1.14 and python-flint 0.8. The exact polynomial and place replay has no cached coefficients or compiled kernel. The formal local resultant argument and its full tableau ingress are paper/exact arithmetic, not a native Lean proof. The general numeric stage interval remains unchanged.
