# High/high disjoint \((1,1)\): small folded factors

Work over an arbitrary characteristic-zero field in the [regular off-diagonal A2/A2 chart](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-odd-pivot/README.md). Thus the ten-stage SDIRK order-eight candidate is all-dirty with exactly seven clock labels, both literal endpoints singleton, both first-three prefixes use one additional singleton and one doubled clock in the true A2 order, and the two observed doubled labels differ. The offsets \(a,b\) differ, the reverse scale is determined by \(M\ne0\), and the other verified boundary gives \(J\ne0\). This packet reduces the remaining chart to two explicit factor cases and excludes the other two. It makes no general stage lower claim.

Let \(s=a+b,z=ab\), and take the five necessary folded rows as in the linked packet: partner \(\Gamma\), two graph remainder coefficients \(O,T\), and the two even and odd mirror combinations \(Y_+,Y_-\) of the actual unshared doubled read. Use a fixed nominal resultant in \(z\) against \(\Gamma\) for each of the other four rows. Their bidegrees in \((H,s)\) are \((110,70),(114,77),(96,77),(92,70)\). The exact polynomial factorizations, ignoring nonzero rational scalars, are
\[
 R_O=F^2P_1,\qquad R_T=F^2P_2,\qquad
 R_{Y_+}=F^2 C(s)G D_3,\qquad R_{Y_-}=F^2 C(s)G D_4 ,
\]
where
\[
 \deg(F)=(7,6),\quad \deg(G)=(74,37),\quad
 \deg(P_1)=(96,58),\quad \deg(P_2)=(100,65),\quad
 \deg(D_3)=(8,18),\quad \deg(D_4)=(4,11).
\]
The pure \(s\) product \(C\) has three irreducible factors of degrees one, three, and six. The replay checks the complete identities by exact polynomial division. Only their factorizations are used: we do not infer that a common zero of multivariate polynomials lies on their gcd.

## The two excluded cases

* **\(F\ne0,\ C(s)=0\).** Here both \(P_1,P_2\) vanish. Each irreducible factor of \(C\) has a lead-stable simple place \((p,s\bmod p)\), respectively \((997,4),(997,448),(1031,719)\). At each place at least one of the \(H\)-rows \(P_1,P_2\) keeps its full positive nominal degree, and their residue gcd is a unit.
* **\(F C(s) G\ne0\).** Here \(P_1,P_2,D_3,D_4\) all vanish. The univariate \(H\) projection \(\operatorname{Res}_s(D_4,D_3)\), after pure true \(H\) guards, has degree \(160\), with one degree-\(152\) factor and one squared quartic. Their fixed simple places \((p,H\bmod p)\) are respectively \((1009,620),(997,913)\); at each, at least one of the four \(s\)-rows has its full nominal degree and they have unit joint residue gcd.

In both cases a simple residue root of the rational irreducible factor embeds the exact parameter field into \(\mathbb Q_p\). Any remaining candidate parameter is algebraic and integral at an extension of this place because one of its actual defining rows has unit leading coefficient there. Unit gcd excludes even an algebraic residue root, without needing any true nonzero guard to stay a unit. These are characteristic-zero certificates, not order-eight lower bounds in the indicated residue characteristics.

## What remains outside this packet

The explicit factor cases \(F=0\) and \(F\ne0,\ G=0,\ C(s)\ne0\) remain outside these two closures. They must be treated by actual projection and lift; neither can be dropped as a bivariate gcd. For the second case, the assumption \(C(s)\ne0\) is simply what remains after the first case above. Any zero top coefficients in \(\Gamma,O,T,Y_\pm\) are retained by the ordinary nominal resultant identities at a common finite root.

Run `SYMPY_GROUND_TYPES=flint python check_small_factors.py`, with SymPy 1.14 and python-flint 0.8. The replay uses the previous exact folded generator and fixed-place utilities; no cached coefficients or compiled kernel. The native scalar gates are those of the prior packets. This certificate's polynomial and place census is not all native Lean. The general stage interval remains unchanged.
