# A genus bound and two ring corollaries for the cofinite ERK10 curve

## Algebraic scope

Let \(S\) be the cofinite set of primes in the [one-parameter 15-stage construction](../erk10-fifteen-cofinite-origin/README.md).

* For every \(p\in S\), a 15-stage exact-order-ten ERK tableau exists over **every nonzero henselian local commutative ring with residue characteristic \(p\)**. The constructed \(\mathbb F_p\)-point maps into the residue field. Choose the integer representative of its parameter \(t\). The inverted clock and chart factors are units by reduction into the residue field. Lift the three simple roots successively by Hensel over the local ring. The integral polynomial identities hold there, and the bush maps to a unit. This argument does not assert that every such mixed-characteristic ring receives a map from \(\mathbb Z_p\).
* For a nonzero commutative ring of finite positive characteristic \(n>1\) whose prime factors all lie in \(S\), the same stage count follows by CRT. Construct the 15-stage tableaux over each \(\mathbb Z/p^{v_p(n)}\), align their stage indexing and combine **all** entries and weights in \(\mathbb Z/n\). The same normalized eleven-bush is a unit in every component, hence in the product and after the canonical unital map to the target ring. The prime factors need not all equal one prime.

## Explicit branch data, in characteristic zero

For the line of the earlier theorem, its smooth projective completion \(C\) has
\[
                              \boxed{259\ \le g(C)\le 301.}
\]
This improves the point-estimate term from an unspecified constant: for any prime of good smooth projective geometrically connected reduction, the projective curve has at least \(p+1-602\sqrt p\) rational points by [the Weil bound for curves](https://math.mit.edu/~poonen/papers/Qpoints.pdf). One must **still remove** points where no integral exact tableau is defined, and account for bad reduction. This note gives **no absolute numerical cutoff** for an unguarded stage theorem.

Write \(F(t,R)=\sum_{j=0}^3 F_j(t)R^j\) for the primitively integral signed-minor cubic of the moving moment matrix and \(\kappa=1+\omega d\). For the generic first root \(R\) put
\[
 T_*=(Y-f)\{F_3Y^2+(F_3R+F_2)Y+F_3R^2+F_2R+F_1\},\qquad
 P_*=(Y-d)(\kappa Y-(c-d)).
\]
Thus \(T_*/F_3=(Y-f)U(Y)/(Y-R)\) and \(P_*/\kappa=(Y-d)(Y-e)\). Clear the first Cramer row by \(F_3\kappa\) and the second by \(\kappa T_*(0)\), as implemented in [degree.py](degree.py). The three minors \((\Delta,N_s,N_b)\) give \(s=N_s/\Delta,\ b_0=N_b/\Delta\). The new quadratic is a square-root extension by
\(H=N_s^2-4\Delta N_b\); the square denominator \(\Delta^2\) does not affect its function-field branch.

The [audited bidegrees](exact.txt) in \((t,R)\) are
\[
 \deg F=(9,3),\quad \deg\Delta=\deg N_s=(37,5),\quad
 \deg N_b=(35,5),\qquad \deg H=(74,10).
\]
The binary cubic discriminant has degree \(36=4\cdot9\), is squarefree, and is relatively prime to the squarefree degree-nine polynomial \(F_3\). In particular the leading homogeneous cubic at \(t=\infty\) is separable. At the nine affine places where its leading coefficient vanishes, the projective cubic has one simple root at infinity and remains unramified. The full primitive resultant \(\operatorname{Res}_R(F,H)\) has degree 312 (the Sylvester bound \(9\cdot10+3\cdot74=312\)). Its squarefree factors, classified by their **multiplicity in the resultant**, have these degrees:

| multiplicity | degree | degree in common with \(\operatorname{disc}(F)\) | degree in common with \(F_3\) |
|---:|---:|---:|---:|
|1|162|0|0|
|6|5|0|0|
|12|10|0|9|

The integer resultant is reconstructed by forward differences at 313 distinct integral arguments, all retaining both leading coefficients, then checked at a 314th. For the parity and support statements only its nonzero constant scaling is immaterial. These are exact polynomial squarefree/GCD computations, not a conclusion from a modular sample.

**Outer splitting cover.** Over an algebraic closure of the number field of constants, \(C\) still has degree twelve over the \(t\)-line by the [geometric integrality proof](../erk10-fifteen-cofinite-origin/README.md). Its subcover ordering two outer roots therefore has degree six and group \(S_3\). At a simple discriminant zero the local inertia is one transposition (the cubic has a single simple double-root collision and the characteristic is zero). There are no other branch places, by the projective discriminant including infinity. Riemann–Hurwitz on the Galois sextic gives \(2g_6-2=-12+36\cdot3=96\), hence \(g_6=49\).

**Final quadratic.** It remains to adjoin \(\sqrt H\) to the sextic. Away from the cubic leading coefficient and infinity, \(F_3^{10}\prod_{F(t,R)=0}H(t,R)\) is its resultant; at ordinary unramified \(t\) the zero valuations of the three \(H(t,R)\)'s are nonnegative and sum to the resultant multiplicity. Each choice of \(R\) has exactly two ordered completions in the sextic fibre.

* The 162 simple zeros therefore give exactly \(2\cdot162=324\) points with odd valuation on the sextic.
* At the \(5+1=6\) even-multiplicity zeros not on \(F_3\), at most **two** of the three valuations are odd. Thus there are at most 24 further branch points on the sextic.
* There is no zero at the outer discriminant, so it gives no additional quadratic ramification. At the nine leading-coefficient places and infinity, allow all 60 possible sextic points to ramify, including poles of \(H\).

The quadratic cover therefore has \(324\le B\le408\) branch points. Since \(g(C)=2g_6-1+B/2\), the claimed bounds follow.

## What remains for an absolute prime cutoff

On the regular model, the public criterion still requires simultaneous control of (i) the vertical bad primes and (ii) the boundary where the actual physical functions have poles or the order-eleven unit vanishes. In particular the resultant above lists **horizontal** branch places on the \(t\)-line, not the excluded rational primes. The two are not interchangeable.

It suffices to bound the union of poles of the complete physical tableau and the zeros of its bush; transient decoder pivots need not be removed if all final functions extend there. If \(H_{\rm phys}\) denotes the degree of the common pole divisor of the tuple \((1,A,\boldsymbol b)\), removing these poles costs at most \(H_{\rm phys}\) points. The bush zero count has a sharper independent bound. The exact ten-site quadrature (remove the unscored host and merge equal clocks) integrates degrees at most nine; therefore its normalized eleven-bush discrepancy is
\[
             -11\, I\left(\prod_{z\ {\rm in\ the\ ten\ sites}}(Y-z)\right).
\]
The identity holds for either forward or reversed ordinates because \((1-Y)^{10}\) has leading coefficient \(1\). It involves no split at the paired \(c\)-clock or physical decoder pivot.

For example the nine moving raw clocks \(a,b,c,d,e,f,g,h,R\) have common pole degree at most **792**. Indeed \(c,d,f\) have the same \(t\)-infinity divisor of degree 12, \(e\) has rational degree at most four in \(t\) giving at most 48, and each outer root \(g,h,R\) has pole degree at most \(4\cdot 9=36\) by the plane cubic's bidegree. The pair \(a,b\) are roots of the head polynomial. The common pole degree of \(s,b_0\) is at most \(37\cdot12+5\cdot36=624\): the three Cramer coefficients are sections with those common pole bounds; their projective map cannot increase that degree after removing common factors. At every valuation a root of \(z^2-sz+b_0\) has pole order bounded by \(\max(0,-v(s),-v(b_0))\), which bounds the *joint* pole divisor of the two roots. Adding the four bounds gives 792. Thus removing bush zeros costs at most 7,920 additional geometric points, since the displayed expression is a nonzero degree-at-most-ten polynomial in these clocks (in fact two sites are fixed). A bound on physical poles \(H_{\rm phys}\) good enough for a practical sweep, and a fully explicit vertical bad-prime certificate, are not asserted here. At an appropriate good prime with boundary bound \(D\), the concrete sufficient inequality is \(p+1-602\sqrt p>D\).

There is no need to evaluate all 1,205 rooted conditions at every prime in a large finite verification. First verify a portfolio of actual rational-algebra tableaux and common denominator/discriminant and next-bush exclusions once. Test each small prime by cubic factorization and its two quadratic residues until a field is found. Store the three simple roots and nonzero guard checks. Full-model failure at a prime leaves it open: try a different fixed tableau or a variable-parameter reconstruction, retaining exact order and unit checks for the new constructor. This plan is not an executed verification below any cutoff.

Reproduce the curve arithmetic with `python3 -B degree.py --exact-norm` (SymPy).
