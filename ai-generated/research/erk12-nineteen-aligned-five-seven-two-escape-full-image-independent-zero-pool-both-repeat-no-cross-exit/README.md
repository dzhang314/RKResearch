# Complete no-cross exclusion for both repeated inlets in the independent zero-pool chart

**Theorem.** Retain the full ordinary-image independent fifth-head endpoint marker of the real nineteen-stage ERK12 chart, with nonuniform square and every pooled cubic head \(Bv\) equal to zero. Both genuine first-seven inlets cannot have a seventh repeat if their first half-clocks in physical coordinates are distinct.

Together with the [shared-half-clock exit](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-shared-half-exit/README.md), this completes the entire **both-repeat zero-pool** chronology, regardless of the relative numerical ordering of any clocks. Fresh-inlet alternatives and nonzero pooled third adjoints still remain. The unrestricted real ERK12 interval is **19--20**. Exact characteristic-zero result with finite polynomial replay, not native Lean.

The principal simplification is to recover the four remaining labels uniquely from the four half/paired clocks, *before* eliminating the actual repeated clocks. Two exact quartic resultant gates then determine the normalization scales. An ordinary Cauchy identity and the actual silent middle diagonal provide the remaining contradiction; no nonsingularity of the middle pairing matrices is assumed.

## 1. Original-coordinate clock hull and the two half-scale gates

Use the fixed polynomial \(D=D_5=132X^5-330X^4+300X^3-120X^2+20X-1\). Let \(t,u\ne0\) be the actual forward and reflected normalization scales, with first half-clocks in physical coordinates \(t,r=1-u\). The paired forward and reflected clocks are \(p=2t,q=1-2u\), and their repeated clocks are \(a=tz,b=1-uw\) respectively, with \(z,w\notin\{0,1,2\}\). In the no-cross branch \(t\ne r\). The seven active clock labels are all nonfixed and each uses exactly two physical peers, so the six early active labels \(t,p,r,q,a,b\) are distinct. There is one new active pair in the middle and one silent site \(\eta\), both at further distinct nonfixed labels. The full distinct eight-label hull \(H_8\) is monic.

The zero-pool Cauchy theorem of the [independent Cauchy recovery](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-cauchy-hidden-pairing/README.md) gives
\[
H_8\equiv -42\nu X^2(1-X)^2 D'(X)\pmod D,\qquad \nu\ne0.
\]
All four initial known labels \(t,p,r,q\) are distinct and nonfixed. Let
\[
J_4=(X-t)(X-2t)(X-(1-u))(X-(1-2u)).
\]
Its inverse modulo \(D\) exists at every actual parameter. Since \(H_8/J_4\) is a monic quartic, the remainder
\[
Z\equiv K/J_4\pmod D,\qquad K=42X^2(1-X)^2D'\bmod D
\]
has actual degree exactly four and nonzero leading coefficient. The actual remaining monic quartic is \(N=Z/\operatorname{lc}(Z)\). Its four distinct roots are \(a,b,\eta\) and the new active label. They avoid all four known labels and the fixed roots.

This calculation can be expressed without denominator choices in the continuous parameters. Let \(M_J\) be the five-by-five matrix with columns the coefficients of \(J_4X^j\bmod D\), \(0\le j\le4\). Its determinant is nonzero at every actual parameter by the nonfixed-root guard. Let \(N_i(t,u)\), \(0\le i\le4\), be its five Cramer determinants for right-hand coefficient column \(K\), with a single common rational scalar normalization making their vector primitive integer. Then
\[
N(X)=\frac{\sum_{i=0}^4 N_i(t,u)X^i}{N_4(t,u)},\qquad N_4(t,u)\ne0
\]
at actual parameters. Each determinant has bidegree at most \((8,8)\), since it uses four of the \((2,2)\)-degree hull columns. The replay in the reusable gate module checks all five exact degrees and their 81 nonzero terms.

The actual repeat equations are
\[
16D(tz)=z^3(3z^2-15z+20)D(2t),\quad
16D(uw)=w^3(3w^2-15w+20)D(2u).
\]
The reverse equation uses the same normalized polynomial by \(D(1-X)=-D(X)\). Removing the trivial factors \(z-2,w-2\) and taking primitive integer polynomials gives the exact quartics \(R_f(t,z),R_r(u,w)\). These expressions have degrees \((5,4)\) in their respective arguments and vanish at the actual repeats. Both actual repeat clocks must be roots of the recovered quartic \(N\). Thus the paired resultant gates are
\[
\begin{aligned}
\mathcal A_f(t,u)&=\operatorname{Res}_z\left(R_f(t,z),\ \sum_{i=0}^4 N_i(t,u)(tz)^i\right),\\
\mathcal A_r(t,u)&=\operatorname{Res}_w\left(R_r(u,w),\ \sum_{i=0}^4 N_i(t,u)(1-uw)^i\right).
\end{aligned}
\]
They both vanish. These are exact formal polynomial resultants; actual specializations where a leading coefficient drops are still covered if they have a common finite root.

The replay constructs both exact integer multivariate resultants. Their bidegrees are \((56,32),(32,56)\). Exact divisions by \(D(2t)^4,D(2u)^4\), respectively, leave primitive integer gates \(F(t,u),F(u,t)\) of bidegrees \((36,32),(32,36)\), both with 1221 nonzero terms. The equality under swapping arguments is checked as a polynomial identity. These are the only factors removed at this step, and both fixed-host factors are nonzero in the stipulated chart. Thus
\[
                         F(t,u)=F(u,t)=0                   \tag{1}
\]
is a necessary condition without any new denominator assumption.

## 2. The equal-normalization-scale case

If \(t=u\), (1) requires the exact degree-68 univariate polynomial \(F(t,t)\) to vanish. The replay divides it exactly over \(\mathbb Q[t]\) by
\[
\left(\frac{D(2t)}{4t-1}\right)^3
\left(\frac{D(t)}{2t-1}\right)^4 .
\]
These quotient factors are polynomials and are nonzero at actual parameters, since the two initial forward labels are nonfixed. The primitive remaining polynomial \(P_{40}\) has degree 40. Its irreducibility is proved by the degree partitions of its exact reductions at primes 19,31,37,41:
\[
(3,6,7,24),\quad(1,3,6,30),\quad(2,5,16,17),\quad(1,1,3,35).
\]
As in the shared-half-clock theorem, every factor in each partition is independently checked by the finite-field Frobenius irreducibility tests and its product is verified. The intersection of all subset-sum degree possibilities is exactly \(\{0,40\}\), proving irreducibility over \(\mathbb Q\).

Prime 41 has the simple root \(t=9\) of \(P_{40}\), with degree preserved. The irreducible field of any actual equal scale therefore admits a place with this reduction; \(u=t=9\) there. Its two repeat quartics have unit-leading coefficient lists \((8,40,3,4,16)\). The four known labels are distinct and nonfixed at this place, and \(N_4\) is a unit. The exact two gcds of the repeat quartics with \(N(tz)\) and \(N(1-uw)\) are both \((36,1)\) in ascending coefficient list, so all residue candidates have \(z=w=5\).

The six early labels in order \(t,p,r,q,a,b\) are
\[
9,18,33,24,4,38\pmod {41};
\]
the checker verifies their distinctness and nonfixed reads. The remaining quartic \(N\) has ascending coefficient list \((28,28,14,39,1)\); after its two forced repeat roots are removed the monic two-root hull \(H_{\rm new}\) has list \((25,40,1)\). The exact Cauchy inverse calculation from all six early labels gives this same quadratic, which is squarefree and disjoint from the fixed and early hulls.

For any root \(e\) of that quadratic, write \(H_{\rm new}=X^2+h_1X+h_0\). Its quotient by \(X-e\) is \(X+h_1+e\). The actual two-repeat diagonal theorem uses
\[
L_3=(X-t)(X-r)(X+h_1+e),\quad
F_5=(X-p)(X-a)L_3,\quad G_5=(X-q)(X-b)L_3,
\]
and gives the necessary condition
\[
I(e)=\int_0^1 (G_5-G_5(1)D)\,J(F_5+F_5(0)D)\,dX=0 .      \tag{2}
\]
Here the letter \(J\) applied to a polynomial is the integral primitive from zero, and all products have the paid total grade through eleven. The actual root \(e=\eta\) must satisfy (2) because both full grade-five columns restrict to the one silent middle axis and the actual strict diagonal is zero.

All quartic and polynomial leading guards just checked are units at the chosen place, so every actual repeat and every root of the recovered monic quadratic is integral there. Integration denominators through degree twelve are also units. The exact reduced polynomial \(I(e)\) has ascending coefficients \((13,10,31)\). Its resultant with the entire reduced \(H_{\rm new}\) is \(2\bmod41\), nonzero. Thus no silent root in any residue extension can satisfy (2). This excludes the equal-scale case, not merely a numerical sample of it.

## 3. Asymmetric normalization scales: symmetric variables and an exact bounded resultant

Now \(t\ne u\). Put \(s=t+u,\ P=tu\). Equation (1) gives the two symmetric polynomials
\[
F(t,u)+F(u,t)=0,\qquad
\frac{F(t,u)-F(u,t)}{t-u}=0 .
\]
The second division is exact by antisymmetry, and is valid for the actual unequal scales. Express the two resulting symmetric polynomials as \(S(s,P),A(s,P)\), respectively. For the conversion use
\(t^j+u^j=s(t^{j-1}+u^{j-1})-P(t^{j-2}+u^{j-2})\)
and initial values \(2,s\). The replay checks coefficient symmetry and constructs the exact integer polynomials with bidegrees \((36,34),(35,33)\), and 697 and 662 terms respectively.

An actual \(s\) is a root of the integer univariate resultant
\[
                         T(s)=\operatorname{Res}_{P}(S,A).
\]
Its formal Sylvester size is \(34+33=67\). A degree bound is \(36\cdot33+35\cdot34=2378\). To compute it exactly without huge integer intermediates, the replay uses modular polynomial resultants and Chinese remaindering with a *proved coefficient bound*, not heuristic coefficient stabilization.

For a multivariate integer polynomial \(U\), let \(\|U\|_1\) be the sum of the absolute values of its integer coefficients. A determinant term of the Sylvester matrix has at most the product of the corresponding coefficient polynomial norms, and a shift does not increase these norms. Hence the absolute value of every integer coefficient of \(T\) is at most
\[
\mathcal B=67!\,\|S\|_1^{33}\,\|A\|_1^{34}.
\]
The exact computed bound has bit length 10854. The replay forms the modular resultants at distinct proven primes near 2^61 in increasing odd-integer search, skipping any prime where either formal \(P\)-degree is lost. Preservation of those degrees makes each modular determinant exactly the reduction of the original integer polynomial. There are 178 used primes and their product has bit length 10859, greater than \(2\mathcal B\). Centered coefficient-wise CRT therefore uniquely reconstructs the full integer resultant. Any coefficient not appearing in any modular output is exactly zero by the same bound. This proves the exact degree 1126; no evaluation or floating search of the unknown real parameters is involved.

The exact univariate factorization is replayed and its entire product including constant factor checked. The inventory is:
* degree 154 and degree 496, each multiplicity one;
* ten small factors: nine quartics of respective multiplicities \(3,6,9,9,12,12,12,16,16\), and one octic of multiplicity 12.

These exhaust the degree \(154+496+4(95)+8(12)=1126\). No factor is discarded by a modular-only gcd.

## 4. All small factors are excluded by exact characteristic-zero early-label guards

In the asymmetric no-cross chart the following symmetric guard product is nonzero:
\[
\begin{split}
G(t,u)={}&tu(t+u-1)(2t+2u-1)
(t+2u-1)(2t+u-1)(t-u)^2\\
&{}\cdot D(t)D(u)D(2t)D(2u).
\end{split}
\]
Indeed the two scales are nonzero; \(t+u-1\ne0\) is the no-cross first-half-clock assumption, \(2t+2u-1\ne0\) separates the two completed own pairs, the next two factors separate each half-clock from the opposite completed pair, and \(t-u\ne0\) is the current case. The four \(D\)-reads are nonzero by the nonfixed-label census and fixed-polynomial reflection. Convert \(G\) to a symmetric polynomial \(\widehat G(s,P)\) by the same exact recurrence; its bidegrees are \((16,13)\).

For each of the ten small integer factors \(f(s)\) of \(T\), the replay computes the exact monic common gcd of the two polynomials \(S,A\) in the variable \(P\) over the quotient \(\mathbb Q[s]/(f)\), using rational polynomial coefficient arithmetic reduced modulo \(f\). Every coefficient inversion is obtained by an exact extended gcd and its multiplicative inverse identity modulo \(f\) is verified. Thus the Euclidean divisions are valid when evaluated at *any* actual root of \(f\); all leading inverses used remain nonzero there. In particular this guard proof does not require assuming that the small factor irreducible.

The ten common gcd degrees are positive (the exact multiplicities are given in the replay), and in every case the exact squarefree part has degree one. Taking the squarefree part uses the actual characteristic-zero polynomial derivative and its Euclidean gcd. In every case the gcd of that monic radical with \(\widehat G\) is the entire radical. Therefore **every** common \(P\)-root over any actual \(s\) on one of those factors lies in the zero set of the nonzero guard. This excludes all ten small factors by exact characteristic-zero polynomial identities. There is no inference from a guard merely vanishing modulo a prime.

## 5. Irreducibility and common guarded reduction for both large factors

The remaining integer factors \(P_{154}(s),P_{496}(s)\) are irreducible over \(\mathbb Q\). The replay verifies finite-field factorizations and Frobenius irreducibility of each factor exactly as in §2. For degree 154 the primes and degree partitions are
\[
\begin{array}{c|l}
17&1,1,75,77\\
19&1,2,2,5,6,9,129\\
31&1,5,44,104\\
41&4,5,9,23,113
\end{array}
\]
with subset-sum degree intersection \(\{0,154\}\). For degree 496 they are
\[
\begin{array}{c|l}
23&1,1,2,2,20,31,63,153,223\\
29&1,1,4,5,8,8,12,19,20,97,112,209\\
31&1,3,5,20,64,81,124,198\\
37&1,1,2,11,21,44,416\\
41&3,4,5,7,23,37,164,253\\
47&2,10,15,469
\end{array}
\]
with final intersection \(\{0,496\}\). Thus one may choose a good place for each of these two entire irreducible parameter fields.

Use prime 37 for both. The respective simple linear residue roots of those two factors are \(s=25\) and \(s=8\); the replay checks degree preservation and nonzero derivative. At either root the two specialized polynomials \(S,A\) retain their full \(P\)-degrees 34 and 33. In particular any actual common \(P\) is algebraic and integral at the chosen place, since at least one such defining polynomial has a unit leading coefficient. The exact residue gcds in \(P\) have ascending lists \((35,1)\) and \((11,1)\), respectively. Thus \(P=2\) in the degree-154 case and \(P=26\) in the degree-496 case, in every residue extension.

The actual \(t,u\) are roots of the monic quadratic \(X^2-sX+P\). They are integral at the same extended place. Its two roots in each residue case are distinct and in the base field; both ordered assignments are checked. In the degree-154 case the assignments are \((t,u)=(15,10),(10,15)\); in the degree-496 case they are \((33,12),(12,33)\). All four scales are nonzero units at their place, and the four initial labels associated with each assignment are checked distinct and nonfixed. The Cramer leading coefficient \(N_4\) is a unit in each assignment, so the actual monic remaining quartic \(N\) has integral coefficients and reduces to the computed monic quartic.

These are complete residue reductions in the fields of the respective irreducible \(s\), not a supposition of integrality for arbitrary real tableau coefficients.

## 6. Degree 154: an exact collision obstruction by adjugates, not by equating residues

The two residue assignments of the degree-154 factor give the following monic quartics \(N\), and the common gcds in the physical clock variable \(X\):
\[
\begin{array}{c|c|c}
(t,u)&N\text{ ascending coefficients}&
\gcd(N,R_f(t,X/t))=\gcd(N,R_r(u,(1-X)/u))\\\hline
15,10&(0,3,27,24,1)&X+3\\
10,15&(18,15,31,9,1)&X+33 .
\end{array}
\]
The repeat polynomial degrees, absence of repeated roots of \(N\), and the displayed gcds are checked exactly. Thus in both residue cases the two physical repeat tests have the **same unique remaining quartic root**.

Merely observing such a collision after reduction would not be a characteristic-zero proof. Instead, consider the two actual multiplication matrices \(M_f,M_r\) for the functions \(R_f(t,X/t), R_r(u,(1-X)/u)\) on the rank-four algebra \(K[X]/(N)\), in its polynomial basis. Their entries are integral at this place, since \(N\) is monic integral and \(t,u\) are units. Monic quotient reduction, matrix operations and adjugates all commute with the residue map.

In the actual chart the four roots of \(N\) are distinct. The two required physical repeats \(a,b\) are **distinct** roots of it, with their respective repeat test vanishing. Over the algebraic closure, multiplication by each function is diagonal in the evaluation basis of the four simple roots. The adjugate of a diagonal matrix has at each diagonal position the product of the other three entries. Thus
\[
                     \operatorname{adj}(M_f)\operatorname{adj}(M_r)=0
\]
in the actual chart: at the \(a\)-position the reverse product includes the distinct zero at \(b\), at the \(b\)-position the forward product includes the zero at \(a\), and at every other position at least one zero is included. This argument also works if either function has further zeros (its adjugate could already be zero). No assertion of uniqueness of the two characteristic-zero roots is needed.

But in either of the checked reductions there is precisely one zero of each function among the four simple roots, and it is the **same** root. Both adjugates have a nonzero coordinate at that root, so their product is a nonzero matrix over the residue algebraic closure. This contradicts reduction of the exact actual zero product. This excludes the entire degree-154 parameter factor without confusing equality modulo a prime with equality in the reals.

## 7. Degree 496: silent-diagonal impossibility for every actual remaining root

At the degree-496 good place, the checker verifies unit leaders of both normalized repeat quartics and exact unique linear gcds with their respective recovered quartic tests. These force the two possible ordered pairs of normalized repeats \((z,w)=(9,20)\) and \((20,9)\), respectively. In each case all six early clocks are distinct and nonfixed in the residue field. Dividing \(N\) by the two forced physical repeat factors leaves the monic two-root hull \(H_{\rm new}\); the Cauchy inverse of the full six-label early hull matches it exactly. Its simple and disjoint root guards are verified.

The resulting data are
\[
\begin{array}{c|c|c|c}
(t,u)&N\text{ ascending}&H_{\rm new}\text{ ascending}&I(e)\text{ ascending}\\\hline
33,12&(15,25,33,0,1)&(10,21,1)&(13,22,25)\\
12,33&(0,16,2,33,1)&(32,14,1)&(23,2,25)
\end{array}
\]
where \(I(e)\) is precisely the paid silent diagonal polynomial (2), constructed with the quotient of \(H_{\rm new}\) by a possible silent root. All actual individual roots of the normalized repeat quartics and of the recovered monic two-root hull are integral at the chosen place, since the respective fixed leaders are units. The coefficient operations and integration denominators through 12 in (2) are integral. The exact resultant of the displayed \(I\) with the entire displayed \(H_{\rm new}\) equals \(22\bmod37\) in both assignments, nonzero.

Thus no possible residue root satisfies the actual silent diagonal. Every actual silent root was integral at one of those two ordered residue assignments, which proves a contradiction to (2). This excludes the degree-496 field completely.

All equal-scale and asymmetric branches of the distinct-half-clock case have now been rejected. Together with the shared-half result, the entire independent-marker zero pooled cubic-head both-repeat chronology is closed. The proof makes no claim about other inlet freshness patterns or other coefficient-domain charts.

The checker uses python-flint for exact arithmetic. The CRT reconstruction is bounded and deterministic, with no dependence on a saved candidate coefficient file. The quotient-field checks and finite-field certificates are rederived in a full replay.

    sha256sum -c SHA256SUMS
    set -o pipefail
    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff -u replay.expected.txt -
