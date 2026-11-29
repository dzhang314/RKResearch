# No shared reverse root with a pure cubic mixed numerator, in any silent placement

In the real strict ten-stage order-eight SDIRK one-dirty-first, nine-distinct, reverse-live chart, take \(\deg T=2,\deg S=3\). **A shared root is impossible**, at every actual silent placement. The previous [two-common-root exclusion](../sdirk-eight-quadratic-pure-cubic-two-shared-all-placements/README.md) treats \(T\mid S\); this packet excludes exactly one common root, including a repeated root of \(T\) there. The [entire actual-eighth placement](../sdirk-eight-silent-eighth-entire-arithmetic-closed/PLACEMENT.md) was separately excluded, so the terminal sieve here treats \(\zeta=2,\ldots,7\), with **ordinarily active eighth**. These conclusions extend to every characteristic-zero field. Coprime \(S,T\) at \(\zeta=2,\ldots,7\), larger mixed degrees, and other clock or support patterns are not excluded by this result. The real global stage interval is still **10–11**.

## Actual root and two literal heads, with no continuation at the hole

Physical first is the only nonzero quadratic defect and is ordinarily and reversely silent. The nine later clocks are distinct; eight are ordinarily active and the other \(\zeta\) is actually reverse-live. The [nine-site numerator reduction](../sdirk-eight-silent-one-nine-site-pade/README.md) gives \(S=L_3\) after common scaling, \(L_j\) denoting shifted monic Legendre. The common root \(r\) is either \(1/2\) or \((5+w)/10\) with \(w^2=15\). The two real noncentral roots are the two embeddings of this same coefficient field. Similarly the front uses \(v^2=2\). Working over \(K=\mathbb Q(v,w)\) (or \(\mathbb Q(v)\) at the central root) covers every embedding; the two quadratic fields are disjoint. No sign or ordering is needed.

Write \(Q=L_3/(X-r)\) and \(T=(X-r)L\) with \(\deg L=1\). The [low-degree cofactor](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-cubic-silent8-closed/README.md#signed-low-degree-cofactor-valid-at-shared-roots), proved before specializing the silent placement, is
\[
 \tau^2D_8=T^2L_4+S R_3,\quad \deg R_3\le3,\quad
 b_i h_iD'_8(c_i)=\mu T(c_i),\qquad \tau=[X^2]T\ne0 .
\]
Thus \(r\) is a *physical ordinary clock* and its true amplitude is zero by the nonzero ordinary weight and simple nodal derivative. It is not the extra reverse-live site. On every other later stage \(L(c_i)\ne0\) and \(h_i=Q(c_i)/L(c_i)\): any root of \(T\) at a nonfirst physical site has to be a root of \(S\) by \(S(c_i)=T(c_i)h_i\), and there is only the one common root. No condition on \(L(r)\) is imposed. At a genuine ordinary nonhole \(Q(c_i)\ne0\) by the signed equation. Physical early clocks \(a=gA,b=gB\) have nonzero actual amplitudes, and the ordinary terminal and penultimate \(x,c\) have nonzero reverse reads. These four pegs cannot be the hole; \(Q\) is nonzero there even when an early peg is the reverse-live \(\zeta\).

For normalized clock \(Y=X/g\), the affine \(\Lambda(Y)=L(gY)\) is determined by the original two literal reads: interpolate \(Q(gA)/h_a,\ Q(gB)/h_b\) at \(A,B\). Here \((A,B,m)=(2+v,2-v,0)\) or \((2+v,3+2v,(1+3v)/2)\), \(h_a=(A-1)/2,\ h_b=(B-1-m)/2\). Let \(H_4(Y)\) be the true fourth response and \(E_2(Y)=(Y-A)(Y-B)\). Define
\[
 F(g,Y)=\{\Lambda(Y)H_4(Y)-Q(gY)\}/E_2(Y).
\]
This is an *exact* polynomial of bidegree (2,2) in \((g,Y)\). It applies at the actual fourth \(s=c_4/g\) only if fourth is not the hole.

The [pure-four basis](../../lower-bounds/characteristic-zero/sdirk_saturated_weighted_mirror_duality_20261123.md) restricts to the span of \(h,Ch,L_4(c)\) on the later rows. Multiplying a dependence by \(T\) at the nine distinct sites gives \(dTL_4+(\alpha+\beta X)L_3=0\); degrees six versus at most four force independence without division at a hole. Hence the [two physical fifth tap equations](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth) apply independently of the silent position:
\[
 E_\nu\{h_5-H_4(y)\}+(y-A)(y-B)(y-s)P_\nu=0,\qquad \nu=A,\tau .
\]
Here \(y=c_5/g\); neither amplitude slope \(E_\nu\) is inverted.

## Fourth- and fifth-hole exceptions are excluded over the original field

* If fourth is the hole, \(H_4(s)=0,\ g=r/s\), with \(s\ne0\) since \(H_4(0)\ne0\). Fifth is not the hole. Insert its \(h_5=Q(gy)/\Lambda(y)\); remove the true pad \(E_2(y)\), obtaining \((y-s)P_\nu\Lambda(y)-E_\nu F(g,y)\). Clear the fixed power of \(s\) needed to substitute \(g=r/s\). Modulo the monic cubic for \(H_4(s)\) the two parents have \(y\)-grade three. Their fixed (3,3) Sylvester is a **unit** in the *entire* source algebra \(K[s]/H_4\): its resultant with the cubic is a nonzero original \(K\)-scalar. No irreducibility of the cubic is assumed.
* If fifth is the hole, \(y=r/g,\ h_5=0\); fourth is ordinary or reverse-live but is *not* the hole and obeys \(F(g,s)=0\). Set \((y-A)(y-B)(y-s)P_\nu-E_\nu H_4(y)=0\) at \(y=r/g\), clearing only powers of the actual strict \(g\). The two fixed fourth resultants have degree 22 in \(g\), and their original-field gcd is **exactly \(g^2\)** for each front/root family. Thus there is no nonzero diagonal.
* The remaining physical hole is 6, 7 or 8. Both fourth and fifth are genuine nonholes. Put
\[
       B_\nu=P_\nu\Lambda(y)-E_\nu
                  \frac{F(g,y)-F(g,s)}{y-s}.
\]
These are quadratic in \(y\). Necessity follows by multiplying the tap by \(\Lambda(y)\), using the true fourth \(F(g,s)=0\), and dividing the actual fifth's *distinct* clock pads. The divided difference itself is a polynomial identity. No relation \(F(g,s)=0\) was used in the previous fourth-hole case.

Every genuine diagonal is a root of \(N_{\rm raw}=\operatorname{Res}_s(F,\operatorname{Res}_y(B_A,B_\tau))\), using fixed source grades: (2,2) in \(y\), then (2,9) for star or (2,11) for arithmetic in \(s\). Actual degrees in \(g\) are 66 and 70. A common finite root annihilates the fixed Sylvester even when a leading coefficient drops at the physical point. Factor removal in the source is allowed only for \(g\), \(a-r,b-r,Q(a),Q(b)\), the nonzero slope of \(\Lambda\), \(x-r,Q(x),x-a,x-b\), and \(\operatorname{Res}_Y(\Lambda(Y),Q(gY))\). The last is an actual unit because otherwise \(L\) would share the *second* root of \(S\); both participating leading coefficients are truly nonzero. The source lists the factors actually present and multiplies back every division; a subsequent squarefree part loses no roots. The final monic \(N\) has degree **31 (star)** or **36 (arithmetic)**. In particular the two arithmetic diagonal factors on which an additional shared Gaussian fifth could produce spurious zero pivots are removed in the characteristic-zero polynomial, not deleted at a prime.

## A monic cubic for the actual penultimate, with four possible early masks

By the separate actual-eighth theorem the remaining \(\zeta\) lies in \(2,\ldots,7\). At least three of actual clocks \(a,b,q=gs,q_5=gy\) are ordinary. Since the hole is later, choose one of the four three-clock subsets that is genuinely ordinary; include the terminal \(x=1-g\). All four resulting pegs \(e\) are distinct ordinary nonholes with \(Q(e)\ne0\); no single guessed set of ordinary clocks is imposed globally.

Divide the cofactor by the *known polynomial* \(X-r\), writing \(D_7=D_8/(X-r)\):
\[
         \tau^2D_7=(X-r)L(X)^2L_4(X)+Q(X)R_3(X).
\]
The four known pegs determine \(R_3(e)=-(e-r)L(e)^2L_4(e)/Q(e)\), hence a unique cubic interpolant. Remove their four true linear factors from the degree-seven right-hand side, and call the resulting cubic \(U(X)\). Its leading coefficient is \(\tau^2\ne0\). The actual \(c=c_9\) is an ordinary nonhole distinct from all four pegs, so \(U(c)=0\). The ordinarily active \(d=c_8\) is either the true hole \(r\), with \(h(d)=0\), or an ordinary nonhole distinct from the pegs, with \(U(d)=0\) and \(h(d)=Q(d)/L(d)\). These cases are kept separate.

The [actual ordinary eighth rear comparisons](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quartic23-closed/README.md#two-exact-rear-comparisons) constrain amplitudes, not numerator degrees. With \(u=(x-c)/g,\ k=1+2u-u^2\), the **star** rear has \(d=x-g(2-u)\) and
\[
               (2-u)h(c)-u h(d)+(2u-2)k h(x)=0 .
\]
The **arithmetic** rear has \(d=x-2gu\), \(H_r=-2+u+4u^2-u^3,\ J_r=2+3u-12u^2+4u^3\), and
\[
               H_r h(d)+2J_rh(c)-kJ_r h(x)=0 .
\]
Insert the nonhole amplitudes at \(c,x\). For nonhole eighth use \(Q(d)/L(d)\); for hole eighth insert the actual zero and \(d=r\), never a continued value at \(r\). Clear only the corresponding true nonhole denominators to form \(V(c)=0\). Neither \(H_r\), \(J_r\), nor \(u-1,u-2\) is divided. The three necessary terminal polynomials are then \(U(c)\), either \(U(d(c))\) or \(d(c)-r\), and \(V(c)\).

## Why all unknowns can be reduced, including possible degree loss

Fix the proved place \(p=1129,\ v=406,\ w=273\), or \(p=719,\ v=395,\ w=206\). Any characteristic-zero physical solution embeds its algebraic constants at this place. Since \(N\) is monic and all source denominators are units, \(g\) is algebraic and integral. All factors of the full squarefree \(N\bmod p\), with its actual degree, are retained. At every one, the actual fourth polynomial \(F\) has its full degree two and unit leading coefficient, hence a physical \(s\) is integral; take every geometric root also satisfying the degree-9/11 intermediate parent. At each such fourth at least one of \(B_A,B_\tau\) retains nominal degree two, hence a physical \(y\) is integral; take all their joint roots with multiplicity accounted for. No numerical rank or irreducibility of a source fiber is assumed.

For a degree-\(n\) residue diagonal factor, \(\mathbb F_{p^{4n}}\) contains all these fourth/fifth roots, since both successive degrees are at most two. A single root of that factor suffices by Frobenius symmetry; the replay also checks the degree and number of roots of each geometric gcd. **Every one of the four candidate ordinary masks** at every surviving triple has distinct fourth/terminal pegs and nonzero \(Q\)-values in the selected residue fields. Thus all source interpolation denominators are units and the reconstructed cubic has its genuine degree three with unit leading coefficient. The true \(c\) would be integral as well. We never discard a supposed physical solution solely because a reduced pivot vanishes.

All three terminal polynomials have no common root, in both rear types and both hole statuses for every mask. The source selects \(m\in\{0,1,2,3\}\) such that multiplication by \(U(d)+mV\), or \((d-r)+mV\), has nonzero 3-by-3 determinant on the actual quotient by \(U(c)\). A common physical root would preclude every such unit; the chosen \(m\) need not be uniform. Four masks and four rear/status alternatives give 16 tests per complete diagonal/fourth/fifth representative. The four front/root families each have 46 weighted head triples at both places.

For a compact [stock Lean receipt](../../lean/RKCert/ReviewedNative/SDIRK8PureCubicOneSharedAllPlacements.lean), take the actual finite-field norms of those determinants. For each irreducible diagonal factor multiply all the norms of its complete tests and combine the scalar residues by CRT. The source verifies the resulting polynomial is a unit on the **whole** degree-31/36 diagonal algebra. The four coefficient-packed Bézout identities, with no-carry, degree and leading checks, replay on Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The source gives the root enumeration, original-field identities, and actual tableau bridge; this is not a single native formalization of them.

Run **rear.py** with python-flint 0.9.0 for the source and both complete places. **direct.py** independently interpolates the complete small fifth polynomials from literal predecessor moments evaluated at trial amplitudes zero and one at \(p=719\), rebuilds \(N\), and uses a different cubic interpolation order plus direct polynomial gcds for all terminal tests. Neither source resultants nor stored head polynomials are used for this independent finite pass. Optional --graph DIR selects the original fifth-graph helper location in an out-of-tree checkout.
