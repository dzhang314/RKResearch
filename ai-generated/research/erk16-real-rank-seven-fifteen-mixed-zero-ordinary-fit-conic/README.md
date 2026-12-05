# A vanishing ordinary fifth seed fit is excluded on fixed nodes and forces a finite moving parameter

Work in the real [original rank-one fourth-surplus fifteen-seed supported-silent chart](../erk16-real-rank-seven-high-offseed-fifteen-mixed-divided-one-live-rank-one-fourth/README.md): strict explicit order 16, width 26, \(f_8=10\), zero first reflected seed, actual \(\dim L_6=7\), the mixed localized extra \(\mathbf h\), and one living offseed support \(p\) with silent supports \(t_1<t<p\) at the same clock \(x\). Use the [last-nonunit reverse theorem](../erk16-real-rank-seven-last-nonunit-offseed-three-late-seeds/README.md), which closes the divided form and forces the mixed seeded support \(s\) to be the first seed after \(p\), with exactly two more original seeds after \(s\). Here \(p\) is physically last among original nonunit living offseed sites.

Let \(J\) be the actual monic fifth seed-trace generator and \(P_0\) the genuine ordinary partner from the invisible fifth fit,
\[
                         b_iJ(c_i)=d_iP_0(c_i)
                              \quad(i\text{ an original seed}).
\]
We examine \(P_0=0\). The following are necessary consequences of that zero fit.

* It cannot occur on a fixed simple Lobatto nine-node hull, or on any earned eight-node scalar hull containing the original unit terminal. This applies in particular to the stated fixed hull branches, including the repeated numerical living clocks when the actual scalar hull is fixed.
* On the genuinely moving four-live right-Radau hull (literal outside silent origin), there are at most 84 complex values of the pencil parameter that could occur. The original first proper living site must follow \(t\), at least six original seeds must follow the second proper living site, and at least ten must follow \(t\). Exactly three ordinary-active seed stages intervene between the second proper outside site and \(p\), with two more after \(p\); no ordinary-active seed occurs before that second proper site. This finite cover is **not** a list of viable parameters, stage arrays, or actual tableaux.

No claim is made for \(P_0\ne0\), unexamined five-live moving hulls, or an unrestricted stage floor.

## 1. The two latest seeded weights yield a conic

Use \(Y=\operatorname{diag}(\mathbf y)\), \(\mathbf y=\mathbf1-\mathbf c\), and \(N=A^{\mathsf T}\). Write \(u=y_p=y_s\ne0\). By the last-nonunit theorem exactly three physical seed rows follow \(p\); they consist of the same-clock seed \(s\) and the two later seeds. Let their reflected clocks in reverse physical order be \(a,r,u\). The original seed clocks are all distinct and \(a\ne0\). In particular the latest seed's ordinary reflected mass is nonzero, since its \(d_i=-y_i^2b_i\ne0\) by strictness.

On these three rows set \(w_i=y_i b_i/d_i\), and rescale by \(-a\) so the first value is one. The exact three-seed calculation in [Sections 1 and 3 of the last-nonunit theorem](../erk16-real-rank-seven-last-nonunit-offseed-three-late-seeds/README.md#3-three-later-seeds-force-a-clock-coincidence) gives the first and second Newton coefficients
\[
                         H=\frac{2}{u-2r},\qquad K=-\frac{3H}{u}.
\]
These denominators are nonzero: the actual identity \(uH=2(1+rH)\) gives \(H(u-2r)=2\), and \(u\ne0\). All calculations use the true \(m\le2\) reflected conditions, not a new reduced tableau.

The support clock has \(J(x)\ne0\) by the nondormant fifth calibration. Because \(P_0=0\), the ordinary fit gives \(b_s=0\), hence the third rescaled \(w\)-value is zero. Its Newton expansion gives
\[
                     1+H(u-a)-\frac{3H}{u}(u-a)(u-r)=0 .
\]
Substitute \(H\) and clear the nonzero denominators. This is exactly
\[
                            3u^2-4u(a+r)+6ar=0. \tag{1}
\]
The second rescaled \(w\)-value is \((u-2a)/(u-2r)\). If zero, then \(a=u/2\) and (1) gives \(u(u-r)=0\), impossible. Thus both of the two latest original seed sites have nonzero reflected ordinary weight. Since \(P_0=0\) gives \(b_iJ(c_i)=0\) on every physical seed, **their actual forward clocks are two distinct roots of \(J\)**. They are nonunit, and neither equals the support clock. The conic (1) alone does not put these two sites on the scalar hull if the original ordinary fit is nonzero.

## 2. Fixed hulls and the direct eight-node contradiction

The fixed nine-node Lobatto hull consists of zero, one and the seven internal roots of the derivative of the degree-eight shifted Legendre polynomial. The actual marked scalar hull contains the support \(x\) as a nonunit root and both of the later \(J\)-roots as distinct nonunit roots, by Section 1. Test (1) on the broader set of one distinguished reflected nonunit node and an unordered pair among the other seven such nodes. There are \(8\binom72=168\) tests; the set includes a possible numerical forward zero, not just physically anchored origins.

The exact split-prime replay checks the seven simple internal roots away from zero and one at each of 1033 and 100483, with a nonzero leading coefficient of the root polynomial. All 168 conic values are nonzero at each prime, with products \(189\) and \(55982\), respectively. The monic root polynomial is integral at these primes, and all its roots reduce distinctly in the fixed splitting fields. Hence a characteristic-zero conic zero would reduce to a checked zero, impossible.

For an earned eight-node scalar hull (including fixed Lobatto eight and fixed right-Radau eight), the zero ordinary fit is impossible directly. All original nonzero ordinary weights are supported on roots of \(J\) or on live offseed nodes, so the distinct numerical support has at most eight nodes and includes the literal terminal at one. Write \(D_7\) for the monic hull of the nonunit weighted nodes (of degree at most seven). The polynomial \((1-X)D_7(X)^2\) of degree at most fifteen vanishes at the entire ordinary support, but has strictly positive integral on \([0,1]\). This contradicts actual ordinary scalar quadrature. This argument tolerates repeated physical clocks and signed weights; it uses no conic arithmetic for the eight-node grids.

## 3. A degree-84 norm on the moving right-Radau family

In the genuinely moving four-live outside-silent case use the actual hull
\[
                G_\eta=K_8+\eta K_7=(X-a_0)(X-b_0)(X-x)J ,
\]
orthogonal through degree six for \(1-X\), with the monic consecutive orthogonal polynomials \(K_7,K_8\). Here \(a_0,b_0\) are the other two proper living clocks in physical order, not the later-seed reflected clocks \(a,r\) of (1). The eight simple roots form the moving set, and \(G_\eta(0)\ne0\) by definition of the moving branch. All three nonunit clocks, including the support \(x\), are distinct and \(J\) is disjoint from them by simplicity.

Reflect each of the eight roots by \(X\mapsto1-X\). Form the product of (1) over a distinguished reflected root \(u\) and an unordered pair \(a,r\) of the other seven. This product is symmetric in the eight roots, hence a polynomial in \(\eta\), with coefficients in the localization of the integers at 4001. The coefficients have no moving denominators, and all the fixed rational coefficients of the monic \(K_7,K_8\) are integral there.

As complex \(|\eta|\to\infty\), seven roots remain bounded near the distinct roots of \(K_7\), while a single root has size \(O(|\eta|)\) by the monic root sum. Reflection has the same growth property. If the large root is the distinguished \(u\), the factor in (1) has growth at most quadratic; there are 21 such factors. If the large root is one of the other pair, the growth is at most linear; there are \(7\cdot6=42\) such factors. All other factors are bounded. Thus the polynomial norm has degree at most \(21\cdot2+42=84\). It is defined by the same symmetric polynomial even at repeated roots.

The exact interpolation gives full degree 84 modulo 4001 and leading residue 3335. Its factor degrees in that residue field are \(1,1,2,4,4,5,5,6,27,29\), all with multiplicity one. In particular the characteristic-zero polynomial is nonzero of degree 84, with unit leading coefficient at 4001. Every real moving zero-fit candidate has a vanishing conic by Section 1, hence its parameter is a root of this polynomial, giving the asserted finite cover.

## 4. The original left and right stops are incompatible with zero fit

Use the two [previously verified degree-210 norms](../erk16-real-rank-seven-high-offseed-fifteen-four-live-moving-order-and-late-seeds/README.md#2-exact-replay-of-the-independent-forward-and-reflected-conditions) of the normalized primitive stops
\[
 \frac{1}{a_0^2}\int_0^{a_0} XJ,\qquad
 \frac{1}{(1-b_0)^2}\int_{b_0}^1(1-X)J.
\]
An actual nonzero proper first clock and a nonunit proper last outside clock have nonzero denominators here. Each norm has full degree 210 modulo 4001, with leading residues 1237 and 1491. Repeating the interpolation and computing the exact gcd with the conic norm gives one for each. Since the proven characteristic-zero degree cap of each norm is attained in this reduction, their leading coefficients are units. A common characteristic-zero root would be integral at 4001 and reduce to a common algebraic residue root, which the gcds exclude.

If the first proper living site \(i_{a_0}\) preceded \(t\), its original true \(XJ\) input would have only silent contributions, with the literal zero masked. The four outside silent-axis advances are quiet there by \(F_6\), and the \(t_1\) tap vanishes by the genuine supported silent \(\mathbf h\)-null advance in quiet \(F_7\). No other original live offseed input can occur before the first proper row; the true \(XJ\) error is quiet. Thus the first normalized left stop is zero, contradicting the conic norm. Hence \(t<i_{a_0}\). The [exact nine-late early-tap exclusion](../erk16-real-rank-seven-high-offseed-fifteen-four-live-moving-nine-early-tap/README.md) rules out exactly nine later seeds when \(t<i_{a_0}\), and the [eight-late moving exclusion](../erk16-real-rank-seven-high-offseed-fifteen-four-live-moving-eight-late-excluded/README.md) rules out fewer. Thus here at least ten seeds follow \(t\).

The second proper living site \(i_{b_0}\) is outside the support, and \(p\) is physically the last nonunit living offseed site by the last-nonunit theorem. If at most five original seeds followed \(i_{b_0}\), the five original moments \(NC^k\mathbf d\in L_{k+2}\subseteq P\), \(0\le k\le4\), would vanish at that outside column and give zero taps from every later original seed by distinct-node interpolation. The genuine \(N\mathbf h\in P\) then gives \(h_p a_{p,i_{b_0}}=0\) there, since \(p\) is the only later supported offseed site, so its tap also vanishes. Now the original degree-six reflected law for \((1-X)J\) has zero defect at this outside column. The seed inputs vanish because \(P_0=0\); the only later proper offseed input was \(p\) whose tap is zero, and the true terminal input is masked. Thus the second normalized right stop is zero, contradicting its conic gcd. This proves at least six later seeds at \(i_{b_0}\), and precisely three later than \(p\) are already known. Hence at least three original seeds intervene between \(i_{b_0}\) and \(p\).

The remaining finite moving zero-fit cover is not excluded here. The ordinary nonzero-fit chart and unrelated ranks are also outside this result.

## 5. Exactly three active seeded stages intervene before the support

In fact the remaining moving zero-fit cover has a stricter physical order than Section 4 indicates. All later nonunit ordinary-weight inputs into the second proper outside column \(i_{b_0}\) come from the supported living site \(p\), the two last seeded \(J\)-roots of Section 1, and any ordinary-active seed rows strictly between \(i_{b_0}\) and \(p\). This uses the already proved exact three seed rows after \(p\), the zero weight at \(s\), and the fact that \(p\) is the original last nonunit living offseed site. Every nonzero ordinary-weight seed lies at a \(J\)-root; hence at most three such seed rows can intervene, since the original numerical seed labels are distinct and the quintic \(J\) has five simple roots.

Suppose at most two intervene. Choose two distinct reflected roots \(z_1,z_2\) among the five moving roots remaining after removing \(u,a,r\); omit \(y_{i_{b_0}}\) from this choice. Include the reflected clocks of every actual intervening nonzero-weight seed, padding by arbitrary unused allowed roots if necessary. Padding is harmless, since additional zeros at input clocks that are not used by the original row do not alter any of its zero taps. There are always four remaining choices after omitting the receiving clock.

Write \(B=y_{i_{b_0}}\ne0\). The degree-six scalar input
\[
 Q(Y)=Y(Y-u)(Y-a)(Y-r)(Y-z_1)(Y-z_2)
\]
vanishes on every original later nonzero-weight stage, including unit-clock stages by the leading \(Y\). The true reflected degree-six residual is in \(L_6=P=D_6+\mathbb R\mathbf h\) and hence zero at the outside receiving index \(i_{b_0}\). Its exact primitive there gives \(\int_0^B Q=0\), since the actual receiving weight is nonzero. After dividing by \(B^2\) by the substitution \(Y=Bt\), this is the polynomial condition
\[
                 \int_0^1 t(Bt-u)(Bt-a)(Bt-r)(Bt-z_1)(Bt-z_2)\,dt=0. \tag{2}
\]
It is important that masks are imposed on the actual later **ordinary** donors, not all quadratic seed sites; the other later seed weights vanish by the original zero fit.

For each of the ten conic parameter factors from Section 3, the exact checker constructs the field of one parameter root and verifies the reflected moving root polynomial is simple. From its factor degrees, their least common multiple gives a finite splitting extension over that field. In this extension all eight reflected roots are explicitly recovered, and the unique distinguished conic root and its unordered pair are recovered by direct testing; uniqueness is verified, not assumed. Every other parameter root of the same irreducible factor is conjugate to the tested one. Among the five remaining roots there are five choices of \(B\) and six unordered choices of the two distinct masks from the other four. All 30 values of (2) are nonzero in every one of the ten fields (the replay checks a total of 300 values). This exhausts every possible physical assignment; it does not require \(a_0,b_0\) or the remaining individual \(J\)-roots to be fixed by the parameter field's Frobenius. Conic parameters are integral at 4001 by the full degree 84 and leading unit. Their monic moving roots are integral too. The normalized expression (2) is polynomial in those roots with only the fixed unit integral denominators, so a characteristic-zero zero would reduce to one of the forbidden values. This excludes the at-most-two intervening active-seed case.

Consequently all three other \(J\)-roots occur as original nonzero-weight seed rows strictly between \(i_{b_0}\) and \(p\); the two remaining \(J\)-root rows are precisely the nonzero-weight seeds after \(p\). In particular the first and second proper outside living sites \(i_{a_0},i_{b_0}\) are the first two **physical ordinary-active** rows in this moving zero-fit case. This exact consequence narrows the finite cover but does not assert that any such chronology is viable.
