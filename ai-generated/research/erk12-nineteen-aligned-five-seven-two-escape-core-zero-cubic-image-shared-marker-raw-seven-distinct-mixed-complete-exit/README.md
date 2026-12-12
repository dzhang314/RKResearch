# The distinct mixed eighth/ninth pair is impossible in the shared-affine six-quiet core

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock six-quiet core with \(Bv=0,\lambda=\mu=0\) and a nonzero affine terminal marker sharing an interior fixed host, suppose 7 is raw. The eighth and ninth stages cannot be the mixed pair at distinct clocks. By the [clean-seventh exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-complete-exit/README.md) and the earlier chronology reductions, the only remaining prefix in this **particular** core is raw7, raw8 and clean9, with \(X_8=X_9\ne0\). The unrestricted real ERK12 interval remains **19–20**. This is exact original-tableau arithmetic, not native Lean.

## 1. Three scalar equations with only the earned frame divisors

Use the [distinct mixed reconstruction](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-raw-seven-distinct-mixed-clock-recovery/README.md). Write \(t=c_3\), \(a\) for the clean clock of the eighth/ninth mixed pair, \(y=X_{10}\) for the next clean clock, and \(b=-B_0(a,y)/B_1(a,y)\) for its raw member. The guard \(B_1\ne0\) was proved for the entire actual chart, including \(a=7/3\). The original adjacent tap vanishes, so the two physical orderings agree after interchanging those rows and columns. The harmonic clock sum and product \(e,h\) and \(q_2=4-2e+h\) are the original rational formulas of that packet. No root has been substituted for the entire quadratic harmonic pair.

Put \(P(X)=D_5(X)/(X-\eta)\), \(T(x)=3x^2-15x+20\) and \(J_2(x)=x^2-6x+10\). The two original clean markers give
\[
 K=\frac{8P(ta)-a^2T(a)P(2t)}{a-2}=0,\qquad
 R_0=8[(a^2-10a+20)y+4a^2-10a]P(ty)-y^3T(a)J_2(y)P(2t)=0.
\]
The first has the verified exact factor \(a-2\) on division as displayed. The second has an exact factor \(y-2\), and \(R_0/(y-2)\) at \(y=a\) is \(aJ_2(a)K\). Therefore
\[
                 R=\frac{R_0/(y-2)-aJ_2(a)K}{y-a}=0
\]
is necessary at the actual clean \(y\ne a,2,0\).

The original raw marker gives the third equation. In normalized coordinates write its cubic as \(L(X)+(X-1)(X-2)(u+vX)\), where \(L\) is affine and fixed by the original raw stages at 1 and 2. At the two harmonic clocks \(W_h(X)=X^2(X-1)(3X-7)/3\). Their marker identities give a congruence
\[
 X(X-2)(u+vX)\equiv H_2(X)\pmod{X^2-eX+h}.
\]
The true \(H_2\) is the negative quotient of the original marker \(F(tX)-\nu(X-\theta)W_h(X)-f(X)L(X)\) by \(X(X-1)(X-2)\), with \(F(X)=X D_5(X)\), \(f(X)=X^2(2-X)\), \(\theta=\eta/t\), and \(\nu=-3t^2P(2t)/2\). These three exact factors are justified by the original values at \(0,1,2\). The multiplier in the congruence has norm \(hq_2\ne0\). The replay uses the resulting original cubic, with \(W(b)=W_0(b,V_b)\), in the raw marker at \(b\). It leaves \(tb-\eta\) undivided rather than presuming the raw label is not the host.

Equivalently divide the raw equation by the true nonzero \(t\) before clearing denominators, and use the coefficient profiles \(tX\) and \(-\eta\) of \(tX-\eta\) with each monomial of \(P(tX)\). The common denominator after the harmonic reconstruction is proportional to \(a(a-2)^4\), while the common numerator factor is
\[
 (b-2)(a-2)^2\,[V_b-f(b)]/b .
\]
Each factor is nonzero at the actual raw label. After substituting \(b=-B_0/B_1\), the remaining common factor is \(a-2\), also nonzero. This gives one actual polynomial \(M(t,a,y)=0\), of degrees \((5,9,11)\) in \((t,y,a)\).

## 2. True projection and guarded content

For \(a=4\) use the true cubic \(K\) and the original \(R,M\) before any quartic pseudodivision. Their \(y\)-projections have a unit leading coefficient and constant common gcd at the indicated host places. This excludes that exact degree-loss branch.

Otherwise reduce \(M\) in \(t\) by the quartic \(K\). The coefficient content of its pseudoremainder is proportional to
\[
 a^3(a-2)(y-a)[(a-3)y-4a+10][(a-2)y-a].
\]
The first three factors are nonzero by the old guards. The exact verification using the recovered \(b=-B_0/B_1\) shows that either final factor would make \(b=a\); neither can vanish in the distinct chart. Thus the degree-at-most-three quotient \(M_{\rm red}\) is a true consequence. Compute
\[
 D=\operatorname{Res}_t(K,R),\qquad
 E=\frac{\operatorname{Res}_t(K,M_{\rm red})}{a^4(a-4)^6}.
\]
The last division is exact and guarded. Their degrees in \((y,a)\) are \((12,16)\) and \((24,39)\).

The exact \(\operatorname{Res}_y(D,E)\) has degree 852 in \(a\). Over the nonmidpoint quartic coefficient field its Sylvester degree bound is \(24\cdot16+12\cdot39=852\). The replay determines it by 853 exact integer evaluations in the quartic ring, using exact subresultant divisions. When either specialized degree drops, the homogeneous resultant uses the appropriate power of the other leader; a drop of both degrees gives zero. The integral coefficient polynomials are reconstructed by divided forward differences, with two further evaluations checked. At each chosen host place above 1697, the exact projection reduces to the independently evaluated residue resultant with the same full degree.

Its degree-259 artifact divisor is
\[
 a^{112}(a-1)^3(a-4)^8(2a-5)^{64}
 (5a^2-28a+40)^{32}(3a^2-6a-4)^4 .
\]
The roots \(a=0,4\) are already handled and \(5a^2-28a+40>0\). At \(a=1\), the true common \(y\)-factor is \((y-1)(y+1)(y-3)\); \(y=1\) is old, while both \(y=-1,3\) give the forbidden old raw clock \(b=1\) exactly. At \(a=5/2\) the true factor is \(y^4\), also old. In each case the exact factor divides both projections and the residue gcd with a unit leader shows there is no other finite \(y\).

At \(3a^2-6a-4=0\) the exact cubic
\[
 y^3+(a-4)y^2+(10/3-2a)y+4/3-2a/3
\]
divides \(D,E\) and is their entire common factor by the finite residue checks. In this Newton fiber, \(K,R,M\) vanish at the exact \(t=0\) witness on that cubic. At both possible \(a\) residues, 818 and 881, the six cubic \(y\) conjugates give the original \(t\)-gcd exactly \(t\), with unit quartic leader in \(K\). An actual distinct integral \(t\) would give a degree-two common divisor after reduction. It follows that \(t=0\) exactly, contrary to the inlet guard.

## 3. Exact virtual-clean witnesses and the actual clean eleventh

Let \(Q(a,y)=3ay-8a-8y+20\). The exact \(\operatorname{Res}_y(D,Q)\), after its explicit old factors \((3a^2-6a-4)(2a-5)^4(5a^2-28a+40)^4\), gives a degree-14 polynomial. It is square-free at the selected place and disjoint from the artifact divisor. To justify its removal, take any root in the exact coefficient field. The unit leader and linear \(y\)-gcd give a finite common exact \(\widehat y\) of \(D,Q\). The residue checks verify the original frame guards and identify its residue with the same \(D,E\) linear gcd. On \(Q=0\) the verified linear grade equation for \(b\) gives \(b=\widehat y\); the amplitude formula then gives \(V_b=0\) exactly. This virtual witness violates the actual raw guard, not a residue-only guard. It is a witness of the projection: \(D=0\) gives a finite common \(t\) of \(K,R\), and \(Q=0\) makes the two clean \(F_+\) slopes agree, so the clean driver at \(\widehat y\) is the base \(W_0(\widehat y,0)\). The polynomial \(M\) at the virtual \(V_b=0,b=\widehat y\) is then precisely the clean marker equation already given by \(R=K=0\), with no division by \(t\) or \(P(2t)\) at this witness. Its content divisors are units, so \(E(\widehat y)=0\). This proves exact divisibility of the scale projection by the square-free degree-14 factor. At an actual scale in that factor, the unit leaders and linear common gcd identify the physical \(y\) with the exact zero-amplitude witness, an impossibility.

The remaining exact scale polynomial has degree 579, with unit leader and square-free disjoint reduction. For the rational midpoint use \(\eta\mapsto849\pmod{1697}\). For the four other hosts use the same place \(\eta\mapsto216\) of their irreducible abstract quartic field. Their real coefficient embeddings all transport to that field. At all 579 residue conjugates for each place, the actual \(D\) has unit degree-12 leader and its common gcd with \(E\) is linear, earning integrality of \(y\); \(K\) then has unit quartic leader in \(t\). The three actual \(t\) equations \(K,R,M\) have constant gcd in 459 cases, and linear gcd in 120. In the latter, the original raw clock, harmonic sum and product, and the clean10 driver are recovered with true unit denominators. The replay checks the original raw marker and clean10 compatibility.

The four actual early clean clocks \(0,2t,at,yt\) then determine a monic quadratic for clean11 and clean12 by the [exact Cauchy condition](../erk12-nineteen-aligned-five-seven-two-escape-six-dirty-marker-census/README.md#6-exact-early-hull-remainder-condition-for-the-shared-marker). Its reconstruction determinant is a unit in every remaining field. To evaluate the actual clean11 row, retain the two distinct old harmonic donors as the two coordinates on \(1,X\) in their monic quadratic, solve only the original five old paid columns, and test the four-by-four augmented determinant on the three genuine added donors. Its gcd with the clean-clock quadratic is constant in every case. This excludes the physical clean11 without any integrality hypothesis on unknown taps, and completes the distinct mixed-pair exclusion at all five hosts.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
