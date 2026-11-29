# A three-clock entrance identity and the zero-multiplier eigenline

Work over a characteristic-zero field (in particular over the reals). In the [adjacent eigenline chart](../erk10-adjacent-eigenline-dual/README.md), this packet treats the **identically zero** multiplier in the [terminal relation](../erk10-adjacent-eigenline-coprime/README.md), not its nonzero common-linear-factor alternatives. Put \(H=XL,\ L=42X^4-84X^3+56X^2-14X+1\). The \(Q=0\) alternative requires \(H(c)=\alpha s\) on all eleven nonterminal live positions \(N=\{1,4,\ldots,13\}\). Its only survivor below has \(\alpha=0\), an **interior root** \(\theta\) of \(L\) with four physical rows and genuinely three-dimensional local columns \(1,s,p\), three other interior Lobatto pairs, and the singleton origin. The \(Q=0,\alpha\ne0\) exterior-eigenclock and \(Q=0,\alpha=0,\theta=0\) origin-eigenclock cases both close, as does the smaller local-rank interior case. The surviving four-row case is **not** excluded, nor is the general 14-stage chart.

## 1. Three active nonzero clocks, with no rational-profile hypothesis

On consecutive sites of a chronological bank suppose the same strictly lower matrix takes normalized input \(1\) to an affine error, and inputs \(r,Xr,X^2r,X^3r\) to \(X^{j+1}r/(j+2)\) modulo (a possibly different) affine error, \(j=0,1,2,3\). These are the \(h=3\) tests; \(r_i\) need not be known as a function of the clock. If its first three sites \(x,y,t\) are nonzero and pairwise distinct and all three \(r_i\ne0\), then
\[
                 \boxed{t(x^2-4xy+y^2)+xy(x+y)=0.}                    \tag{1}
\]
In particular the first three sites **cannot** be any three distinct roots of \(L\).

Indeed for \(D=(Z-x)(Z-y)(Z-t)\), put \(M_j=\sum_{\xi=x,y,t}r_\xi\,\xi^j/D'(\xi)\): here these are the **literal three numerical sites**, not a four-pole representation. Taking the third divided difference in the sense of the three-point weights \(1/D'(\xi)\) (the ordinary *second* divided difference) kills all affine errors. The first pure test makes the two incoming weights sum to zero, so they are \(V/D_2'(\xi)\) on \(x,y\), with \(D_2=(Z-x)(Z-y)\). The four remaining tests give
\[
               (j+2-S)M_{j+1}=(j+2)tM_j,\qquad 0\le j\le3,\quad S=1/V .
\]
A zero \(V\) would kill the first three positive moments of three distinct nonzero sites, impossible. Since \(t\ne0\), solving backwards gives
\(M_j\propto(j+1)!\,t^j\prod_{i=j+2}^5(i-S)\). In particular \(M_4\ne0\), and \(S=5\) would kill \(M_0,M_1,M_2\), impossible; \(S\ne0\) by construction.

Write \(D=\sum D_iZ^i\). The two literal cubic-hull equations \(\sum_iD_iM_i=\sum_iD_iM_{i+1}=0\), after removing the nonzero common scale and respectively \(-St(S-5),2St^2\), become
\[
 f=0,\quad f+dS+e=0,
\]
where \(f=xyS^2+[2t(x+y)-7xy]S+6t^2-8t(x+y)+12xy\),
\(d=t(x+y)-2xy,\ e=6t^2-7t(x+y)+8xy\). Subtract, then take
\[
 d^2f-[xy\,dS+(2t(x+y)-7xy)d-xy\,e]\,(dS+e).
\]
This equals \(-6t(x-t)(y-t)\) times the left of (1). Thus the singular cases \(d=0\) or \(e=0\) are not divided away.

For three distinct roots let \(w\) be the fourth root. The product \(42tw\) times (1)'s left is
\(T(t,w)=42t^2w(2-t-w)^2+2-7t-w\), since \(x+y=2-t-w\), \(xy=1/(42tw)\). With \(D_*(w,t)=(L(w)-L(t))/(w-t)\), the remainder of \(\operatorname{Res}_w(D_*,T)\) modulo \(L(t)\) is \(24696(8t-7)(22t^2-16t+1)\); its resultant with \(L(t)\) is the nonzero integer \(67243024394034260115456\). Independently, modulo 37 the leading coefficient of \(L\) stays nonzero and its four distinct roots are \(6,8,30,32\). For each possible \(t\) and unordered other pair the twelve residues of (1)'s left are \(5,5,35,31,12,14,21,35,24,22,35,35\). This is not an inference from failure to find a finite-field tableau: the product over all twelve choices is a symmetric polynomial of the four roots, lies in \(\mathbb Z[1/42]\) by elementary symmetric polynomials, and has nonzero reduction at 37. Consequently its characteristic-zero value is nonzero in every splitting field. The [exact replay](replay.py) independently expands the two hulls, the identity and both algebraic root checks. The [stock Lean receipt](../../lean/RKCert/ReviewedNative/ERK10AdjacentEigenlineThreeSite.lean) checks the division-free discriminator over commutative rings and all four split roots and all triples modulo 37 on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1.

## 2. Every interior clock must read each other interior clock

At any nonterminal row with \(s=0\), \(H(c)=0\). If \(\alpha=0\) all \(N\)-clocks are roots of \(H\). If \(\alpha\ne0\), then \(\theta\) is not a root of \(H\) and **every** nonterminal row at \(\theta\) has the same nonzero \(s=\sigma\); \(bs=0\) cancels this block's ordinary mass. In either case the ordinary six-site floor and terminal value \(b_{14}=1/30\) imply that the origin and all four interior \(L\)-roots have nonzero ordinary masses, those of the fixed six-site Lobatto rule. For example the nonvanishing also follows by applying the six-site support floor if one of these masses were zero. The pure \(bp\) has six zero clock moments, so its pool vanishes at **every** label, of which at most six occur in \(N\). These facts do not assert that individual weights are positive.

For \(a\) a root of \(L\), start with the old degree-four polynomial \(R_a=H/(X-a)\). Subtract its values on the two ghosts using the separate genuine indicators; if \(\alpha\ne0\), also subtract \(R_a(\theta)s/\sigma\). The resulting grade-four input \(K_a\), model \(R_a\), has true support only on the nonterminal \(a\)-fibre and the terminal. Its nonterminal entry there is the same nonzero \(H'(a)\). For two interior roots \(a,v\), possibly equal,
\[
         \sum_{i\in v} b_i(AK_a)_i=\rho_v \,(JR_a)(v)\ne0.             \tag{2}
\]
Here \(\rho_v\) is the ordinary pool. The actual grade-five error of \(AK_a\) has live form \(\lambda s+pT(c)\) with \(T\) affine. It vanishes after pooling at \(v\) by \(bs=0\) locally and the just-proved zero local \(bp\). Nonvanishing of \(JR_a(v)\) is the [exact root-primitive norm](../erk10-adjacent-invisible-root-fibres/README.md#3-exact-scalar-receipts-and-coefficient-scope); its scalar certificate is independent of which low pure room produced the mask. Strictness in (2) forces a literal nonzero tap from an earlier \(a\)-row to a later \(v\)-row. In particular each interior root requires at least two physical occurrences; whenever two labels have two occurrences each, the intervals of those pairs overlap (both directed reads are required).

On a two-row interior block away from \(\theta\), \(p\) is nonzero at its first row: the same genuine formula for \(AK_a\) there reads \(0=(JR_a)(a)+p_iT(a)\). The second \(p\) is nonzero because the local \(bp\)-pool is zero, and the two amplitudes cannot agree since the ordinary mass is nonzero.

## 3. The exterior or origin carrier leaves exactly four complete pairs

For \(\alpha\ne0\), one origin, four interior pairs and at least two exterior carriers already exhaust the eleven nonterminal physical rows. There are exactly two equal nonzero \(s\)'s and opposing weights. Their \(p\)'s agree by \(bsp=0\) and can be cleared by a shift \(p\mapsto p+\lambda s\). For \(\alpha=0,\theta=0\), the old origin has \(s_1=0\), so two extra carriers are required at zero because \(bs=0\). Again exactly eight interior rows and two uniform opposing carriers remain, and their \(p\)'s can be cleared.

In either case \(V_1=Kbs\), hence the last carrier is row 13. Indeed on \(N\), \(E_7\) contains \(\mathcal P_{\le7}+sK+p\mathcal P_{\le3}\), annihilated by \(bs\). Its old polynomial values span all ordinary clock functions (six labels in the exterior case, five in the origin case). The four interior pairs each have unequal \(p\)'s, so \(p\mathcal P_{\le3}\) adds four independent local variations. In the origin case \(s\) adds a fifth at the origin triple; in the exterior case ten dimensions are already present. This is the full rank ten on \(N\); \(e_{14}\) and both ghosts are available separately and are annihilated by \(bs\). The actual true reverse seed is nonzero at 13.

Erase the earlier carrier \(i\) from inputs \(X^k\) and \(p\) just as in the [coprime entrance](../erk10-adjacent-eigenline-coprime/README.md#3-lower-order-banks-on-actual-singleton-rows): subtract \(\theta^k s/s_i\) from each ghost-corrected power; these actual inputs cost grade four and agree with the uncorrected inputs on all noncarriers. Up to old 13, the eight noncarriers have the \(h=3\) bank on division by \(p\), with \(r_i=c_i/p_i\ne0\). The four pair intervals must all overlap by (2), so every interior label first appears before any pair has finished. Thus the first three noncarriers are distinct \(L\)-roots, contradicting §1 in both cases.

## 4. For an interior eigenclock the three-row fibre cannot suffice

Now \(\alpha=0\) and \(\theta\) is an interior root. The other three interior labels require at least two rows each, and the origin is present. Since the ordinary \(\theta\)-pool is nonzero but \(bs=bs^2=0\), the \(\theta\)-fibre cannot have just two rows (they would be uniform and opposing), nor just one. It contains either three or four.

If it has three, \(1,s\) are independent there: otherwise its nonzero uniform \(s\) contradicts \(bs=0\) and nonzero ordinary mass. The nonzero weighted row \(bs\) is orthogonal to \(1,s,p\) locally. Thus \(p=\lambda s+\mu\) on that triple. Its \(bp\)-pool vanishes, so \(\mu=0\) since the ordinary mass is nonzero. Exactly the same conclusion holds on a four-row \(\theta\)-fibre if \(1,s,p\) have local rank at most two. Shift \(p\) to zero on this **whole fibre**, not just on the nonzero carriers. There is at most one middle row at clock zero; its \(p=0\) by the zero \(bp\)-pool there and \(p_1=0\).

Choose the one \(v\) of the other three interior labels whose **first occurrence is last** in physical order. Before that occurrence and at it, \(AK_v\) is numerically zero by causality. At the \(\theta\)-rows before it, the true pointwise formula \(0=JR_v(\theta)+\lambda_v s_i\) forces *all* those \(s_i\) to the same nonzero value \(\sigma\), independent of the number of such rows. If none occurred, no correction of that type is needed. At each non-\(\theta\) interior \(x\) in this prefix, the equation \(0=JR_v(x)+T_v(x)p_i\) likewise forces one and the same **nonzero** \(p_i\) at every visited row at \(x\), including the first \(v\) itself. All quoted primitive values are nonzero by the same exact norm.

Use the old \(p,X,\ldots,X^4\) bank, with the ghosts cleared and each power corrected by \(\theta^ks/\sigma\) if needed. These inputs vanish at *every* previous \(\theta\)-row, at the old origin and at every other zero-clock row; retain only the non-\(\theta\) interior rows. At a repeated numerical label in this prefix all normalized inputs and prescribed outputs coincide because \(p\) agrees. On this **restricted linear bank** one may drop every later identical copy, redirecting each of its coefficients in a retained later row to the earlier identical input. This preserves strictness and the outputs on retained rows and makes no assertion that the full original tableau has duplicate rows. The three retained distinct interior roots satisfy the genuine \(h=3\) tests, again contrary to §1.

Therefore in the only remaining \(Q=0\) possibility the \(\theta\)-fibre has four physical rows and \(\operatorname{rank}(1,s,p)|_\theta=3\). Its other three interior clocks each have exactly two rows, and old 1 is the only zero-clock row. The result is a reduction in the eigenline chart, not a full zero-weight tableau exclusion. All arguments are characteristic-zero and no reality-specific inequality was used; only the explicit polynomial receipts are claimed over rings.
