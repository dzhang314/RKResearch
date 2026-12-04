# Sixteen-seed rank seven: only a quadratic fifth trace survives

Take an original real strictly explicit order-16 tableau of width 26, \(f_8=10\), zero first reflected seed, and actual \(\dim L_6=7\). Assume \(P=E_8^\perp\) is supported on the sixteen physical quadratic seed sites, which have at least fifteen numerical clocks. Then the actual forward ranks and physical support satisfy
\[
                  f_5=5,\qquad f_6=6,\qquad
                  \dim(F_5|_{\rm seeds})=2,\qquad
                  f_7\in\{7,8\},\qquad h\in\{6,7\},
\]
where \(h\) is the number of individually living offseed stages. The two offseed counts and both seventh ranks are not excluded here. This is a scoped result, not an unrestricted width-26 exclusion.

## 1. Original trace spaces and a common primitive calculation

Use rooted grade equal to size minus one, \(T_j\) for the actual seed restriction of \(F_j\), and \(S\) for the span of the original individually silent offseed axes. The [sixteen-site census](../erk16-real-rank-seven-seed-only-sixteen-seventeen-census/README.md) makes \(T_j\) an ordinary polynomial space of degree at most \(j\) for \(j\le7\), by true clock marks and separation on at least fifteen labels. The [saturation exclusion](../erk16-real-rank-seven-seed-only-sixteen-saturated-excluded/README.md) gives \(h\ge5,\ \dim T_7\le h-2\); when \(f_7=8\), \(\dim T_7=h-2\) and its seed-zero kernel is \(S\). Every original living offseed value in \(F_7\) vanishes by the actual ordinary weighted fit in \(P\).

Whenever the true traces include \(J,XJ,\ldots,X^vJ\) in \(T_7\), comparison of their three-band ordinary fits makes the seeded coefficient of \(J\) have degree at most \(6-v\) in the polynomial/divided forms, or \(5-v\) plus the one local direction in the localized form. This uses the actual clock marks of the weighted fits, which are zero offseed, and comparison on at least fourteen labels even if the exceptional clock is omitted. In particular the true scalar moment formula for \(J\) applies to all multipliers of degree \(\le8+v\) if the ordinary degree is at most fifteen: the omitted signed degrees are at most fourteen or thirteen in the respective forms. For the original right input \((1-X)X^j J\) with \(j\le v-2\) and true input degree \(\le6\), the seeded weighted fit belongs to \(L_5\). Its transpose advance and the reflected primitive discrepancy lie in \(P\). At the last *physical* living offseed clock \(\beta\ne1\), only unit clocks can follow among the live offseed inputs and are masked. Hence
\[
                        \int_\beta^1 (1-X)X^jJ(X)\,dX=0 .
\tag{1}
\]
If \(S\subset F_6\), or if the only unavailable silent axis is the literal origin and we use \(X^j\) with \(j\ge1\), a true \(F_6\) lift of \(X^jJ\) of degree \(\le6\) likewise gives
\[
                          \int_0^a X^jJ(X)\,dX=0
\tag{2}
\]
at the first physical nonzero living offseed clock \(a\). The actual pure advance and the available silent-axis advances are quiet in \(F_7\). All preceding living offseed clocks are zero and are masked by \(X^j\), or by \(J(0)=0\) when the unmarked left input is used.

We use the following elementary polynomial fact. If a nonzero polynomial space \(V\) of rank \(r\) has \(\dim(V+XV)=r+1\), it is \(J\mathbb R[X]_{\le r-1}\) for a nonzero polynomial \(J\). To see this, let \(V_k\) consist of \(v\in V\) for which \(v,Xv,\ldots,X^kv\) are in \(V\). The first codimension is one; subsequent drops are at most one since \(X:V_k\to V_{k-1}\) is injective and the next condition is \(Xv\in V_k\). A nonzero plateau would make \(V_k\) invariant under multiplication by \(X\), impossible for a bounded-degree space. Take a nonzero chain of full length \(r\). All applications below are to actual polynomial traces, not abstract scalar candidate tables.

## 2. Actual sixth rank seven is impossible

Suppose \(f_6=7\). Then \(f_7=8\), so \(T_7\) has rank \(h-2\) and its kernel is \(S\). The true first mark increases any nonzero polynomial trace rank at least one, so \(\dim T_6\le h-3\). Its seed-zero kernel is at most \(S\) of rank \(10-h\), giving equality. Thus \(S\subset F_6\), and
\[
                     T_6=J\mathbb R[X]_{\le h-4},\qquad
                     T_7=J\mathbb R[X]_{\le h-3},\qquad
                     \deg J\le10-h .
\tag{3}
\]
This uses the polynomial fact at the actual first mark of \(T_6\). The literal origin cannot be silent offseed. In (1) we obtain all right moments \(0\le j\le h-5\), using \(v=h-3\); in (2) all left moments \(1\le j\le h-4\), and also \(j=0\) if \(J(0)=0\).

For \(h\ge8\) take the right multiplier \(J\) itself, since \(\deg J\le h-5\), contradicting strict positivity. At \(h=7\), if \(\deg J\le2\) the right positive test is again available. If \(\deg J=3\), the left triple and the right triple force the monic cubic to be the two affine transports of the same monic cubic for weight \(s\) on \([0,1]\),
\[
                             p(s)=s^3-\frac{12}{7}s^2+\frac67s-\frac4{35}.
\tag{4}
\]
The two transports are \(s\mapsto as\) and \(s\mapsto1-(1-\beta)s\). The three roots are simple real, not symmetric: the mean is \(4/7\) and \(p(4/7)=4/1715\ne0\). A finite real nonsymmetric three-point set has only the identity as an affine permutation, so the two transports cannot give the same roots since their constant terms differ. This holds also if either integration interval is oriented backwards.

It remains to handle \(h=5,6\). Write \(H\) for the hull of the distinct numerical living clocks. The endpoint Gram gives at least \(h-2\) positive nonunit clock pools and the literal terminal factor, so \(\deg H\in\{h-1,h\}\). Equation (3) and the earned ordinary moments through multipliers of degree \(h+5\) give \(\int JHR=0\) for \(\deg R\le6\) or \(\le5\), respectively. If the origin is onseed then \(J(0)=0\) by the actual pure lift; otherwise it is a literal living offseed at zero, giving \(H(0)=0\). Thus \(X(X-1)\mid JH\), counting multiplicity. If \(\deg H=h-1\), \(JH\) is the fixed nine-point Lobatto hull by positive orthogonality. Its true right stop at \(\beta\), valid even if a repeated numerical zero is physically late, contradicts the [fixed quintic checks](../erk16-real-rank-seven-seed-only-eighteen-closed/README.md#3-a-true-backward-primitive-at-the-penultimate-living-offseed-site) and [zero-clock addition](../erk16-real-rank-seven-seed-only-sixteen-seventeen-census/README.md#4-exact-scope-of-the-extra-arithmetic) for degree five, or the attached degree-four checks.

In the all-distinct case let \(G=JH/[X(X-1)]\). It is orthogonal through degree five with positive weight \(X(1-X)\).
* **Five living rows.** The exact [earlier hull packet](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-hulls/README.md) uses only the following scalar data after its ingress: if \(\deg J\le3\), either \(\deg G<6\) is excluded by positivity or \(\deg G=6\) is the fixed eight-point Lobatto check with \(\int_0^a XJ=0\). If \(\deg J=4\), \(G\) is the degree-seven moving hull; the two actual left stops for \(J(0)=0\) or the left \(\int_0^a XJ\) and right \(\int_\beta^1(1-X)J\) for \(J(0)\ne0\) give exactly its certified degree-120 norms in Section 3. All these stops are already paid by (1)–(3).
* **Five living rows, quintic.** If \(J(0)=0\), its two left stops and the right stop are those of the [endpoint quartic pencil](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-quintic-endpoints/README.md#1-reduce-to-a-quartic-and-a-quadratic), with \(a\ne0,1\), \(\beta\ne a,1\); a numerical \(\beta=0\) is permitted. If \(J(0)\ne0\) the origin is living offseed. We also have a **true \(F_5\) lift of \(J\)**: its nonzero degree-at-most-five trace is contained in the actual \(T_6=J\mathbb R[X]_{\le1}\), so must contain \(J\) itself if \(J\) is quintic. The [final moving quintic proof](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-quintic-closed/README.md#2-literal-live-offseed-origin-pays-a-single-quadratic-left-mask) uses the actual two stopped ports, the moment identity through multipliers of degree ten, and the weighted quadratic left mask. The three probes for this mask come from the genuine \(F_5\) lift and its two true clock marks; the silent contributions are quiet because \(AS\subset F_7\). Although that proof had \(S\subset F_5\), \(S\subset F_6\) gives exactly the same \(F_7\)-quiet advances here. Thus its explicit mask relation and exact elimination both apply without using its earlier rank hypotheses.
* **Six living rows.** If \(J(0)=0\), the three left stops through \(X^2J\) force the scaled cubic after dividing \(J\) by \(X\), or positivity gives contradiction if the degree is smaller. This is the exact cubic plus proper root calculation of Section 2 of the hull packet. When \(J(0)\ne0\) the literal origin is living offseed. Two left stops exclude degrees at most one by positivity. The fixed degree-two case and moving degree-three case transfer respectively the eight-point test and exact two-left cubic calculation of that hull packet. For a quartic, pay the third left input \(X(X-a)J\) at the second physically nonzero living offseed clock \(b\). It has degree six and actual \(F_6\) lift by (3); the preceding values at \(0,a\) are masked and \(AS\) is quiet. Thus the [three-causal-primitive quartic certificate](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-quartic/README.md#1-the-actual-three-primitive-equations) applies to the actual \(G\) and actual distinct \(a,b\ne0,1\). Every transferred polynomial factor of \(G\) is counted with multiplicity even when a seed and live root coincide.

These exhaust \(f_6=7\). The transfers use the exact cited certificates in their scalar inputs, not the previous reverse flag or previous counts of silent sites.

## 3. Rank and support when \(f_6=6\), and the reflected cubic exclusion

Now strict pure growth gives \(f_5=5\). The true \(F_5\) cannot be clock-invariant, by its outgoing gain three into \(F_6\). Hence \(F_6=F_5+CF_5\). Write \(q=\dim T_5\). The first trace increase is exactly one by the actual total increase and polynomial noninvariance. The two genuine seed-zero kernels coincide at rank \(5-q\), and their first clock mark makes this kernel invariant. Its gain of three into \(F_6\) gives \(q\ge2\). The polynomial fact of Section 1 yields \(T_5=J\mathbb R[X]_{\le q-1}\), \(T_6=J\mathbb R[X]_{\le q}\), \(\deg J\le6-q\), and \(T_7\) contains all \(J\mathbb R[X]_{\le q+1}\). Accordingly (1) gives \(q\) right moments for \(j=0,\ldots,q-1\), so positivity excludes \(q\ge4\). Since \(\dim T_7\ge q+2\), the saturation exclusion gives \(h\ge q+4\); the rank \(5-q\) silent kernel gives \(h\le q+5\).

Suppose \(q=3\). The right triple forces \(J\) to be the right-scaled cubic (4). If \(h=8\), the entire silent span is already in \(F_6\). If the literal origin is silent offseed (also possible at \(h=7\)), every other silent axis is already in \(F_6\), and the literal origin is masked in \(XJ,X^2J,X^3J\). In both cases the genuine left triple gives the same impossible two distinct affine transports from Section 2.

The remaining \(q=3\) case has \(h=7\) and nonsilent literal origin. The numerical living hull \(H\) has six or seven distinct clocks by the endpoint Gram, and the paid ordinary moments of \(J\) reach multipliers of degree twelve from \(J\mathbb R[X]_{\le4}\subset T_7\). Thus \(\int JHR=0\) through degree six or five, respectively. Both endpoint factors again occur. For six distinct clocks this forces the fixed nine-point Lobatto hull, contradicted by the attached right cubic checks (including possible numerical \(\beta=0\)). For seven distinct clocks, \(G=JH/[X(X-1)]\) is degree eight and orthogonal through degree five for \(X(1-X)\). Reflect \(X\mapsto1-X\) and put \(a=1-\beta\ne0\). The normalized right cubic becomes the left-scaled monic cubic of (4), and \(G\) also has the true reflected proper factor \(X-a\). The remaining factor is monic quartic, counted with multiplicity; its six weighted moments are exactly the two degree-20 maximal-minor calculation in Section 2 of the hull packet, unchanged under reflection of the symmetric weight. Their exact gcd is one. This disposes of \(q=3\); the claimed \(q=2,\ h=6\) or \(7\) remains.

The attached fixed-root replay checks degrees three and four, including the possible repeated numerical zero at the last physical nonunit. At either prime 1033 or 100483 the seven genuine internal roots remain simple and distinct from both endpoints; the moment denominators are units. Monic-root reduction therefore transfers every reported nonvanishing to characteristic zero. The large eliminations are the pinned upstream exact certificates; no new characteristic transfer of their degrees is assumed.

The pinned hull packet's three arithmetic scripts were cold-replayed for this transfer: fixed Lobatto counts matched, the scaled cubic plus proper root gave the two degree-20 minors with gcd one, the one-parameter cubic returned degrees 120 and 115 with only the paid \(a^{25}K_6^5\) factors, and both stated quartic degree-120 norm gcds were one.
