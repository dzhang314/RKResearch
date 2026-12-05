# The nonterminal real width-20 rank-thirteen, rank-fifteen flag has a silent cubic

**Scoped structural theorem.** Let an original real ordinary lower triangular order-fourteen 20-stage tableau have

\[
    b_s\ne0,\qquad c_s\ne1,\qquad e_6=13,\ e_7=15,\ e_{11}=19 .
\]

Here the grade is rooted-tree order minus one, and \(e_j,f_j\) denote the dimensions of the numerical rooted space \(E_j\) and pure space \(F_j\). Then the original first adjoint defect vanishes, and the genuine second reflected defect \(d\) is not zero. Its physical support uses at least six numerical clocks and its actual bands through grade six are cyclic. In fact:

* All of \(F_3\) is jointly pointwise silent, \(b\odot F_3=d\odot F_3=0\).
* If there are at most three clean numerical clocks (where some actual row has \(b_i\ne0,d_i=0\)), all of \(F_4\) is likewise silent. If there are at most two such clocks, then \(f_5\le k+1\), where \(k\) is the number of literal joint-zero rows.
* If every pooled \(d\) is zero, its numerical support count is **seven or eight**. If \(C(2)\) fails and it is eight, there are exactly four literal joint ghosts, no weighted clean row, and eight actual dirty pairs, with \(f_4=3,f_5=5\) and \(F_5=K+\mathbb R w\), \(F_6=K+w\mathcal P_1(C)\).
* If \(C(2)\) fails and the numerical pools are live, there are at most sixteen actual \(d\)-support labels. At sixteen the same four-ghost, no-clean, fifth-rank-five geometry is necessary, now with sixteen singleton dirties.

These leave other numerical counts, the residual pair/singleton geometries, and other rank windows open. No new unrestricted stage lower bound or Lean-native claim is made.

## 1. The original five-rank reflected flag, and its minimum support

Use actual reversed physical order, so \(N\) is the reversed transpose of the original \(A\), \(Y=\operatorname{diag}(1-\mathbf c)\) in that order, and \(v\) is the reversed vector of ordinary weights \(b\). In the order-preserving first correction of the [original rank ingress](../dirk14-width-twenty-original-terminal-rank-ingress/README.md), the first reflected defect is zero and the first physical diagonal is \(t=1-c_s\ne0\). The true second reflected defect \(d=D_2=N(Yv)-Y^2v/2\) has first entry \(v_1t^2/2\ne0\). Put \(M_j=\operatorname{Ann}E_{13-j}\), with the same reversal. Four strictly positive ordinary gains from \(e_7=15\) to \(e_{11}=19\) are all single, so the true \(M_2,\ldots,M_6\) ranks are \(1,2,3,4,5\). In this chart \(\dim M_7=7\), **not six**.

The [quadratic low-support proof](../dirk13-real-seventeen-quadratic-adjoint-flag/README.md) uses only those five reflected ranks, genuine \(N,Y\) advances, the true first defect zero and first actual \(d\)-entry above, and scalar moments through twelve. These hold independently of width and forward \(C(2)\). It excludes one through four actual support labels of \(d\). Hence \(d\) has at least five labels, and Vandermonde gives the actual \(M_j=d\mathcal P_{j-2}(Y)\) for \(2\le j\le6\). The actual \(M_1\subset M_2\) is then zero: if it were the whole nonzero \(d\)-line, \(YM_1\subset M_2\) would make that line invariant despite its five distinct labels. Thus \(E_{12}\) is full. The first correction preserved it; the original \(D_1\) was already zero since it annihilates this space. All these reflected data therefore hold on the **original** tableau.

The original actual \(M_6\) annihilates the scalar powers through degree seven, so \(d\) annihilates scalar powers through eleven. With \(n\) numerical \(d\)-support labels, their signed numerical pools are either all zero or at least thirteen are nonzero.

To exclude exactly five support labels (and later bound the zero-pool case), use a causal local projection as follows. When the \(d\)-pools all vanish, let \(W\) be the span of the \(n\) actual same-clock restrictions of \(d\), one vector per numerical support label. This is clock-invariant, all its vectors sum to zero, and its dimension is \(n\). Use its earliest nonzero physical pivots: subtract the corresponding full local block vector to clear each pivot, then delete those pivot coordinates. Write \(\pi\) for reduction, \(E\) for zero reinsertion, \(Q=I-E\pi\) for the projection onto \(W\), and \(N'=\pi NE\), \(Y'=\pi YE\), \(\beta=\pi v\). Both projection and the retained operator are causal, and the reduction commutes with the clock. Coordinate summation preserves the scalar moments of \(\beta\), as \(W\) sums to zero. This is a linear projection, not a new RK tableau.

For a polynomial \(P\) of degree at most six, the true scalar signed discrepancy \(N(v\odot P(Y))-v\odot JP(Y)\) belongs to \(M_7\), with \(JP(y)=\int_0^y P(x)\,dx\), and in the retained coordinates

\[
 N'(\beta\odot P(Y'))-\beta\odot JP(Y')
             \in\pi M_7+\pi NW .
\]

The latter inclusion uses exactly the old discrepancy minus \(\pi NQ(vP(Y))\); no grade-seven cyclic claim is used.

This error range has rank at least three. Choose the first three distinct nonzero retained clocks \(a_1,a_2,a_3\) at actual nonzero \(\beta\)-entries. They exist by the real scalar square test (otherwise the square of \(x\) times the hull of at most two nonzero labels would vanish identically on the scalar support). For \(P=x\prod_{i=1}^3(x-a_i)T(x)\), \(\deg T\le2\), its entire input prefix through the third debut vanishes. The resulting three numerical primitive values \(-\beta_i JP(a_j)\) have rank three: if all vanish, the primitive has four distinct double roots, including zero, impossible in degree at most seven unless \(P=0\). This is the actual [three-detector argument](../dirk14-width-twenty-marked-rank-six-zero-pool-projection/README.md#1-causal-projection-over-zero-pools-needs-three-independent-errors), here with an extra genuine grade-seven direction.

If \(n=5\), all pools vanish by the scalar moments and \(W=M_6\). Thus \(NW\subset M_7\), and the displayed range has dimension at most \(7-5=2\), contradiction. We have \(n\ge6\) and genuine \(d\mathcal P_5(Y)\subset M_7\) of rank six. In the general zero-pool case \(M_6\subset W\), \(\dim\pi M_7\le1\) since \(d\mathcal P_5\subset W\cap M_7\), and \(\pi N M_6\subset\pi M_7\). Therefore the actual projected range rank is at most \(1+n-5\); the same three detectors force \(n\ge7\). No assertion that the entire \(M_7\) projects to zero was made.

## 2. A possible reflected clean origin has an exact grade-seven refund

Here \(f_6=6\), \(f_7=7+\delta\) with \(\delta\in\{0,1\}\); in the latter case \(L_7(\mathbf c)\in F_7\), for the shifted Legendre polynomial. These are the genuine scalar/pure rank and positive Gram consequences of the [rank ingress](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#3-ordinary-staircase-and-pure-ranks-no-automatic-c2). The actual \(F_6\) is not clock-invariant. Otherwise perform the same causal local projection on \(F_6\) in forward coordinates, using its same-clock echelon blocks. Its projection commutes with \(C\), and preserves true ordinary scalar moments because \(b\) annihilates \(F_6\). The new scalar base is \(\pi\mathbf1\) with external functional \(b^\mathsf T E\). Through degree six the primitive error lies in \(\pi F_7\), since the original error is in \(F_7\) and the correction uses \(AF_6\subset F_7\). This range has dimension at most two, again contradicting the three-detector test on the first three nonzero retained scalar labels. Thus \(G=F_6+CF_6\) has dimension at least seven.

A weighted clean physical row \(i\) has \(d_i=0,b_i\ne0\). Its coordinate axis \(\mathbf e_i\in E_7\) by the true \(M_6=d\mathcal P_4\). Also all \(F_6\) vanish there because the genuine pairing gives \(b\odot F_6\subset M_6\); hence \(G\) vanishes there. Suppose a weighted clean row has reflected clock zero (forward clock one). If \(\delta=0\), \(G=F_7\). If \(\delta=1\), the actual \(L_7(1)=1\) makes \(L_7(\mathbf c)\notin G\), so \(F_7=G+\mathbb R L_7(\mathbf c)\). Under either alternative the values of all \(E_7=\mathcal P_7(\mathbf c)+F_7\) vectors on any two weighted cleans at clock one are equal. Their coordinate axes are already true \(E_7\); consequently there is at most **one** such clean reflected origin.

Moreover at that origin \(\mathbf e_i\notin E_6\). If it were \(H(\mathbf c)+f\) with \(\deg H\le6\) and \(f\in F_6\), pair with \(b\odot(1-\mathbf c)P(\mathbf c)\), \(\deg P\le6\). The true scalar/pure order tests give \(\int_0^1(1-x)H(x)P(x)\,dx=0\). Taking \(P=H\) forces \(H=0\) by positivity. But the pure vector \(\mathbf e_i\) would have \(b_i\ne0\), impossible. Thus its coordinate functional on \(M_7\) is nonzero, and its kernel there equals the six-dimensional known cyclic part:

\[
              M_7\cap\{z:z_i=0\}=d\mathcal P_5(Y).             \tag{1}
\]

This is a local refund, not a new invariant grade-seven flag. It may be applied to an actual scalar discrepancy or commutator when its input is zero through that origin in reversed physical order. At the origin its numerical images are zero by causality, and its scalar primitive is zero because the clock is zero. Such a discrepancy in \(M_7\) has zero origin entry; (1) gives its membership in the known cyclic part, which vanishes at every weighted clean.

## 3. The true third-grade joint silence

Take \(f\in F_3\). The true signed products are \(d\odot f=dP(Y)\) and \(v\odot f=dQ(Y)\) with \(\deg P\le3,\deg Q\le1\). The first follows from annihilation of \(F_3 E_8\subset E_{11}\), the second from the actual order pairing with \(E_{10}\). The signed contrast \(\theta=vP(Y)-dQ(Y)\) is supported only on weighted cleans (including possible zero ordinary weights at dirty rows in the cancellation). If \(P\ne0\), every such contrast multiplied by a nonzero polynomial mask of degree at most two is nonzero: pair it against its own scalar profile, using scalar square degrees at most ten and \(d\)-moments through eleven.

For clarity about grade accounting, if a genuine signed input is \(z=vP(Y)-\omega\) of grade at most \(j\) (\(\deg P\le j,\omega\in M_j\)), its primitive error is in \(M_{j+1}\), and the actual commutator \(K_N=YN-NY-N^2\) maps it into \(M_{j+2}\). Indeed the scalar parts cancel by \(xJP-J(xP)=J^2P\) and all signed residuals advance by the actual \(Y,N\) inclusions. At its first physical nonzero pivot of clock \(u\), \((K_Nz)_i=-N_{ii}^2z_i\). Whenever the commutator is in the cyclic part at a clean pivot, this gives a zero diagonal, and the earlier zero input plus that diagonal give zero numerical output for \(z\) and all its clock multiples. Their paid primitive errors then force the corresponding scalar primitive values to vanish.

We now transfer the exact [two-pivot cubic argument](../dirk14-width-nineteen-nonfull-hidden-cubic/README.md#3-complete-physical-split-for-the-cubic-contrast), whose only grade-seven uses are precisely refunded by (1). These are all possible chronologies:

* If the first nonzero \(\theta\) is the origin, use \(Y\theta\) and \((Y-u)Y\theta\) at their first nonzero proper pivots \(u,w\). Both inputs (and all their clock powers) are zero through that unique origin. The grade-four input gives three zero primitives on \(xP\), through \(M_5,M_6,M_7\). The grade-five input has its commutator in \(M_7\) and two zero primitives through \(M_6,M_7\). All grade-seven uses have the local refund.
* If the first nonzero \(\theta\) is at proper \(u\), and the first nonzero \((Y-u)\theta\) at proper \(w\ne u\), the same three plus two primitives on \(P\) cost only \(M_4,\ldots,M_6\), and the two commutators cost \(M_5,M_6\).
* If the first nonzero \(\theta\) is at proper \(u\) and the first nonzero \((Y-u)\theta\) is the clean origin, first use three primitive moments on \(P\) at \(u\) (cost through \(M_6\)). Then use \(Y(Y-u)\theta\) at its first proper pivot \(w\ne0,u\). This input is zero through the origin; its grade-seven commutator and two primitive tests cost \(M_6,M_7\), with (1) at the latter.

In the first two cases rescale by the first proper clock, writing \(T=w/u\ne0,1\). The three first moments put the polynomial (\(xP\) or \(P\)) of degree at most four in the span of shifted \(L_3,L_4\), by the actual degree-two Gram. The two second primitive conditions have determinant

\[
  \det\left(\int_0^T z^j(z-1)L_k(z)\,dz\right)_{j=0,1;\ k=3,4}
          =\frac{T^4(T-1)^6}{9}(10T^2-15T+6)\ne0 .
\]

The last factor is positive over the reals by \(8(10T^2-15T+6)=5(4T-3)^2+3\). Thus the polynomial is zero, impossible. In the mixed case the first three moments force \(P(uz)\) to be a multiple of \(L_3(z)\), and the two remaining integrals are

\[
  \frac{T^2(T-1)^2}{6}(20T^2-20T+3),\quad
  \frac{T^3}{420}(1200T^4-3500T^3+3528T^2-1365T+140).
\]

For \(T\ne0,1\) their vanishing implies the two core polynomials \(a,b\) vanish. But \(5b=(300T^2-575T+262)a+140T-86\); at \(T=43/70\), \(a=-426/245\ne0\). The mixed case is also impossible. This proves \(P=0\); the original pointwise product identities imply \(d\odot f=b\odot f=0\) on all physical rows. In particular this used no \(C(2)\), scalar support assumption, or terminal mark.

## 4. Joint quartic and fifth-direction bounds

Let \(K\) be the literal joint-zero coordinate space (\(b_i=d_i=0\)), dimension \(k\). The true \(F_3\subset K\) is earned above. For \(f\in F_4\), \(d\odot f=dP_4\), \(b\odot f=dQ_2\), with degree caps 4 and 2. Their scalar/marked contrast is clean-supported. If it uses at most two clean labels, multiplying by their degree-at-most-two hull and pairing with the resulting scalar profile forces \(P_4=0\) by the real square. If it uses exactly three labels, multiplying by their monic hull \(S\) and pairing against every \(P_6\) polynomial instead shows \(SP_4\) is a multiple of \(L_7\) (ordinary degree at most thirteen, signed degree at most eleven). Unless zero, the three clean labels are distinct Gauss roots and \(P_4\) is their complementary quartic. At the first actual contrast pivot its grade-six commutator and grade-five primitive errors are paid in the cyclic bands, which forces \(JP_4(u)=0\). This contradicts the fixed 105-placement complementary-quartic norm: exactly as in the [older degree-four gate](../dirk14-width-nineteen-nonfull-fifteen-label-exclusion/README.md#1-the-fourth-grade-contrast-with-three-or-fewer-actual-clean-labels), the product of the 105 such integrals is symmetric in the seven roots of \(L_7\), and has nonzero reductions at the split primes 643 and 673 (replayed here with the monic quartics). No grade-seven premise, terminal endpoint, or \(C(2)\) is used. Hence \(F_4\subset K\) if at most three numerical clean labels exist.

Next take the genuine linear map
\[
       \Gamma:F_5\longrightarrow M_7/(d\mathcal P_5(Y)),\qquad
                         f\longmapsto[d\odot f].
\]
The grade-five input multiplied by \(E_6\) is killed by \(d\) at grade eleven, so the map is well-defined; its target has dimension one. For any vector in its kernel we have actual \(d\odot f=dP_5\) and \(b\odot f=dQ_3\) of degrees at most 5 and 3. With at most one clean label, the same masked square (total degree at most twelve ordinary, ten signed) makes \(P_5=0\); then \(f\in K\). With at most two clean numerical labels, either this occurs or the contrast has both labels and they are roots of \(L_7\), with \(SP_5\) proportional to \(L_7\) as above, \(S\) their quadratic hull. This makes the space of possible nonzero \(P_5\) at most one-dimensional. Moreover the map from the kernel to these polynomial values has kernel contained in \(K\), since \(P_5=0\) gives both pointwise products zero. (The polynomial \(P_5\) is unique by the six or more actual \(d\)-labels.)

Suppose then \(f_5>k+1\) with at most two clean numerical labels. The possible dimensions just established force \(\Gamma\ne0\), and a nonzero \(P_5\) in its kernel with two distinct actual Gauss clean labels. Since \(\Gamma\ne0\), one actual \(d\odot f\) outside the cyclic part fills the extra dimension of \(M_7\) with a vector supported on the dirty rows. Thus **all** \(M_7\) is supported on \(d\). Every weighted clean axis is in \(E_6\), and all \(F_7\) values at weighted cleans vanish by the true \(b\odot F_7\subset M_7\) pairing. At an actual weighted clean at a Gauss root \(u\), the scalar profile of its axis in \(E_6\) is its degree-six Gauss cardinal: by pairing with every \(P_6\), its profile is \(b_i K_6(x,u)\) for the ordinary reproducing kernel, and at itself it is one since \(F_6\) vanishes. The true exact seven-root Gaussian rule identifies this kernel with the cardinal divided by the Gaussian weight; the scalar rule follows from division by \(L_7\) and positive cardinal-square weights. These are properties of the scalar profile, not assumptions about the other tableau labels. At distinct weighted cleans \(u,v\), the actual \(A\)-entry is the cardinal primitive at \(v\), since the grade-seven discrepancy is in \(F_7\) and vanishes there. Both orientations are nonzero by the fixed 42-ordered-pair monic-cardinal norm (same exact split-prime test, with denominator the nonzero simple root derivative). This contradicts physical lower triangularity. Therefore \(f_5\le k+1\) whenever there are at most two clean numerical labels, without supposing \(\Gamma=0\) or imposing a forward endpoint anchor.

## 5. The support census and the extreme four-ghost residual

Let \(m\) count actual weighted clean rows (an upper bound on their numerical labels). If pools vanish, each dirty numerical label uses at least two actual dirty rows, so \(k+m\le20-2n\). By §1, \(n\ge7\). A genuine nonzero cubic is present even in \(C(2)\) (the first proper stage would otherwise require both diagonal \(c_i/2\) and \(c_i/3\)). Thus \(f_3\ge1\), and \(k\ge f_3\). If \(n=10\), there is no such ghost. At \(n=9\), we have \(k+m\le2\), so the quartic is silent by §4 and \(k\ge f_4\ge2\). Hence \(k=f_4=2\), \(m=0\). Invariance of the actual \(F_4=K\) forces \(f_5\ge4\) by the two-detector primitive projection (the rank-two version of §1 with degree-four scalar inputs). But \(f_5\le k+1=3\). This proves seven or eight labels for zero pools in either \(C(2)\) alternative.

If \(C(2)\) fails, \(f_3=2\) by \(f_6\ge f_3+4\) and the genuine nonzero quadratic. At eight zero-pool labels, \(k+m\le4\), \(k\ge2\), hence \(m\le2\) and \(F_4\subset K\). It follows \(k\ge3\). If \(k=3\), \(F_4=K\) and \(f_5\ge5>k+1\) by the preceding outgoing test, contradiction. Consequently \(k=4,m=0\) and exactly sixteen dirties are paired across eight numerical labels.

With live pools there are at least thirteen distinct active labels and \(k+m\le20-n\). When \(C(2)\) fails and \(n\ge17\), we again have \(k\ge2\) and \(F_4\subset K\) from the clean count; this forces \(k=f_4=3,m=0\) if there is any possibility, giving the same impossible \(f_5\ge5>k+1\). When \(n=16\), the identical four-ghost count versus \(k=3\) outgoing test applies. Thus \(n=16\) requires four literal ghosts and sixteen singleton dirties with no clean.

In both extreme four-ghost configurations, \(f_4=3\) since otherwise \(F_4=K\) of rank four is invariant, forcing \(f_5\ge6\) and then \(f_6\ge7\). If \(f_5=4\), \(F_4\) must be noninvariant (the same two-detector test), so its unit clock advance gives \(F_5=F_4+CF_4\subset K\), hence \(F_5=K\). This is impossible by the actual two-debut literal-mask test: choose the first two distinct nonzero physical exterior clocks \(a,t\), place the values of \(p=x(x-a)(x-t)T\) with \(\deg T\le1\) just on \(K\). This agrees with \(p(\mathbf c)\) throughout their prefix; the actual primitive error lies in \(F_5=K\). The two exterior outputs therefore have rank two by the primitive double-root argument, but on \(K\) they kill \(F_4\) since \(AF_4\subset F_5\), allowing rank at most one. Thus \(f_5=5\). With no clean rows the kernel of \(\Gamma\) lies in \(K\), and its dimension is at least four. It equals \(K\), so \(\Gamma\ne0\), \(F_5=K+\mathbb R w\) for a true fifth head cleared on \(K\), and \(M_7=d\mathcal P_5+d w\). The unit forward fifth-to-sixth advance must be noninvariant (two detectors on an invariant \(F_5\) would demand two new dimensions). Hence \(F_6=K+w\mathcal P_1(C)\). This is the claimed exact residual geometry, not a decision of its feasibility.

## Replay

The two modes verify the algebraic cubic determinant and mixed-origin identities, both fixed Gauss norm products, and the elementary support/rank census. They pin the prior low-support, rank and degree-four inputs. They do not assume that real tableau parameters can be reduced modulo a prime; only the symmetric rational products on the fixed Gauss roots are reduced.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
