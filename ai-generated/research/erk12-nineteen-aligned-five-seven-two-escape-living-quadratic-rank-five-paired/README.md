# A genuine two-sided paired prefix in the all-living aligned ERK12 two-escape chart

**Theorem.** Retain a real strict ordinary order-twelve nineteen-stage tableau with actual alignment and full-spread flags
\[
 bA=b(I-C),\quad (f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,
 \quad \dim(W+WC)=7,\quad W=L_5=\operatorname{Ann}E_6 .
\]
Suppose the second adjoint \(h=2b(I-C)A-b(I-C)^2\) is multiclock, \(Bd\ne0\), and \(\dim BF_5=5\), where \(B=\operatorname{diag}(b)\) and \(d=Ac-c^{\odot2}/2\). In addition to all nineteen weights being nonzero, the following necessities hold.

1. With the fixed \(D_5\) below, the genuine grade-five endpoint marker \(m=D_5(c)+e_1-e_{19}\) is independent of \(dP_3(C)\). Thus
   \[
              F_5=dP_3(C)\oplus\mathbb Rm,\qquad
              F_6=dP_4(C)\oplus mP_1(C).
   \]
   The alternative \(m\in dP_3(C)\) is completely excluded.
2. Exactly eleven \(h\)-active physical sites occur, all at distinct clocks and dirty. Eight quiet living sites remain, including the literal endpoints. The six nonendpoint quiet clocks are pairwise distinct, all off \(Z(D_5)\), with nonzero fitted \(P\) of degree one or two. The polynomial \(P\) is coprime to \(D_5\), has \(P(0)P(1)\ne0\), and its exact quiet weighted rule is a signed eleven-node Cauchy difference with the five fixed interior nodes, as in §2.
3. From **both physical ends**, after omitting those original sites at which the respective first-density and quadratic-defect rows vanish, the first six retained positions are two genuine same-clock active/quiet matches:
   \[
                         t,\ u,\ p,\ \text{quiet }p,\ a,\
                                      \text{quiet }a .
   \]
   Here the clocks are forward \(c\) in the forward scan and reflected \(1-c\) in the reverse scan; the four nonendpoint quiet stages so selected are distinct actual physical positions, as are their four matched dirty peers. Their primitive and accessory polynomial equations are given in §4.

These are a complete exclusion of one of the all-living marker alternatives and necessary conditions on the other, not a complete width-nineteen exclusion. The unrestricted real ERK12 interval remains **19–20**. This is written exact mathematics with a scalar replay, not a native Lean certificate.

Use grade equal to rooted size minus one, \(P_j=\mathbb R[X]_{\le j}\), and
\[
       D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]

## 1. The endpoint marker is an independent fifth-grade head

The [two-escape structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md) gives all original weights nonzero, \(b_1=b_{19}=1/42,\ c_1=0,\ c_{19}=1\), and \(m\in F_5\). It gives \(Bd=\lambda h,\ \lambda\ne0\), \(K=0\) for the maximal invariant subspace of \(W\), and \(F_4=dP_2(C)\), \(F_3=dP_1(C)\). By its exact higher flags,
\[
 E_6=P_6(c)+dP_4(C)+wP_1(C),\quad
 E_7=P_7(c)+dP_5(C)+wP_2(C)=\operatorname{Ann}(hP_2(C)).
\]
The low forward square gives \(d_i=P(c_i)\) on every dirty row, with a genuinely nonzero polynomial \(P\) of degree one or two and \(P(0)\ne0\). All dirty rows are exactly \(h\)-active, by the nonzero weights and the exact \(Bd=\lambda h\). Denote these physical sites by \(H\), their complement by \(S\). In particular both endpoints are quiet.

There are at least five distinct active \(h\)-labels. We first show that at least six occur. Otherwise there are exactly five. The true scalar moments \(h c^j=0,\ 0\le j\le9\), would make each of these five pools zero. Every active label thus needs at least two active physical peers. It has at most two such peers: their \(E_6\)-feature space has only two possibly independent local reads, \(1,w\), because the \(d\)-read is the common \(P(c_i)\). The absence of a localized annihilator \(K=0\) makes this local rank full, so at a pair the two \(w\)-reads are different. Consequently there would be ten active physical sites, exactly two at each of five clocks. The projection of \(E_7\) onto them has rank \(5+3=8\): scalar polynomials through seven span the five label means, and modulo these means the three marks \(wP_2\) are independent by the nonzero pair contrasts on five distinct labels. But \(E_7=\operatorname{Ann}(hP_2)\) projects onto a rank \(10-3=7\) space there. Contradiction.

Suppose now \(m\in dP_3(C)\), say \(m=dR_3(c)\) with degree at most three. On the at least six distinct dirty clocks it gives \(D_5(c)=P(c)R_3(c)\). Neither side has degree more than five, so \(D_5=P R_3\) identically. Thus the dirty fit is a nonzero scalar multiple of a monic factor of \(D_5\) of degree at most two. At every quiet nonendpoint stage \(d=0\) and \(m=0\), hence \(D_5(c)=0\). The only additional quiet clocks are the literal endpoints.

Use the genuine grade-three numerical input \(C(P(c)-d)\). Its nonzero scalar model \(XP\) and scalar separation give a nonzero numerical column. At the first physical nonzero read \(x\ne0\) of that input, the stage is quiet, \(P(x)\ne0\), and all predecessors are zero. Its true advance has model \(J(XP)\) and pure part in \(F_4=dP_2\), so \(J(XP)(x)=0\). However \(x\) is one of the five roots of \(D_5\) or 1, distinct from the roots of \(P\). This contradicts the [complete fixed primitive gate](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md#7-exact-scalar-gates). Thus \(m\notin dP_3(C)\), and we can choose the actual fifth head \(w=m\).

## 2. The exact quiet numerical and scalar spaces

On every active site both \(d=P(c)\) and \(m=D_5(c)\) (no endpoint is active). Therefore equal-clock active peers would have identical \(E_6\)-reads, contradicting \(K=0\). All active labels are distinct, so their zero scalar \(h\)-moments through nine require at least eleven. The active projection of \(E_7\), which is the evaluation of \(P_7+dP_5+mP_2\), now equals the evaluation of \(P_7\), since \(\deg P\le2,\ \deg D_5=5\). It has rank eight; the exact annihilator \(hP_2\) says its rank is \(|H|-3\). Thus
\[
                            |H|=11,\quad |S|=8 .
\]

Let \(v=P(c)-d\), a genuine grade-two input of scalar model \(P\), with zero active read. The exact original quiet intersections are
\[
 \begin{split}
 E_6\cap\mathbb R^S&=v P_4(C)+\langle e_1,e_{19}\rangle,\\
 E_7\cap\mathbb R^S&=v P_5(C)+\langle e_1,e_{19}\rangle
                       =\mathbb R^S .                     \tag{1}
 \end{split}
\]
Indeed an actual \(E_6\) representation whose active reads are zero has a scalar combination \(p+P R+D_5 Q\) vanishing on eleven distinct clocks. Its degree is at most six, so it is identically zero. Thus the quiet intersection is generated by \(vP_4(C)\) and \((D_5(c)-m)P_1(C)\). The latter is exactly the span of the two literal endpoint axes, because \(D_5(c)-m=e_{19}-e_1\). Conversely those inputs genuinely belong to \(E_6\) and are quiet-supported. The identical proof at grade seven uses scalar degree at most seven and the two increased mark budgets. Its full quiet plane also follows directly from \(E_7=\operatorname{Ann}(hP_2)\).

Let \(S^\circ\) be the six actual nonendpoint sites in \(S\). Since the literal \(S^\circ\)-coordinate axes all occur in the second line of (1), \(v_i=P(c_i)\ne0\) there and the six \(c_i\) for \(i\in S^\circ\) are pairwise distinct. This allows an additional numerical zero or one at a nonendpoint, but no repeat among the six themselves.

We also have \(Bm\in W\). Pairing it with \(vP_4\subset E_6\) gives
\[
           \sum_{i\in S^\circ} b_i D_5(c_i)P(c_i)c_i^j=0,
                             \quad 0\le j\le4,              \tag{2}
\]
since \(m=0\) on the two literal endpoints and \(v=0\) on active sites. If \(D_5(c_i)\) were zero at even one of the six distinct labels, there would be at most five nonzero terms; Vandermonde would make every term zero. All \(b_i\) and all these \(P(c_i)\) are nonzero. Thus each \(D_5(c_i)\) would vanish, impossible at six distinct labels. This proves all six quiet nonendpoint clocks are outside \(Z(D_5)\).

The original scalar rule and \(Bd=\lambda h\) give
\[
        \sum_{i\in S} b_i P(c_i)p(c_i)
                   =\int_0^1P(X)p(X)\,dX,\qquad p\in P_9 ,
\]
because the removed active sums are \(\lambda h p(c)=0\).
The fixed seven-node Lobatto rule constructed in the [two-escape structure proof](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md#6-multiclock-nonzero-bd-the-four-dimensional-ordinary-image) satisfies the same moments, and its endpoint cardinal polynomials are \(XD_5(X)\) and \(-(1-X)D_5(X)\), of integrals \(1/42\), so the fixed endpoint weights equal those of the literal endpoints. Subtract those two endpoint contributions (not any extra clock-zero or clock-one nonendpoint weight). Writing \(\Xi=Z(D_5)\) and \(\bar b_a>0\) for the fixed interior weights gives
\[
        \sum_{i\in S^\circ} b_i P(c_i)p(c_i)
                  =\sum_{a\in\Xi}\bar b_a P(a)p(a),
                      \qquad p\in P_9 .                     \tag{3}
\]

In fact \(P(a)\ne0\) for every \(a\in\Xi\). Otherwise at most four of those right-side weighted nodes would be nonzero. Test (3) against \(p(X)=J_6(X)q(X)\), where \(J_6(X)=\prod_{i\in S^\circ}(X-c_i)\) and \(q\in P_3\). The left side vanishes; the right-side nonzero pools at at most four distinct nodes must then all vanish by Vandermonde, although each \(\bar b_a P(a)J_6(a)\ne0\) there. At least one such node exists because \(\deg P\le2\). This contradiction proves coprimality.

The two measures in (3) thus have eleven disjoint nonzero-weight labels (six actual quiet, five fixed interior). Their difference has zero moments through nine, so its exact Cauchy transform has a nonzero constant numerator:
\[
 \sum_{i\in S^\circ}\frac{b_iP(c_i)}{X-c_i}
       -\sum_{a\in\Xi}\frac{\bar b_a P(a)}{X-a}
              =\frac{\nu}{J_6(X)D_5(X)},\qquad \nu\ne0.        \tag{4}
\]
This follows by putting the left side over the displayed degree-eleven denominator: the ten zero moments give decay \(O(X^{-11})\), hence numerator degree at most zero; a zero numerator is impossible by its nonzero residues. This is an exact signed quadrature statement, not a positivity premise on the individual actual \(b_i\).

## 3. Genuine low scalar primitives in the transposed direction

Because every individual \(b_i\ne0\), the strict transposed operator
\[
                          N=B^{-1}A^\top B
\]
is defined. It is strictly upper in original physical order, so strict lower in reverse physical order. We only use explicitly paid low scalar primitives for \(N\), **not** a claim that its reversed tableau automatically has ordinary order twelve. Write \(Y=I-C\). Alignment gives \(N\mathbf1=Y\mathbf1\) and
\[
                 NY\mathbf1-Y^{\odot2}\mathbf1/2
                    =B^{-1}h^\top/2=d/(2\lambda).
\]
For the marked scalar powers \(Y^j\mathbf1\), \(j=1,2,3\), the original true backward discrepancy
\[
                     bY^j A-bY^{j+1}/(j+1)
\]
belongs to \(L_{j+1}=hP_{j-1}\). After dividing its transpose by \(B\) this says
\[
 NY^j\mathbf1-Y^{j+1}\mathbf1/(j+1)\in dP_{j-1}(Y).
\]
Likewise \(Nd\in dP_1(Y)\), \(NYd\in dP_2(Y)\) from the actual \(hA\in L_3\), \(hYA\in L_4\). These are the only transposed primitive grades needed for the endpoint argument.

We already have \(P(0)\ne0\). Suppose \(P(1)=0\). The input \(v=P(c)-d\), which is fixed in the original coordinates, has scalar model \(\widehat P(Y)=P(1-Y)\) in the just-established low primitive formulas. It would vanish at every \(Y=0\) site, at all dirty sites, and be nonzero at some quiet nonendpoint site (by (1), \(P\ne0\) there). Its first reverse physical nonzero read has \(Y=x\ne0\) and is quiet. Both strict advances \(Nv,NYv\) are zero there, and their pure errors are multiples of \(d\) by the paid formulas. Thus
\[
                     J(\widehat P)(x)=J(X\widehat P)(x)=0.
\]
Since \(\widehat P(X)=XQ(X)\), \(\deg Q\le1\), the positive real primitive of \(XQ^2\) at nonzero \(x\) gives the same contradiction as for \(P(0)\) in the forward structure proof. Therefore \(P(1)\ne0\).

In particular at the first forward nonzero quiet score, of clock \(p_f=c_i\ne0\), the true input \(C(P(c)-d)\) has its first possible nonzero read. Its forward advance has zero pure error there (in \(dP_2\)) and gives
\[
                         J(XP)(p_f)=0.                       \tag{5}
\]
Here every earlier quiet zero clock is killed by the mark. Similarly in the other direction, at the first reverse nonunit quiet score of reflected clock \(p_r=Y_i\ne0\), the actual transposed input \(Yv\) gives
\[
                       J(XP(1-X))(p_r)=0.                    \tag{6}
\]
As proved below both these selected sites are nonendpoint, so the fit is nonzero at their clocks and these are genuinely first nonzero input readings. The necessity of the scalar formulas themselves did not require a transposed full-order statement.

## 4. A two-sided matched prefix and the additional marker relation

The argument now uses the same paid row comparison in both directions. State the two comparisons explicitly in original physical coordinates:
\[
\begin{array}{c|c|c|c|c}
 \text{scan} & \text{row operator }A_* & \text{clock }X_* &
          \text{first row }\beta_*&\text{second row }h_*\\\hline
 \text{reverse physical} & A&Y& bY & h\\
 \text{forward physical} & N&C& bC & 2(Bd)^\top
\end{array}
\]
The second row in each case is \(2\beta_* A_*-\beta_* X_*\). For the forward comparison this holds since \(bC\,N=(Ac)^\top B\). Also every forward weighted word on \(bC\) equals the \(B\)-weighted transpose of a forward column word on \(c\) under \(A,C\). Its scalar primitive is the usual \(J\); the lower pure errors are exactly contained in \(F_{1+j}=dP_{j-1}\) for weighted costs \(j=1,2,3\). After weighting by \(B\) they are contained in \(h_*P_{j-1}\). Its true cost-four pure errors are in \(BF_5=W\), with the independent fifth accessory \(\sigma=(Bm)^\top\). The original reverse weighted words have these same grade subspaces by the actual \(L_j\) flags. The scalar first-density moments and zero second-density moments in both rows are the original paid scalar order conditions with density \(X\,dX\) (by the reflection \(X=1-c\) for the reverse row). This justifies each paid comparison without assuming order of \(N\).

In both scans the eleven \(h_*\)-active positions have distinct clocks, and at every active position
\[
                     \beta_*/h_* = L X_*/P_*(X_*)
\]
for a nonzero constant \(L\), where \(P_*=P\) in the forward view up to nonzero constant scale, and \(P_*(X)=P(1-X)\) in the reverse view up to scale. In both cases \(P_*(0)\ne0\), and its degree is one or two. The nonendpoint quiet clocks are distinct, with \(P_*\ne0\) there. At most one additional quiet position can share the clock of the *opposite physical endpoint*, which is the very last position of that scan.

Apply the [matched inlet and first two matched score argument](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md#2-a-second-matched-quiet-score-is-forced-before-any-further-active-clock) up through its physical chronology (7), not its fixed-root eliminants. Its inputs are precisely the paid lower states above, the extra fifth row \(\sigma\), the eleven distinct active labels, and the ratio of this displayed form. The requirement of nonzero cubic (6) of that argument holds for degree one as well as degree two: the nonconstant \(P_*\) cannot divide \(X^2(X-p)\) if \(P_*(0)P_*(p)\ne0\), so \(LX^2(X-p)+4P_*(X)Q(X)\) is not identically zero. The rest of its root count and \(V\mathcal D=0\) proof uses only degree at most three. Neither of its first two quiet scores can be the opposite literal endpoint; several of the eleven active rows still follow in the scan. Consequently the first and second quiet scores here are nonendpoint and have distinct clocks. If one has the numerical clock of the final literal endpoint, that endpoint remains much later and does not invalidate the off-pole quiet-newness test at this prefix. This also verifies \(P_*(p),P_*(a)\ne0\) used above.

Thus in each scan the exact first six retained positions are \(t,u,p,\text{quiet }p,a,\text{quiet }a\), at nonzero distinct active labels except that the initial \(u\) may be zero. Since at most one of the six nonendpoint quiet sites can have numerical clock zero in either scan, the first two forward quiet scores occupy two among the first three such physical sites, and the first two reverse quiet scores occupy two among the last three. Their four actual positions are distinct, and so are their matched active peers (active clocks are singleton, and these four quiet numerical abscissae \(c\) are distinct). In particular only three of the eleven active positions are outside the four earliest and four latest active sites. The first quiet scores are now exactly those required in (5),(6).

There is also a new two-sided accessory equation. Use either scan with its actual row operator and clock, abbreviating the latter by \(X\). The [initial calibrated comparison identity](../erk12-nineteen-aligned-fifth-localized-four-five/README.md#2-the-two-comparison-rows-and-their-nonzero-quadratic) defines
\[
 \begin{split}
 V&=(X-p)[\beta(X-p/2)+h_*(1-p/(2t))],\\
 T&=(X-p)[\beta+h_*(1/t+2(X-t)/(t(p-2u)))] .
 \end{split}
\]
The genuine positive advance of \(V\) is
\(V_A=(X-p)[\beta X(X-p)/4+h_*Q(X)]\)
with calibrated affine \(Q\) as in §2 of the cited rank-four exclusion. The genuine final fourth row is
\[
                 T_A=\beta(X^2/3-pX/2)+h_* S_3(X)+k\sigma
\]
for some \(S_3\in P_3,k\). The exact scalar identity
\[
                 T=\frac{4X-2p}{p^2}V-\frac{16}{p^2}V_A
\]
and \(V\mathcal D=0\) already established in the first-six proof imply at the second quiet score \(a\)
\[
                       (T_A)_a=\frac{4a-2p}{p^2}(V_A)_a .
\]
Indeed the additional term in \(T_A\) is a multiple of \(V_A A_*\) and has zero read there since all earlier reverse-comparison \(V_A\) states remain zero. No subsequent unchecked advance of a cost-four state is used.

On the first quiet score at \(p\), one has \(T_A=0\) by strictness, so \(k\sigma_p=\beta_p p^2/6\). On either quiet nonendpoint site \(\sigma_i=b_i m_i=\varepsilon b_i D_5(X_i)\), where \(\varepsilon=1\) for the forward scan, \(-1\) for the reverse scan (by reflection of \(D_5\)); also \(\beta_i=b_i X_i\). Thus \(k\varepsilon D_5(p)=p^3/6\). The exact scalar difference
\[
 \bigl(X^2/3-pX/2\bigr)
   -\frac{4X-2p}{p^2}\frac{X(X-p)^2}{4}
       =-\frac{X^2(6X^2-15pX+10p^2)}{6p^2}
\]
then gives at the second quiet score
\[
              \boxed{\ p^5D_5(a)
                    =a^3(6a^2-15pa+10p^2)D_5(p)\ }.          \tag{8}
\]
Both actual \(b\)-weights, \(D_5(p),D_5(a)\), and \(p,a\) are nonzero. The quadratic \(6a^2-15pa+10p^2\) is strictly positive for real \(p\ne0\) (negative discriminant), independently of the numerical order of the clocks. Equation (8) must hold in both views, simultaneously with (3), (5), (6), and the actual matched prefix ratios. No existence solution of these constraints is asserted.

The scalar checker verifies the reflection, primitive degree bounds, exact calibrated \(T,V,V_A\) identity, marker coefficient identity and counts. The prior fixed-root gate is reused through its pinned structure packet; these are written original-coordinate arguments.

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
