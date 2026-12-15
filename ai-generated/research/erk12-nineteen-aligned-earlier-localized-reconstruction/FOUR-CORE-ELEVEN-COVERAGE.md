# Exhaustion of the eleven-anchored rank-one-head case

**Result.** In the real, ordinary order-12, width-19 aligned, earlier-localized rank-one-head case, retain the actual localized raw nonunit pole \(p=16\) or \(17\), true \(\operatorname{Ann}(E_6)=h\mathcal P_3(C)+\mathbb R\sigma\), \(hE_9=0\), \(\dim E_7\le15\), a wholly raw \(F_5=U\oplus\mathbb Rw\) with invariant four-core \(F_4\subset U\), and the stated ranks \((f_4,f_5,f_6)=(3,5,7)\). Suppose there are eleven raw stages outside the literal origin, seven living stages there with distinct clocks, and a literal living terminal at clock one. This case is impossible. It includes seven living stages with raw literal origin and eight distinct living stages with living literal origin in these flags. No rawness of \(F_6\) or nonzero terminal pencil is needed.

**Actual terminal marker.** Strictness makes the terminal column of \(A\) zero, and \(c_{19}=1\) implies \(h_{19}=0\). The localized \(\sigma\) is at a clock other than one, so \(\sigma_{19}=0\). The true annihilator puts the literal terminal axis in \(E_6\). Its unique scalar model \(P\) vanishes at the literal origin and has moments \(\int_0^1 X^jP(X)\,dX=b_{19}\) for \(j=0,\ldots,5\). Taking successive differences shows that \(P/X\) is orthogonal to \(\mathcal P_4\) for the positive weight \(X(1-X)\). Thus the terminal scalar model is a nonzero multiple of \(XD_5(X)\); no assumption on the living abscissae is needed for this argument.

**Coverage.** The [first-read reduction](../ERK12-FOUR-CORE-ELEVEN-FIRST-READ.md) yields the initial seeded distinct normalized clocks. If the fourth clock repeats the third, the repeated-third argument below forces a second repeat and the norm argument excludes the two pairs. If the fourth is distinct from the third and the third is noncritical, the [commuting-pair proof](FOUR-CORE-ELEVEN-COMMUTING-REPEAT.md) reduces it to the same third/fourth repeat in the strict comparison. The remaining critical case with distinct third and fourth clocks is excluded in the last section. No swap is asserted to preserve an original physical tableau. Each branch and replay was independently audited; the unrestricted real interval remains **19–20**.

## The common repeated-third proof

The argument in the next two sections is shared by the eleven-anchored case and the [seven-living continuation](FOUR-CORE-CONTINUATIONS.md). Use their actual causal projections, initial seeded distinct nonzero clocks \(1,r,s\), calibrated \(F\), terminal marker, and grade-seven cap. Here \(H=JF\) and \(N=(X-1)(X-r)(X-s)\). A comparison interchange must preserve the first two reads and the ranks used below; it is not an interchange of the physical tableau.

Two support bounds suffice: projected \(E_6\) is onto through site five and projected \(E_7\) supported strictly after site six has dimension at most four. The genuine \(\bar h\mathcal P_3(C)\) and \(\bar h\mathcal P_2(C)\) annihilators give these bounds when the corresponding suffixes have at least four and three distinct active labels.

* In the seven-living case, the first three retained sites are raw. The other four raws have distinct active labels by first-three clearance, and the last four proper living sites have distinct active labels by the reverse primitive. After site five at least one of these lists remains intact. After site six either at least three of the latter list or the entire former list remains. This counts labels within one list, not across the two lists. Reapply clearance after a comparison swap and retain the last-four living guard.
* In the eleven-anchored case the first five have at most two exceptions to the seeded distinct prefix, so the [pooled-moment count](../ERK12-FOUR-CORE-ELEVEN-FIRST-READ.md#prefix-and-support-ranks) gives the first bound. The three-label functional below shows \(\epsilon_eQ(e)\ne0\). There are then still at most two exceptions through site six, so that same count gives the second bound.

No assumption that either repeated pair mixes a raw and a living site is needed in the shared proof.

### The three-label functional

Put \(N=(X-1)(X-r)(X-s),\ Q=XN\), and, on \(X\mathcal P_5\), put
\[
 \lambda P=\sum_{Q(i)=0}\frac{P'(i)}{Q'(i)^2}
          =\sum_{Q(i)=0}\frac{Q''(i)P(i)}{Q'(i)^3}.
\]
The equality is the zero residue sum of \(P/Q^2\), which decays at least quadratically, or ordinary partial fractions. This is exactly the test for clearing seeded scalar values on the four rows \(1,r,s,s\) by projected \(F_6\). Indeed the primitive residuals
\[
 \epsilon P(c)-B\epsilon P'(c),\qquad
 P\in X^2\mathcal P_4,\quad P'(1)=P'(r)=0
\]
form a basis family there, with the first three reads free by Hermite interpolation. The fourth read differs from its scalar value times the seed just by \(-B_{4,3}\epsilon_3P'(s)\), using post-origin indices. Here \(B_{4,3}\ne0\), since otherwise projected \(E_6\) could not surject onto this prefix. Since \(P'(s)\) is a nonzero functional on this family, the test follows, even if the fourth seed is zero. In particular a sixth pure has a non-scalar contrast between the two \(s\)-sites.

The terminal marker gives \(\lambda T=0\). Also \(\lambda H=0\): the grade-five projected lift \(\epsilon F-\omega\) vanishes through the third site, so its advance vanishes through the fourth. Put
\[
 G=JQ,\quad L=J[XQ],\qquad u=B\epsilon Q(c),\quad v=B\epsilon(XQ)(c).
\]
Both lifts have grade at most six and vanish through the fifth site. Their pure differences from seeded \(G,L\) are independent already on the first three sites by Hermite detection. Thus \(\epsilon_eQ(e)\ne0\): otherwise scalar columns have rank at most four through the fifth site including the origin, and those two independent pures give no additional reads there. The sole remaining pure direction cannot give the required six-dimensional projection, by the prefix bound.

### The sixth read

Let \(\mathscr S\) be the projected \(E_7\) supported strictly after the sixth post-origin row. The suffix bound gives \(\dim\mathscr S\le4\). This space contains the terminal axis. The projected seventh pure
\[
                D=v+Bu-Cu
\]
vanishes through the fifth row, with sixth read \((e-f)B_{6,5}\epsilon_e Q(e)\).

If \(B_{6,5}=0\), or if \(e\ne f\), the terminal double-root argument applies. In the nonzero-tap case subtract a multiple of \(D\) to clear the sixth read of **any** projected seventh column already zero through the fifth, without changing its scalar model. Thus for all \(R\in X\mathcal P_5,\ \lambda R=0\), a projected sixth input cleared through the fourth row advances to model \(JR\) in \(\mathscr S\) after the indicated correction. The four tests \((1-t)t^j,\ 0\le j\le3\) have rank at most three there. On the full six-space of \(R\), the moments of \((JR)(t/z)\) have rank four with kernel spanned by \(T,(XT)'\), as in the [first-four moment argument](FOUR-CORE-CONTINUATIONS.md#four-distinct-initial-labels-in-the-noncritical-case). Hence
\[
                          \lambda (XT)'=0.
\]
In addition one of the following determinants vanishes:

If \(D\) has nonzero sixth read, projected \(F_7\) has rank at most four on the first five rows, since its dimension is at most five. At most three of these directions are seeded scalar evaluations by the earlier contrast. Every \(P\in X^2\mathcal P_5\) with \(\lambda P'=0\) gives such an evaluation: clear its derivative by a sixth pure through the fourth and advance. Since scalar evaluation on \(1,r,s,e\) has rank four, \(\lambda P'\) depends only on those four values. Test
\[
                  P=XQ(X)(X-e),\qquad XP.
\]
With \(d_i=Q''(i)/Q'(i)\) for \(i=1,r,s\), the two equations are the vanishing moments of orders zero and one of \(d_i(i-e)/N'(i)\). The three-node Vandermonde kernel is spanned by \(1/N'(i)\), so \(d_i(i-e)\) is constant. Consequently \(B_0=\det[1,d_i,i d_i]_{i=1,r,s}=0\).

For \(B_{6,5}=0\), write \(M_j(P)=\int_0^1 (1-t)t^jP(t/z)\,dt\) for the paid moments of the model \(P\), and use the first-read determinant
\[
    \ell(P)=\det[M(JG),M(JL),M(P)]_{j=0,1,2},\qquad
    \ell(G)\ell(XL)-\ell(L)\ell(XG)=0 .
\]
Indeed \(u,v,Cu,Cv,Bu,Bv\) are in \(\mathscr S\), and \(u,v\) cannot both be supported on the terminal axis, since their genuine models \(G,L\) vanish at least twice at zero but \(T\) vanishes only once. The first nonzero nonterminal read of \(u,v\) kills \(Bu,Bv\) and the terminal axis. The proof in the eleven-anchored first-read note applies verbatim.

For the nonzero sixth read, the shared exact calculation in `erk12-four-core-repeated-third.py` (through the degree-81 and degree-5 coprimality check) excludes \(B_0=0\). The rest of that script records the older independent seven-living checks. For the zero sixth tap, write \(E,P,W\) for the cleared \(\lambda H,\lambda T,\lambda(XT)'-2\lambda T\), dropping the factor \(rsz\) in the last. The saturated \(z\)- then \(s\)-elimination of \(P,W\) against \(E\) has two irreducible factors in \(r\) of degrees 5 and 76. Use their simple places
\[
 (\deg,p,\bar r,\bar s)=(5,47,22,6),\quad(76,43,9,10).
\]
As in the first-read proof a place can be selected for any root of the relevant irreducible polynomial. At each place \(E\) retains degree three in \(s\), and its gcd with the first saturated resultant forces the displayed residue of \(s\). At the first place \(P\) drops from degree five to four in \(z\). Since \(W=0\) implies \(P'=0\) (here derivative with respect to \(z\)), the degree-at-most-four polynomial \(P-zP'/5\) must vanish; its leading coefficient is a unit. Thus \(z\) is integral, but the reduced \(P,W\) are coprime. At the second place \(W\) retains degree four with unit constant term and the reduced gcd with \(P\) forces \(\bar z=36\). The displayed determinant, each moment scaled by \(z^7\), reduces to 10 modulo 43. This excludes the zero tap.

## The common two-pair exclusion

Use the scope and notation of the common repeated-third proof. By that result only \(1,r,s,s,e,e\), with all four labels nonzero and distinct and both repeated taps nonzero, remains when the third and fourth sites coincide. This note excludes it. No proper-node formula or terminal-pencil assumption is used.

### Three polynomial constraints in the original clocks

Write \(a=z,\ b=zr,\ c=zs,\ y=ze\). Hereafter the variable is in the **original** clock scale:
\[
 Q=X(X-a)(X-b)(X-c),\quad P=J[(X-y)Q],\quad
 T=XD_5(X),\quad
 \lambda R=\sum_{Q(i)=0}R'(i)/Q'(i)^2 .
\]
Thus \(P\) is the rescaled \(L-eG\) of the repeated-third proof.

1. The sixth terminal pure lies in the span of the two pures \(\epsilon G-u,\epsilon L-v\), since all three have seeded values through the fourth row. In normalized clocks write its coefficients as \(A,B\). At the fifth row \(T_{\rm norm}(e)=AG(e)+BL(e)\), since its seed is nonzero. At the sixth, \(v_6=e u_6,\ u_6\ne0\), forcing \(A+Be=0\). Consequently \(T-\ell P\) vanishes at \(0,a,b,c,y\) for some \(\ell\), so
\[
                 T=\ell P+(\mu X+n)P',\qquad
                 \mu=132-\ell/6,\quad n\ne0 .
\]
The last assertion uses the linear term of \(T\).

2. The earlier equation \(\lambda H=0\), clearing the squared Vandermonde of the three nonzero labels, becomes
\[
 E(a,b,c)=\sum_{\rm cyc}\Phi(a)(b-c)^2=0,\qquad
 \Phi(t)=-24t^3+(30b+45a)t^2-(60ab+20a^2)t+30a^2b .
\]
Only the evaluations and differences cycle, not the parameters of \(\Phi\).

3. For \(R\in X\mathcal P_5,\ \lambda R=0\), clear the first four reads of its grade-six lift. Multiplication by \(C-yI\) kills the next two as well. Thus all models \((X-y)R\) occur in \(\mathscr S\), where the four paid moments have rank at most three. A nonzero \(V=(X-y)W,\ \deg W\le3\) therefore satisfies, after normalization,
\[
       \int_0^1(1-t)V(t)R(t)\,dt=\lambda R
                          \qquad(R\in X\mathcal P_5).
\]
Indeed the left side annihilates \(\ker\lambda\) and is not identically zero by testing \(R=t^2V\). Put \(M=((i+j+3)^{-1}(i+j+4)^{-1})_{i,j=0}^4{}^{-1}\), the inverse of the displayed five-by-five matrix. Testing \(R=X^{i+2}\) and using \(V(y)=0\) gives
\[
             \sum_{i,j=0}^4 M_{ji} y^j\lambda X^{i+2}=0 .
\]

### A finite free elimination

Let \(P'=\sum_{j=1}^5 q_j X^j,\ q_5=1,\ Q_j=n^j q_j,\ Q_0=0\). Comparing coefficients of the first constraint gives
\[
 Q_j=t_j n^{j-1}-[132+(1/j-1/6)\ell]Q_{j-1},\quad
 (t_1,\ldots,t_5)=(-1,20,-120,300,-330).
\]
Use the equations
\[
 \mathcal A=Q_5-n^5=0,\qquad
 \mathcal B(U)=U^4-Q_2U^3-Q_3U^2-Q_4U-n^5 .
\]
The leading coefficient of \(\mathcal A\) in \(\ell\) is a nonzero constant, a unit at 101. The four roots of \(\mathcal B\) are \(A=n/a,\ B=n/b,\ C=n/c,\ Y=n/y\); from now on \(A,B\) denote these reciprocal roots. This follows from \(Q_1=-1\) and the four nonzero roots of \(P'\).

Work over \(\mathbb Z_{(101)}[n]\), adjoining \(\ell\) and then \(Y\) by \(\mathcal A,\mathcal B(Y)\), hence in a free algebra of rank sixteen. The elementary symmetric functions of \(A,B,C\) are \(Q_2-Y,\ Y^2-Q_2Y-Q_3,\ -Y^3+Q_2Y^2+Q_3Y+Q_4\). Both remaining constraints imply vanishing of elements of this algebra:
\[
 \begin{aligned}
  \widehat E&=\prod_{\operatorname{perm}(A,B,C)} A^4B^3C^3 E(1/A,1/B,1/C),\\
  \widehat V&=\sum_{i,j=0}^4(i+2) M_{ji}\, n^{i+j}Y^{4-j}
                         \sum_{\rm cyc} A^{4-i}BC(B-C)^2 .
 \end{aligned}
\]
The second expression clears the squared Vandermonde in the last constraint and then multiplies by \((ABC)^3Y^4/n\). The norms \(N_E,N_V\) down to the polynomial ring in \(n\) must both vanish.

### Why one finite-field calculation suffices

The exact degree of \(N_E\) is at most 600: assign \(n\) weight four, and \(\ell,Y,A,B,C\) weight five. Both monic reductions are weight nonincreasing. Each reciprocal \(E\) factor is a homogeneous polynomial of degree five, so the rank-sixteen norm has weight at most \(16\cdot150\), by cancellation of the basis weights in each determinant term.

Also \(n^{300}\mid N_E\) in characteristic zero. At \(n=0\) the four simple \(\ell\)-branches are indexed by the vanishing factor \(132+(1/j-1/6)\ell,\ 2\le j\le5\). On the formal lift of branch \(j\), \(Q_i\) is a unit for \(1\le i<j\), while \(Q_i\) has valuation at least \(i\) for \(i\ge j\) by descending from \(Q_5=n^5\) in the recurrence. The Newton polygon of \(\mathcal B\) therefore gives \(j-2\) unit roots and \(m=6-j\) roots of valuation \(\tau=5/m\).

For each branch sum over the 24 ordered triples of distinct root positions, as required by the norm and permutation product. A triple of three small roots contributes at least \(5\tau\). For two small roots and one unit in coordinate \(A,B,C\) respectively, the bounds are \(\tau,2\tau,2\tau\), since the maximum individual exponents of the homogeneous reciprocal polynomial are \(4,3,3\). All other contributions are nonnegative. The four lower bounds are thus \(150,100,50,0\), giving 300.

The exact replay computes the two norms modulo 101 by successive four-by-four multiplication determinants. It finds degrees and orders at zero \((600,300),(240,140)\), with monic gcd \(n^{140}\). In particular the characteristic-zero polynomial \(N_E/n^{300}\) has both leading and constant coefficients units at 101. Any nonzero characteristic-zero root \(n\) would thus be algebraic and a unit at any place above 101, impossible by the gcd. This proves the exclusion without any integrality assertion about the actual tableau entries.

## Eleven anchored raws: exclusion of the critical third clock

Use exactly the eleven-anchored first-read hypotheses and notation, so \(s=1/2\) is the only critical possibility. For this statement assume \(d\ne s\); \(d=s\) is covered by the repeated-third and consecutive-pairs arguments. We show that a critical third clock is impossible.

The retained coordinates have six post-origin raws with distinct clocks and nonzero head reads, and seven post-origin living sites with distinct clocks. A repeated pair is thus one of each, and no label occurs three times outside the origin. The prefix surjectivity of projected \(E_6\) allows up to two exceptional positions anywhere among six post-origin rows, as in the repeated-third proof. Reorder only commuting rows of the strict comparison, preserving its paid identities.

### Only two configurations need attention

Write
\[
 v=\epsilon F-\omega=B\epsilon F',\quad Cv=B(C\epsilon F'+v),
 \quad H=JF,\quad T=XD_5(zX).
\]
Because \(F'(s)=0\), \(v\) vanishes through the fourth position, and through the fifth if \(d\ne e\). In any adjacent equal pair with \(v\) zero at the first member it is **nonzero** at the second: if both vanished, the living member would give \(F=0\), contradicting the raw member's nonzero head.

When \(d\ne e\), the first five clocks are distinct nonzero and seeded. Indeed the rank-two-exception proof of the seven-living critical note uses only prefix surjectivity and the four seeded sixth pures \(F,XF,H,T\) through this point (meaning their seeded values, with the actual terminal scale). Briefly, failure would force rank at most two, with at least four distinct nonzero seeded labels needed since the two independent columns \(\omega,C\omega\) are already scalar reads. The identical cubic check at \(1,r,s,t\) in that proof excludes rank two.

The [critical six-label rank argument] now applies through its five-site detection: \(F,XF,H\) detect the sixth pures and the first five sites detect the seventh pures. A sixth row on which \(v\) is also zero is impossible: all three sixth pures remain seeded, so surjectivity forces a sixth distinct nonzero seeded clock, excluded by that argument.

Consequently, when \(d\ne e\) we may assume \(e=f\). Indeed if \(e\ne f\), the vanishing commutator of \(Q=(X-d)F'\) gives \(B_{6,5}=0\). Then \((f-d)v_f=0\), so \(f=d\). Also \(v_f=B_{6,4}\epsilon_d F'(d)\ne0\), and \((e-d)v_e=0\) with \(v_e=B_{5,4}\epsilon_d F'(d)\) forces \(B_{5,4}=0\). Interchanging the fourth and fifth sites gives \(e=f\) in the new order. If initially \(d=e\) and \(B_{6,5}=0\), interchange the fifth and sixth first: \(f\ne d\) by the no-triple property, reducing to \(d\ne e\).

### A commuting repeat forces another

Suppose \(d=b,\ e=f=a\ne b\). Both grade-five inputs
\[
                          Y=(v,\ \epsilon(X-b)F')
\]
vanish through the fourth site. Their seventh-pure commutators \(B(CY+BY)-CBY\) vanish through the fifth, hence identically by detection. The fifth and sixth reads of \(Y\) are independent since \(v_e=0,\ v_f\ne0,\ \epsilon_e(a-b)F'(a)\ne0\). At the seventh clock \(g\ne a\), comparing coefficients gives
\[
 (g-a)(B_{7,5}Y_5+B_{7,6}Y_6)=B_{7,6}B_{6,5}Y_5,\qquad
 B_{7,6}=B_{7,5}=0 .
\]
Thus \(g\) can pass this pair. If \(g\ne b\), the gate gives \(v_g=0\); putting \(g\) first among these three yields six sites with \(v=0\), impossible as above (the only possible exception is \(g\)). Therefore \(g=b\). In addition \(B_{5,4}=0\) because \(v_e=0\) and \(\epsilon_b F'(b)\ne0\); and \(B_{6,4}=0\) by the gate for \(Cv\) since \(v\) vanishes through the fifth site and \(a\ne b\). So the two pairs are mutually untapped in the comparison.

For either pair clock \(t=a,b\), the sixth pures
\[
             (C-tI)\omega,\quad \epsilon H-Bv,\quad
             \epsilon T-\kappa e_{19}
\]
have seeded readings at both members: \(Bv\) is zero through site seven by the cross-tap zeros just proved. The equality-of-seeded-values test is a nonzero contrast on the sixth pures, since \(\omega\) fails it at the raw and living pair. Hence the three pures have rank at most two. Restricting to \(1,r,s\) and using \(a\ne b\) gives
\[
        S=\det[F,H,T]_{1,r,s}=0,\qquad
        S_1=\det[XF,H,T]_{1,r,s}=0 .
\]
On the strict suffix after site seven there are six positions with at least three active \(\bar h\)-labels. Otherwise the ten ordinary moments force zero pooled reads, while the four raw labels outside \(\{a,b\}\) must each occur actively later by the first-read counting argument. Thus the supported grade-seven space there has dimension at most three by \(\bar hP_2(C)\). Its terminal axis is killed by all four paid moments \(M_j\), so \(Bv,CBv,B^2v\) there yield
\[
                     \operatorname{rank} M[H,XH,JH]\le2.
\]
Let \(D\) be its minor on \(j=1,2,3\), scaling each moment by \(z^7\). After removing contents and factors from \(rz(r-1)(2r-1)\) of the three initial polynomials, the exact replay finds
\[
 \gcd(\operatorname{Res}_z(S,S_1),\operatorname{Res}_z(S,D))=r^6
\]
up to rational content. This contradicts \(r\ne0\).

### A noncommuting repeat cuts the seventh rank

It remains to consider \(d=e=a,\ B_{6,5}\ne0\). Since \(v_e=B_{5,4}\epsilon_d F'(a)\ne0\), the fourth row is seeded and \(a\notin\{0,1,r,s\}\). Let
\[
  N=(X-1)(X-r)(X-s)(X-a)
\]
and let \(\lambda\) annihilate the three-dimensional seed-divided restriction of projected sixth pures to \(1,r,s,a\) (the first member of the pair). In particular \(\lambda F=\lambda(XF)=\lambda H=\lambda T=0\).

The seventh pure \(B(Cv+Bv)-CBv\) vanishes through the fifth site but has sixth read \((a-f)B_{6,5}v_e\ne0\). Thus the rank of the seventh pures through the fifth site is at most four, and among those, the subspace with seeded values at the pair has rank at most three, by the contrast of \(\omega\).

The polynomials \(P\in X^2\mathcal P_5\) with seeded values through the fifth site in this seventh-pure restriction therefore form a space of dimension at most five (four distinct labels, evaluation kernel of dimension two). They include all five dimensions of \(\lambda P'=0\): clear the derivative by a sixth pure through the fourth site and strictly advance. Hence they are exactly that kernel. In particular \(X^2N,X^3N,XT\) belong, the last by the marked terminal axis. Thus
\[
 \operatorname{rank}[F,XF,H,X^2N',X^3N']_{1,r,s,a}\le3,
 \qquad \lambda(XT)'=0 .
\]

For the five four-row minors in lexicographic column order, clear contents and factors from \(ra(r-1)(2r-1)(a-1)(a-r)(2a-1)\). The gcd of the \(a\)-resultants pairing the first minor with each other is, up to content,
\[
 r q^2 w,\quad q=18r^3-39r^2+25r-3,\quad
 w=196r^4-672r^3+713r^2-147r+7.
\]
If \(q=0\), the first three reads give \(\det[F,XF,H]_{1,r,s}=0\), hence \(\epsilon H-Bv=(\alpha+\beta C)\omega\) globally by sixth-pure detection on those three sites. At the repeated pair \(Bv=0\) and \(v\) has a contrast. Thus \(\alpha+\beta a=0\) and \(H(a)=0\). Also \(\det[F,XF,H]_{1,r,a}=0\). The replay checks that after the same clearing their \(a\)-resultant is coprime to \(q\).

Finally \(w\) is irreducible with simple place \(\bar r=34\bmod37\). The first cleared minor retains degree two in \(a\) there, so \(a\) is integral, and the gcd of all five reductions forces \(\bar a=14\). At this place \(P(z)=\det[F,XF,H,T]_{1,r,s,a}\) reduces to
\[
                   -15z^5+17z^4+3z^3-12z^2+9z+2 .
\]
In particular the first three columns are independent, so \(P=0\) and \(\lambda(XT)'=0\) imply \(P'(z)=0\) by \((XT)'=2T+z\partial_z T\). But \(P\) has unit leader and squarefree reduction, a contradiction. This excludes the last critical configuration.

Replay the three sections with `python3 ../erk12-four-core-eleven-third-first-read.py`, `python3 ../erk12-four-core-eleven-consecutive-pairs.py`, and `python3 ../erk12-four-core-eleven-critical.py`.
