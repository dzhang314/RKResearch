# M4-double live core-free: complete forward invariant rank-one exclusion

**Scoped theorem.** There is no real ordinary lower-triangular width-twenty order-fourteen tableau in the original rank tuple
\[
                (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with zero reverse invariant core, \(C(2)\), live numerical \(q\)-pools and maximal forward clock-invariant rank one.

The proof uses the actual two weighted nonterminal clean rows forced by the visible fourth defect. The earlier dirty rows at the proper clean must number six or seven, independently of all physical head profiles and their possible repeated clocks. We exclude seven using a causal moment recurrence; six by deriving an actual next explicit row and applying a fixed, previously checked finite moment obstruction. The main point of the new argument is that the possible extra affine factor in a rank-one head is handled by exact residue identities at its shared roots, rather than by assuming distinct physical dirty clocks throughout the tableau.

This completes the asserted rank-one chart only. Rank zero is impossible under the same common flag because \(F_3\subset K\subset U_f\) has rank one. Other reverse cores, zero-pool cases, non-\(C(2)\) cases and other rank tuples are not asserted here.

## 1. Actual rank-one primitive laws

Use the common flag of [the M4-double low-product proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-low-products-nine-zero-regular-singleton/README.md), §§1–2,5. Grades are tree order minus one; \(\mathcal P_j\) means real polynomials of degree at most \(j\). Here \(D=L_7'/56\), with \(L_j\) the shifted Legendre polynomial normalized at one. The originally earned terminal data are \(c_s=1,\ b_s\ne0,\ Ae_s=0\). The actual spaces and signed products used below are
\[
 \begin{gathered}
 M_3=\mathbb R d,\quad d=qL(C),\quad 0\ne L\in\mathcal P_1,
 \qquad M_4=q\mathcal P_2(C),\quad M_6=q\mathcal P_4(C),\\
 M_7^0=q\mathcal P_5(C),\quad q\perp E_9+CE_9+C^2E_9,\\
 d\odot f=qP_5(C),\quad b\odot f=qT_2(C)
                                  \quad(f\in F_4).
 \end{gathered}
\tag{1}
\]
In the last line \(P_5,T_2\) depend linearly on \(f\); the notation indicates their degree caps. In particular the scalar \(q\)-moments vanish through degree eleven. At least thirteen distinct numerical labels have nonzero \(q\)-pools, by Vandermonde. We never use \(q\perp E_{10}\).

Write \(K\) for the span of the literal axes with \(b_i=q_i=0\), and \(U=U_f\) for the maximal clock-invariant subspace of \(F_6\). The common flag gives \(F_3\subset K\subset U\), and \(C(2)\) gives \(f_3=1\). Our rank-one premise therefore implies \(F_3=K=U\), a single literal axis. In particular there is no nonliteral invariant component or zero-base residual. Since \(f_4\ge2\), the common visible-fourth argument in §5 of that proof forces exactly two actual nonterminal weighted cleans: the literal first row at zero, and one at a proper root \(r\) of \(D\). Put
\[
                            P=D/(x-r).
\tag{2}
\]
There is a true \(f\in F_4\) with the actual physical identity \(Lf=P\) on each dirty row (\(q_i\ne0\)). We choose its nonzero scale together with that of \(L\) so that \(L=1\) or \(L=x-\rho\). The true ordinary product in (1) makes \(f=0\) at both weighted cleans and terminal. There are thus sixteen physical dirty rows, one literal mask, two nonterminal weighted cleans and the terminal clean. No count of distinct dirty clocks is assumed.

The rank-one forward strip in the common flag is
\[
 \begin{aligned}
 F_6&=U+h\mathcal P_4(C),& F_7&=U+h\mathcal P_5(C),\\
 F_4&\subset U+h\mathcal P_2(C),&
 E_8&=\mathcal P_7(\mathbf c)+U+h\mathcal P_6(C).
 \end{aligned}
\tag{3}
\]
Here \(h\) is a genuine grade-six head, zero on literal \(K\) and at all weighted cleans: the latter follows from \(b\odot h\in M_6=q\mathcal P_4(C)\). For \(F_8\), its scalar part in the \(E_8\) strip of (3) is orthogonal to \(\mathcal P_5\) by the true order-fourteen pairing, and vanishes at the literal first origin (all true pure grades vanish there). Thus the scalar part is a multiple of \(S_0=L_6+L_7\). In particular, after projecting out the sole literal mask,
\[
             \pi f=gR(C),\quad 0\ne R\in\mathcal P_2,\qquad
                         \pi F_8\subset g\mathcal P_6(C)+\mathbb R S_0(\mathbf c),
\tag{4}
\]
where \(g=\pi h\). The projection \(\pi\) is the principal deletion of the physical mask, \(E\) is its coordinate inclusion, and \(T=\pi AE\) is the actual causal principal matrix. All retained scalar bases are one. In formulas on the retained array, a polynomial denotes its vector of values. We retain the terminal, whose actual column is zero.

Every dirty fibre has at most two physical dirty rows, with unequal head values if two. Indeed its actual \(E_7\) trace is full: a row annihilator localized at one clock would lie in \(M_6=q\mathcal P_4\), impossible because its polynomial would vanish at all other dirty labels, of which there are at least twelve. On the dirty fibre, \(E_7=\mathcal P_7(\mathbf c)+U+h\mathcal P_5(C)\) is spanned locally by the unit and \(g\); the sole literal mask contributes nothing on the dirty coordinates. This proves the stated rank restriction. It also applies when that clock is shared with one of the cleans.

The correction caused by the deleted axis is genuinely in grade four upon application of \(A\), because \(U=F_3\) and \(AU\subset F_4\). Thus the full scalar and marked primitive laws in the principal array are
\[
          Tp-Jp\in g\mathcal P_5\quad(\deg p\le6),\qquad
          T(g\mathcal P_4)\subset g\mathcal P_5,\qquad
                            Jp(x)=\int_0^x p(t)\,dt .
\tag{5}
\]
Moreover for any
\[
                     Y=p+g R A_1,\qquad
                         p\in x\mathcal P_4,\ A_1\in\mathcal P_1,
\tag{6}
\]
the true grade-five primitive law gives \(TY-Jp\in g\mathcal P_4\), since \(f,Cf\in F_5\). The true grade-six law gives \(T(CY)-J(xp)\in g\mathcal P_5\), and \(T^2Y-J^2p\in g\mathcal P_5\) by (5). In particular
\[
                              (CT-TC-T^2)Y\in g\mathcal P_5 .
\tag{7}
\]
There is no missing-mask evaluation cut in this rank: \(AU\subset F_4\) pays the full degree-five correction.

## 2. Two fixed physical column primitives

The actual original vector \((xP)(\mathbf c)-CL(C)f\) has scalar degree six and true pure grade-six correction. Clear its lone literal mask entry using \(K\subset F_6\). The resulting true \(v\in E_6\) is physically zero on all dirties and at the first origin, with precisely
\[
                             v=rP(r)e_{i_*}+P(1)e_s ,
\tag{8}
\]
where \(i_*\) is the actual proper clean row. Define the fixed polynomials and scalar
\[
 K_1=J(xP),\quad K_2=JK_1,\quad
        a=\frac{K_2(r)-K_1(r)^2/[rP(r)]}{S_0(r)},\qquad K_H=K_2-aS_0.
\tag{9}
\]
The exact guards in [the regular clean restriction](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-fifth-rank-three-regular-clean-five-seven/README.md), §3 and its checks, prove for every proper role \(r\) that \(rP(r),P(0),S_0(r),K_1(r)\) are nonzero, and \(K_1\) is coprime to the complementary quintic \(P\). In particular \(J(xD/(x-\rho))(r)\ne0\) for any two distinct proper roots \(\rho,r\) of \(D\), taking \(\rho\) as the clean role in the same arithmetic. Also \(S_0\) is nonzero at every proper \(D\)-root (indeed \(S_0=2xL_7\) there). These are purely fixed polynomial facts and do not require the rank-two premises of that earlier actual chart.

Use the true original extension rule on (8), first into \(E_7\), then \(E_8\). By (3)–(4) their projected actual column primitives are
\[
 \pi Av=K_1+gQ_5,\qquad
 \pi A^2v=K_H+gQ_6,\qquad
                     \deg Q_5\le5,\quad\deg Q_6\le6 .
\tag{10}
\]
The first equation at the proper clean (zero head) proves its physical diagonal
\(\delta=K_1(r)/(rP(r))\ne0\). The second follows from the scalar strip in (4) and the actual diagonal square at that first nonzero coordinate: the coefficient of \(S_0\) is exactly \(-a\). In particular both vectors in (10) are zero at all physical dirty predecessors of the proper clean by triangularity. These are original \(A,A^2\) columns with (8), not columns of a purported smaller tableau obtained by arbitrary deletion.

Every earlier dirty head is nonzero: otherwise \(Lf=P\) and \(f=gR\) give a complementary root of \(P\), while its zero value of \(\pi Av\) in (10) gives \(K_1=0\) there. Furthermore, no two dirty rows at the same clock can both precede this clean. Any possible duplicate must lie at a root of \(P\) (as will also follow from the exact profiles below), because at a nonroot \(LRg=P\) fixes a common head. At a duplicated complementary root, their two distinct heads and their two actual zero values of \(\pi Av\) force \(K_1=0\), contradiction. Thus all earlier dirty clocks are distinct and live-headed.

## 3. Actual dirty profiles, including every shared root

First use the true square \(f^{\odot2}\in F_8\) in (4). Write its projected value as \(gQ+\mu S_0\), with \(\deg Q\le6\). At every physical dirty coordinate, multiply this equation by \(L^2R\) and use \(LRg=P\). This gives
\[
                         P^2R-PLQ-\mu L^2 R S_0=0
\tag{11}
\]
at its numerical label, with no division by \(L\) or \(R\). The polynomial has degree at most twelve, so the at least thirteen distinct live pooled labels make it identically zero. Among the five distinct roots of \(P\), at least one is not a root of \(LR\) (degree at most three); there \(S_0\ne0\). Hence \(\mu=0\), and \(PR=LQ\).

We classify profiles using the regular case (constant \(L\) or affine \(L\) coprime to \(P\)) and the singular case \(L=x-\rho,\rho\) one of the complementary roots. The actual fixed functional needed to force the earlier anomalous member at another root will be defined in §4; no assumed predecessor count or distinctness of a later duplicate is used for that argument.

### Regular \(L\)

In the regular case (11) gives \(R=L S_1\) with \(S_1\in\mathcal P_1\setminus0\): if \(L=1\) use \(\deg PR\le6\); if \(L\) is affine use its coprimality. At any dirty clock \(L\ne0\) by the undivided \(Lf=P\). When \(S_1\) is coprime to \(P\), every head is
\[
                           g=P/(L^2 S_1),
\tag{12}
\]
with no dirty denominator zero. All dirty labels are singletons by full local trace.

Otherwise \(S_1\) has one root \(\eta\) of \(P\). Rescale \(g\) to have \(S_1=x-\eta\), and write \(Z_4=P/S_1\). On every dirty label other than \(\eta\) the actual head is \(G=Z_4/L^2\). At \(\eta\) all physical \(f\)-values are zero. We earn the exact pooled deviation equation
\[
                       \sum_{i:c_i=\eta} q_i(g_i-G(\eta))=0.
\tag{13}
\]
For \(L=1\), the scalar moments kill the polynomial \(G\), and \(q\) kills the true head \(g\), giving (13). For affine \(L=x-\lambda\), \(P(\lambda)\ne0\); divide the polynomial \(P\) by \(L\). The vanishing of \(q\cdot f\), compared with the known scalar moments, gives \(\sum_{i\ {\rm dirty}}q_i/L(c_i)=0\). Similarly division of \(P^2\) by \(L^2\) and vanishing of \(q\cdot f^{\odot2}\) give \(\sum q_i/L(c_i)^2=0\), because its second-pole coefficient is \(P(\lambda)^2\ne0\) and the simple-pole sum already vanishes. Dividing \(Z_4/L^2\) into its polynomial, simple-pole and double-pole parts now gives \(\sum q_i G(c_i)=0\). The polynomial parts have degree at most eight, within the true scalar signed degree eleven; masks and cleans have zero signed weights. This proves (13) without imposing a sign on a signed coefficient.

If \(\eta\) is a singleton, its head equals \(G(\eta)\). If it is a pair, neither member has that normal head, since (13) and its two nonzero raw weights would make both normal if either were. The pair's total signed pool is nonzero, since otherwise (13) would make the two heads equal, contradicting full local trace. Such a pair has at most one earlier member at the proper clean, by §2. We shall show in §4 that one earlier **anomalous** member is necessary. All other dirty labels are singleton normal heads.

### Singular \(L\)

Here \(L=x-\rho,\ Z=P/L\), so the original dirty \(f\)-values equal \(Z\) off \(\rho\). The two true moments of \(f,f^{\odot2}\), compared with those of \(Z,Z^2\), give
\[
 \sum_{i:c_i=\rho} q_i f_i=Z(\rho)\sum_{i:c_i=\rho}q_i,\qquad
 \sum_{i:c_i=\rho} q_i f_i^2=Z(\rho)^2\sum_{i:c_i=\rho}q_i .
\tag{14}
\]
These sums only require physically dirty coordinates. If the pole is absent, singleton, or a pair of nonzero total signed weight, the profile is exactly \(f=Z\) throughout the dirties. For the pair assertion use
\((q_1+q_2)(q_1 f_1^2+q_2 f_2^2)-(q_1 f_1+q_2 f_2)^2=q_1 q_2(f_1-f_2)^2\); both raw weights are nonzero.

An exact physical profile is impossible. The true grade-five vector \((xZ)(\mathbf c)-Cf\), clearing its literal mask via \(U=F_3\), would be supported precisely on \(rZ(r)e_{i_*}+Z(1)e_s\). Its first actual primitive at \(r\) gives \(\delta rZ(r)=J(xZ)(r)\). Compare \(\delta rP(r)=J(xP)(r)\) from (8), with \(P=(x-\rho)Z\). Subtraction gives \(J[x(x-r)Z](r)=J[xD/(x-\rho)](r)=0\), contrary to the ordered proper-role guard in §2. This uses \(Z(r)\ne0,r\ne0\), and does not divide by the singular \(L\) at the pole.

Therefore there are precisely two physical dirty peers at \(\rho\), of opposite signed weights. Equation (14) makes their \(f\)-values equal. Their local indicator \(u=e_i+e_j\) annihilates \(q\mathcal P_5(C)\), so \(u\in E_6+\mathbb R e_s\) from \(M_7^0\) in (1). Its pooled ordinary weight \(\omega=b_i+b_j\) is nonzero. Otherwise decomposing \(u\) into its scalar polynomial \(B_6\), true \(F_6\) part and terminal, then pairing with \(b(1-c)p(c)\) for every \(\deg p\le6\), gives
\(\int_0^1(1-x)B_6(x)p(x)\,dx=0\). The scalar component is zero by positivity; the terminal coefficient is zero because the actual indicator and \(F_6\) are terminal-zero. Then \(u\in F_6\) is clock-local and belongs to \(U=K\), impossible because it is supported on physical dirty coordinates. Pooling the true ordinary product \(bf=qT_2(C)\) at this opposite-pool pair now shows its common \(f\)-value zero. Its unequal local heads make \(R(\rho)=0\). Thus \(R=L S_1\) with \(S_1\in\mathcal P_1\setminus0\).

Exactly one physical pole peer precedes the proper clean. In fact the scalar component \(B_6\) of \(u\) satisfies
\[
             \int_0^1(1-x)B_6(x)p(x)\,dx
                          =\omega(1-\rho)p(\rho)\quad (\deg p\le6).
\]
Its unique scalar representer is a nonzero multiple of \(xD/(x-\rho)\): this degree-six polynomial is orthogonal to \((x-\rho)\mathcal P_5\) under \((1-x)dx\) by the defining orthogonality of \(D\) under \(x(1-x)dx\), and positive Gram gives uniqueness up to scale. Applying the actual \(A\) to the decomposition of \(u\), the pure \(F_6\) part advances to \(F_7\) with zero head at \(r\), and the terminal part has zero image. Hence \((Au)_{i_*}\) is a nonzero multiple of \(J[xD/(x-\rho)](r)\) by the ordered guard. At least one physical member must precede the clean. Both cannot by §2. The earlier pole head is nonzero.

If \(S_1\) is coprime to \(Z\), the normal head on every other dirty is
\[
                              g=Z/(L S_1),
\tag{15}
\]
with no denominator zero on those normal rows, and all off-pole labels are singleton. This includes \(S_1=L\) up to scale.

If \(S_1\) has a root \(\eta\) of \(Z\), normalize \(S_1=x-\eta\), write \(H_3=Z/S_1\); on all other dirty labels away from \(\rho,\eta\) the head is \(G=H_3/L\). At \(\eta\), all \(f\)-values are zero, and
\[
                   \sum_{i:c_i=\eta}q_i(g_i-G(\eta))=0.
\tag{16}
\]
Indeed \(q\) kills the true \(Ch\) and \(h\) (both within the true \(E_9\) bank), so \(q\cdot Lh=0\). Also \(q\cdot H_3(\mathbf c)=0\) by scalar moments. The difference vanishes off \(\rho,\eta\); at \(\rho\), \(L=0\) and its total signed pool is zero; at \(\eta\), \(L(\eta)\ne0\). This gives (16). The same raw-weight and full local trace argument as for (13) shows a singleton normal head, or two anomalous heads with nonzero total signed pool and at most one earlier member. Section 4 will again force the latter pair split across the proper clean. This exhausts the singular profiles, including the possibility that the root of \(S_1\) equals the singular pole, already covered by (15).

## 4. Actual clean row: exact predecessor cap, with anomaly refunds

Let \(N\) be the number of earlier physical dirties at the proper clean. By §2 their clocks are distinct, with nonzero heads. In the principal matrix they form the entire strict prefix of that row together with the literal first origin. Its clean diagonal is \(\delta\) and its origin tap \(a_o\).

The marked law (5) annihilates \(g\mathcal P_4\) in this zero-head clean row. If \(N\le5\), Vandermonde forces all its dirty taps zero. Its exact scalar row on \(x,x^2\) would then demand both \(\delta r=r^2/2\) and \(\delta r^2=r^3/3\), impossible since \(r\ne0\). Thus \(N\ge6\). For the monic hull \(V_N\) of the actual preceding dirty clocks the marked nullspace yields a polynomial \(S\) with
\[
                         a_i g_i=\frac{S(t_i)}{V_N'(t_i)},
                                      \qquad\deg S\le N-6 .
\tag{17}
\]
It is nonzero by the same two scalar identities. The exact scalar row through degree six is
\[
                 a_o p(0)+\delta p(r)+\sum_i a_i p(t_i)=Jp(r).
\tag{18}
\]
All selected physical bases are one, including an earlier anomalous peer or a numerically zero dirty clock. There are no assumed ordinary-weight values for these causal taps.

Separate the earlier normal labels with hull \(V\) of degree \(m\) from the earlier anomalies. A normal head means the rational cancelled formula in the respective case in §3, including a possible normal singleton at \(\eta\) while its absence of anomaly is being tested. There is always precisely one earlier singular pole \(\rho\) in the singular cases. For a regular shared root initially allow no earlier anomalous \(\eta\); for a singular shared root initially allow only the earlier pole. In every profile, the dirty sum in (18) vanishes for both \(p=P,xP\). To check this explicitly, the anomalies have \(P=0\). For each normal row its scalar tap from (17) yields the following barycentric numerator for \(p=P\), over \(V'(t_i)\):
\[
\begin{array}{c|c|c}
\text{profile}&\text{earlier anomalous labels}&\text{numerator}\\ \hline
\text{regular, no shared root}&\varnothing&S L^2 S_1\\
\text{regular shared }\eta&\varnothing&S L^2 S_1\\
\text{regular shared }\eta&\eta&S L^2\\
\text{singular, no shared root}&\rho&S L S_1\\
\text{singular shared }\eta&\rho&S L S_1\\
\text{singular shared }\eta&\rho,\eta&S L
\end{array}
\]
For \(\deg S\le N-6=m+(\#\text{anomalies})-6\), each displayed numerator has degree at most \(m-3\). Multiplying by \(x\) gives degree at most \(m-2\). Thus both sums vanish by normal-node barycentric annihilation. This checks the exact two scalar degrees independently of any sign or ordering of the numerical labels.

Consequently the fixed values
\[
 \delta=\frac{K_1(r)}{rP(r)},\qquad
 a_o=\frac{JP(r)-\delta P(r)}{P(0)},\qquad
 \mathcal I(p)=Jp(r)-a_o p(0)-\delta p(r)
\tag{19}
\]
are earned from the actual clean row. As a functional on \(\mathcal P_6\), \(\mathcal I\) annihilates \(P\mathcal P_1\), so is a linear combination of evaluations at the five complementary roots. Put
\[
                         W(x)=\mathcal I_t\left(\frac{P(t)-P(x)}{t-x}\right).
\tag{20}
\]
The weight at a complementary root \(\zeta\) is \(w_\zeta=W(\zeta)/P'(\zeta)\). The fixed arithmetic in [the seventh-predecessor residual proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-fifth-rank-three-regular-clean-seven-exclusion/README.md), §3 and its checks, proves for every proper \(r\):
\[
 \begin{gathered}
 \mathcal Z=-\operatorname{rem}_P(WK_1)\text{ has degree four, is squarefree and coprime to }P,\\
 \mathcal B=-\operatorname{rem}_P(WK_H),\qquad
                 \operatorname{Res}_x(\mathcal Z,\mathcal B+yP)
                       \text{ has degree four and is squarefree in }y .
 \end{gathered}
\tag{21}
\]
In particular \(W(\zeta)\ne0\) at all five complementary roots. Here and below these fixed, exact arithmetic certificates use only \(r,D,P,K_1,K_H,W\) from (2),(9),(19),(20), not any rank-two tableau restriction.

We now force an earlier anomalous \(\eta\) whenever the factor \(S_1\) shares a root with the appropriate complementary polynomial. Suppose in the regular shared-root case that no earlier anomaly occurs. Then all earlier dirties are normal with \(g=Z_4/L^2\), including \(\eta\) itself if it is a normal singleton. The scalar row (17) represents \(\mathcal I(p)\) by the sum of residues at the \(m=N\) normal labels of
\[
                                  \frac{S L^2 p}{Z_4 V}.
\]
The denominator has degree \(m+4\), numerator at most \(m+2\) for every \(\deg p\le6\); the normal live labels are disjoint from the four roots of \(Z_4\). There is no residue at infinity, so the same functional is supported only at the four roots of \(Z_4\). But the independent fixed weight \(w_\eta\ne0\) in (20) is missing; compare the degree-four Lagrange polynomials for the five roots of \(P\). Contradiction.

In the singular shared-root case with no earlier anomalous \(\eta\), the earlier pole \(\rho\) remains, and the normal tap formula (17), using \(V_N=L V\), gives \(a_i=S(t_i)/[H_3(t_i)V'(t_i)]\). Its normal residues are those of \(S p/(H_3 V)\), numerator degree at most \(m+1\), denominator degree \(m+3\). The functional \(\mathcal I\) is therefore supported at the three roots of \(H_3\) and the separately added physical tap at \(\rho\). It again misses \(w_\eta\ne0\), contradiction. Thus in both shared-root cases there is one earlier anomalous physical peer at \(\eta\), with live head, and exactly one later peer. This also excludes mere singleton or absent \(\eta\) roles; we have not counted a normal singleton as an anomaly.

For the now-complete four profiles put \(V=V_m\) for the earlier normal hull; in all cases \(N=m+\nu\), where \(\nu\) is the actual number of earlier anomalous labels. These labels and normal labels are pairwise distinct, and all denominators below are nonzero where they are actually used. At the shared root \(\eta\), write its earlier head as \(k G(\eta)\) and \(e=1/k\); the earlier head is nonzero and differs from \(G(\eta)\), so \(k\ne0,1\). At a singular pole \(\rho\), denote its actual earlier head by \(g_\rho\ne0\). Ordinary partial fraction residue comparison in (18), with the separately added actual anomalous taps from (17), gives the following table. The rational function in its middle column has normal residues equal to the actual normal scalar taps times \(p(t_i)\).
\[
\begin{array}{c|c|l}
\text{profile}&\text{rational function}&\text{at roots of }P\\ \hline
{\rm R0}&S L^2 S_1 p/(PV)& WV=-S L^2S_1\ \text{on }P=0\\
{\rm R1}&S L^2p/(PV)& WV=-S L^2\ \text{on }Z_4=0;\
                                  WV=(e-1)S L^2\ \text{at }\eta\\
{\rm S0}&S S_1 p/(ZV)& WV=-L S_1 S\ \text{on }Z=0;\
                                  WV=S Z/g_\rho\ \text{at }\rho\\
{\rm S1}&S p/(ZV)&WV=-L S\ \text{on }H_3=0;\
                         WV=(e-1)L S\ \text{at }\eta;\
                         WV=S H_3/g_\rho\ \text{at }\rho
\end{array}
\tag{22}
\]
Here R0 means regular with \(S_1\) coprime to \(P\), R1 regular shared root, S0 singular with \(S_1\) coprime to \(Z\), S1 singular shared root. These are profile labels, not polynomial names. In all four cases the rational numerator degree for \(\deg p\le6\) is at least two below the denominator degree, by (17). All normal labels are disjoint from the roots of the denominator's fixed factor, and these roots are simple. The absence of an infinity residue therefore gives the normal residue relation by negating the residual weights at the fixed roots. Explicitly, at a normal fixed root, multiply this weight by \(P'(\zeta)\) and \(V(\zeta)\) to obtain the displayed entry. In R1 the added physical tap at \(\eta\) is \(S(\eta)e L(\eta)^2/[Z_4(\eta)V(\eta)]\); it adds \(e S L^2\) to the negative \(S L^2\) contribution because \(P'(\eta)=Z_4(\eta)\). In S0 the pole is outside the rational denominator and its only tap is \(S(\rho)/[g_\rho V(\rho)]\), giving the stated \(S Z/g_\rho\). In S1 the \(\eta\)-tap is \(S(\eta)e/[H_3(\eta)V(\eta)]\), whose addition to the normal residue gives \((e-1)L S\) using \(P'(\eta)=L(\eta)H_3(\eta)\). Its \(\rho\)-tap is \(S(\rho)/[g_\rho S_1(\rho)V(\rho)]\); multiplication by \(P'(\rho)=Z(\rho)=S_1(\rho)H_3(\rho)\) gives the last entry. These formulas are actual physical taps, including both peers' possible opposite signed pools established in §3, not weights attributed to removed representatives.

For the same four actual profiles, (10) at earlier normal labels gives the two polynomial factorizations
\[
                M K_1+N_0 Q_5=V A_*,\qquad
                 M K_H+N_0 Q_6=V B_* ,
\tag{23}
\]
where
\[
\begin{array}{c|c|c|c}
\text{profile}&M&N_0&\nu\\ \hline
{\rm R0}&L^2 S_1&P&0\\
{\rm R1}&L^2&Z_4&1\\
{\rm S0}&L S_1&Z&1\\
{\rm S1}&L&H_3&2
\end{array}
\]
Every first left side is nonzero by evaluating it at any root of \(N_0\), since \(M,K_1\) are nonzero there. Thus the polynomial reasoning is valid even if a proposed \(m\) exceeds the degree (then already impossible). The degrees in (23) satisfy
\[
                     \deg A_*\le10-N,\quad\deg B_*\le11-N.
\tag{24}
\]
At each root of \(N_0\), multiply (22)'s normal identity \(WV=-SM\) by \(A_*,B_*\) and use (23), canceling \(M\ne0\). This gives \(SA_*+WK_1=SB_*+WK_H=0\) at those roots.

At an exceptional earlier shared root \(\eta\), the actual zero in (10) gives \(Q_5(\eta)=-K_1(\eta)/g_\eta\), and similarly \(Q_6\). Because the actual head is \(k N_0/M\) there, (23) implies
\[
                         VA_*=(1-e)M K_1,\qquad
                         VB_*=(1-e)M K_H\quad\text{at }\eta .
\]
Combining with \(WV=(e-1)SM\) in (22) gives exactly the same two identities, since \(V(\eta)\ne0\). At the singular pole \(\rho\), \(M(\rho)=0\); (10),(23) give \(VA_*=-N_0 K_1/g_\rho,\ VB_*=-N_0 K_H/g_\rho\). In (22) the corresponding relation is \(WV=S N_0/g_\rho\). Their combination again gives the two identities, since \(V(\rho)\ne0\). This earns the missing residue at each actual anomalous root without treating its head as the normal formula.

The identities therefore hold at all five roots of \(P\). By (17),(24), \(\deg(SA_*)\le4,\deg(SB_*)\le5\), and so
\[
                    SA_*=\mathcal Z,\qquad
                         SB_*=\mathcal B+\gamma P
\tag{25}
\]
for a scalar \(\gamma\). By (21), if \(\deg S\ge2\), its two distinct complex roots (distinct since \(S\) divides the squarefree \(\mathcal Z\)) are not roots of \(P\) and both make \(\mathcal B+\gamma P\) zero. The resultant in (21) would have a repeated root at that same \(\gamma\), contradiction. Thus \(\deg S\le1,\deg A_*\ge3\), and (24) yields \(N\le7\). Together with \(N\ge6\), this establishes the exact predecessor count in all four profiles.

## 5. Seven earlier dirty rows are impossible

Suppose \(N=7\). First the actual seventh dirty cannot be explicit. To see this, let its clock be \(d_*\), and label the preceding six dirties \(t_1,\ldots,t_6\), with \(t_7=d_*\). All seven are physically live heads at distinct labels, even in the exceptional peer cases. Write \(V_7=(x-d_*)V_6\) for their full monic hull, and define
\[
                       n_k=\sum_{i=1}^7\frac{t_i^{k+1}}{g_i V_7'(t_i)} .
\]
The row \(\ell_7(v)=\sum v_i/[g_i V_7'(t_i)]\) annihilates \(g\mathcal P_5\). If the seventh dirty were actual explicit, then \(\ell_7 T\) is supported only on the first six dirties and literal origin, by causality and the zero own diagonal. Its dirty restriction annihilates \(g\mathcal P_4\) by (5), hence is \(\vartheta\ell_6\), using the analogous six-node row. Apply (5) to \(x^k,\ 1\le k\le6\), and use the two hull derivatives on the first six nodes to obtain
\[
                          n_k/(k+1)=\vartheta(n_k-d_* n_{k-1}).
\tag{26}
\]
The clean row (17) has the affine numerator \(S=\alpha+\xi x\); its exact scalar row (18) on \(x^{k+1}\), \(0\le k\le5\), gives
\[
                     \alpha n_k+\xi n_{k+1}
                             =r^{k+2}/(k+2)-\delta r^{k+1}.
\tag{27}
\]
If \(\vartheta=0\), (26) gives \(n_1,\ldots,n_6=0\), contradicting (27) for \(1\le k\le5\) (as its right side cannot vanish at all these indices with \(r\ne0\)). This argument does not assume that seven distinct moment weights can be detected using only six moments.

For \(\vartheta\ne0\), put \(m_k=n_k/r^k,\ s=1/\vartheta,\ z=d_*/r,\ \chi=\delta/r,\ u_0=\alpha/r^2,\ u_1=\xi/r\). Equations (26),(27) become
\[
 (k+1-s)m_k=(k+1)z m_{k-1},\qquad
                 u_0m_k+u_1m_{k+1}=1/(k+2)-\chi .
\]
Use \(u=k+2\), and \(F(u)=(u_0+u_1 z)u-u_0s\). Multiplying the second equation by \(u-s\) gives
\((u-s)(1/u-\chi)=F(u)m_{u-2}\) at \(u=2,\ldots,7\). Thus \(F\) is not identically zero. Combining consecutive equations with the first recurrence, cancelling only a possible single resonance \(u=s\), gives
\[
            (u+1-s)(1-\chi(u+1))F(u)
                            =z(u+1)(1-\chi u)F(u+1)
\tag{28}
\]
at at least four paid distinct indices \(u=2,\ldots,6\). Both sides are degree at most three, hence (28) is an identity, also when some evaluated moment vanishes. Since \(\chi\ne0\), compare leading coefficients to get \(z=1\). If \(F\) is affine nonconstant with root \(v\), the root multisets are \(\{s-1,1/\chi-1,v\}\) and \(\{-1,1/\chi,v-1\}\); their sums give \(s=0\), impossible. If it is constant nonzero the two root multisets instead give \(s=1\) by sums and \(0=-1/\chi\) by products, again impossible. This proves the desired prohibition of an actual explicit seventh, including all resonances and \(d_*=0\).

Now take a nonzero pair \(p,A_1\) from the seven-dimensional compensated parameter space (6) whose values \(Y\) are zero at the first six actual earlier dirty rows. Such a pair exists by dimension; its scalar \(p\ne0\), since at least four of those six nodes are normal and live-marked (at most two anomalous labels with \(f=0\)), so \(p=0\) would force the affine \(A_1=0\). More explicitly a live normal \(gR\) is nonzero: in R0, R1 away from \(\eta\), S0 away from \(\rho\), and S1 away from \(\rho,\eta\), the head is the stated normal ratio, so its visible mark \(gR\) is nonzero at every live normal node. The actual origin input also vanishes. By causality \(Y,TY,T(CY),T^2Y\) are zero throughout that prefix. Its commutator (7) is therefore identically zero on the retained array, since the multiplier of degree at most five vanishes at six distinct live-head clocks.

If \(Y\) were nonzero at the seventh dirty, it would be the first nonzero retained coordinate; the zero commutator there equals minus its diagonal square times \(Y\), forcing that diagonal zero. This was just proved impossible. Thus \(Y\) matches all seven. At the proper clean the same first-current identity, with the actual nonzero \(\delta\), gives \(p(r)=0\) (the head is zero there). The actual \(TY,T(CY)\) values then vanish there, and their scalar primitive laws give
\[
                             Jp(r)=J(xp)(r)=0 .
\tag{29}
\]

In a regular profile, the normal input is \((Lp+P A_1)/L\); at any anomaly \(\eta\) the zero \(f\)-value ensures \(p(\eta)=0\), also making \(Lp+P A_1=0\) there. The numerator has degree at most six and is nonzero: if affine \(L\) is coprime to \(P\), its identical vanishing makes \(A_1\) a constant multiple of \(L\), and \(p(0)=0,P(0)\ne0\) force zero parameters; if \(L=1\), the degree bound on \(p\) makes \(A_1\) constant and the same endpoint argument applies. Thus seven distinct earlier dirty roots are impossible.

In a singular profile the normal numerator is instead \(p+Z A_1\), of degree at most five. It is nonzero because its identical vanishing with \(p(0)=p(r)=0\) and \(Z(0),Z(r)\ne0\) forces the affine \(A_1=0\). If only the earlier pole anomaly occurs, there are six normal roots of this numerator. If the additional shared root \(\eta\) occurs, there are five normal roots and \(\eta\) is another since \(Z(\eta)=p(\eta)=0\). Both contradict its degree. Hence \(N=7\) is impossible in every case.

## 6. Six predecessors: the actual next explicit pivot and its two fixed remainders

It remains \(N=6\). Choose a nonzero pair (6) matching zero at all six actual earlier dirties. The same live normal count shows \(p\ne0\); its commutator is zero everywhere by (7) and the six live-head zeros, and (29), \(p(r)=0\) follow at the proper clean as above. Define
\[
                              H=J^2p=xJp-J(xp),\qquad B=x(x-r).
\]
It is nonzero of degree at most seven, and has triple roots at both zero and \(r\) since \(H'=Jp,H''=p\) and all three vanish there. Thus
\[
                         H=B^3(a+b x),\quad(a,b)\ne(0,0).
\tag{30}
\]
No additional polynomial condition or evaluation cut was spent to earn these six matches.

The regular normal numerator \(Lp+P A_1\) is nonzero of degree at most six, with six distinct roots (all earlier normal and the earlier \(\eta\) when present). The singular normal numerator \(p+Z A_1\) is nonzero of degree at most five, with five distinct roots (all earlier normal and the earlier \(\eta\) if present; the pole \(\rho\) does not need to be its root). The second member of any anomalous pair, whether \(\rho\) or \(\eta\), has its \(f\)-value zero, so its input is the same \(p\)-value as its earlier partner, namely zero. If such a later peer occurs before a new nonzero normal input, all previous retained inputs are zero, and both its primitive outputs \(TY,T(CY)\) vanish. Together with the same earlier zero outputs and the unequal two physical heads at that clock, the full primitive forms give \(Jp=J(xp)=0\) there. This gives an extra double root of nonzero \(H\) at a third distinct proper clock, contradicting its degree in (30). Thus no later anomalous peer can be the next retained dirty.

There are sixteen physical dirties and only six before the clean, so the next retained dirty exists, is a normal singleton at a new clock \(d_*\), and its numerator is nonzero there by the preceding exact root counts. It is the first nonzero retained input, and the zero commutator forces its actual diagonal zero. The two actual primitive outputs then vanish through this row and all earlier rows. Its head is live: a proposed dead normal head would lie at a complementary root of \(P\), and the two zero outputs would again give a double root of \(H\) outside \(0,r\). We have thus paid a true prefix consisting of the six earlier dirties, literal proper clean and then one actual normal explicit dirty, with no intervening anomalous or zero-base row. All selected seven dirty clocks are distinct and head-live.

The actual primitive forms on this prefix are
\[
              TY=Jp+gQ_4,\qquad T(CY)=J(xp)+gQ'_5,\qquad H=-gQ_H
                       \quad\text{at its zero outputs},
\]
where \(\deg Q_4\le4,\deg Q'_5\le5,\ Q_H=xQ_4-Q'_5\). At the six earlier dirty rows, the same factorizations and residue refunds (22)–(23) apply, replacing \(K_1,K_H,Q_5,Q_6\) by \(H',H,Q_4,Q_H\), respectively. Their degrees are each one lower: in all four profiles we obtain factors \(A_*,B_*\) with degrees at most \(9-N=3,10-N=4\). The row polynomial \(S\) in (17) is now constant nonzero. Repeating precisely the normal-root identity and the exceptional-root refunds of §4 gives
\[
                      SA_*=-\operatorname{rem}_P(W H'),\qquad
                       SB_*=-\operatorname{rem}_P(W H).
\tag{31}
\]
There is no extra annihilation of a fifth-grade residual in this transfer; the one-degree reduction is from the true full grade-five first primitive on (6) and its true clocked grade-six primitive. At the ensuing new normal explicit label \(d_*\), both primitive outputs vanish and \(V(d_*)\ne0\); the very same two left sides in (23) (with the new polynomials) vanish. Therefore \(A_*(d_*)=B_*(d_*)=0\).

Use the fixed polynomials
\[
 H_j=B^3 x^j,\quad A_j=-\operatorname{rem}_P(W H_j'),\quad
         B_j=-\operatorname{rem}_P(W H_j),\quad
                    \Delta=A_0 B_1-A_1 B_0 \quad(j=0,1).
\tag{32}
\]
Here \(A_j,B_j\) are fixed remainder polynomials, distinct from the compensated affine parameter in (6). By (30),(31) the nonzero pair \(a,b\) satisfies both homogeneous rows \(aA_0(d_*)+bA_1(d_*)=aB_0(d_*)+bB_1(d_*)=0\). Thus \(\Delta(d_*)=0\). [The fixed finite moment obstruction](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-fifth-rank-three-regular-clean-five-complete/README.md), §4 and its two exact modes, verifies that for every proper role \(r\) the polynomial \(\Delta\) has degree seven, and at any root \(d_*\) the two \(A_j(d_*)\) do not vanish simultaneously. Hence the actual nonzero \(H'=Jp\) is a nonzero multiple of
\[
                        F_{d_*}(x)=A_1(d_*)H_0'(x)-A_0(d_*)H_1'(x).
\tag{33}
\]
These fixed role data (32),(33) are exactly the earlier finite lemma's data, with \(\mathcal I,W\) as re-earned from the actual rank-one row in (19),(20). No restriction on \(d_*\) from a hypothetical rank-two chronology is imported.

## 7. The seven selected dirty moments satisfy the impossible fixed system

Use the actual seven dirties through the new explicit pivot, with monic hull \(V_7=(x-d_*)V_6\). Set
\[
                  n_k=\sum_{i=1}^7\frac{t_i^{k+1}}{g_i V_7'(t_i)},\qquad
                                  \mathcal M(x^k)=n_k .
\tag{34}
\]
The moment vector \(n_0,\ldots,n_6\) is nonzero: at most one of the seven distinct clocks is zero, every head is live, and hence at least six distinct support weights are nonzero, detected by Vandermonde through degree six. The row \(\ell_7\) annihilates \(g\mathcal P_5\), and \(\ell_7 T\) is supported only on the earlier six dirties and the actual origin and proper clean, since the pivot's diagonal is zero. The heads at the two cleans are zero. Its dirty restriction annihilates \(g\mathcal P_4\) by (5), hence is a multiple \(\vartheta\ell_6\); write \(\mu\) for its actual coefficient at the proper clean. Testing \(x^k,\ 1\le k\le6\), gives the genuine recurrence
\[
                        n_k/(k+1)=\vartheta(n_k-d_* n_{k-1})+\mu r^k.
\tag{35}
\]
The origin coefficient contributes zero on these positive powers. The proper-clean term is retained even if its numerical label happens to coincide with a selected dirty.

The two true moment zeros \(\mathcal M(P)=\mathcal M(xP)=0\) follow from the rational profiles and genuine shared-root cancellation, without division at any anomaly. Indeed the selected anomaly clocks (if any) are roots of \(P\), so their terms are zero. At normal clocks use \(P/g=L^2 S_1\) in every profile, including singular ones, and cancel the selected anomaly factors from \(V_7'\) there. In R0 the resulting numerator for \(\mathcal M(P)\) is \(xL^2 S_1\) over the seven normal-node hull derivative, of degree at most four. In R1 it is \(xL^2\) over six normal nodes. In S0 it is \(x L S_1\) over six normal nodes. In S1 it is \(xL\) over five normal nodes. In every case this numerator, and the numerator multiplied once by \(x\) for \(\mathcal M(xP)\), have degree at most the number of selected normal nodes minus two. Barycentric annihilation gives both claimed zeros. The last formula uses precisely the earlier \(\rho,\eta\) (their later peers were excluded before the pivot); no other repeated or zero-base weights are added.

Finally the actual zero \(TY\) on all seven dirty nodes gives \(Jp=-gQ_4\), with \(\deg Q_4\le4\). Multiplying by \(C\) and applying \(\ell_7\) kills \(g(xQ_4)\) by degree five. Thus \(\mathcal M(Jp)=0\), or equivalently by (33), \(\mathcal M(F_{d_*})=0\).

We have obtained exactly the nine homogeneous equations of the fixed finite obstruction, namely (35) and the three moment tests \(P,xP,F_{d_*}\), on the eight unknowns \(n_0,\ldots,n_6,\mu\) at \(\Delta_r(d_*)=0\), for an arbitrary real \(\vartheta\). The exact obstruction in the cited rank-two proof, §4, is a standalone polynomial statement that this system has no nonzero solution for **any** such fixed pair of roles and any \(\vartheta\), including all six reciprocal resonances. It verifies nonresonant resultants and all resonant matrix ranks in the finite free algebra of dimension forty-two, at the two split primes 1237 and 1361; its characteristic-zero lift does not require the number of supported points of the moment vector or any rank-two profile. The degree budgets of all three tests are at most six. Our actual nonzero moment vector (34) contradicts that exact statement.

Both possible predecessor counts are excluded, completing the stated real rank-one chart.

## Replay and scope

The new proof is entirely the physical rank-one, causal, polynomial and residue argument above. The fixed polynomial evidence used in (9), (21), (32)–(35) is reproduced by the three earlier arithmetic endpoints; the common low-product/strip flag is also directly pinned. We provide no duplicate arithmetic implementation and no new unrestricted stage bound or Lean-native whole-tableau claim.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
