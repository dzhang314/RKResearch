# Full-eleven M3-double: the missing-local-direction triple is impossible

**Scoped theorem.** Consider the original real ordinary lower triangular width-twenty order-fourteen rank tuple
\[
          (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,18,20)
\]
with zero maximal reverse invariant core, \(C(2)\), and live numerical \(q\)-pools. Suppose there are two literal joint-zero masks, two nonterminal ordinary-weighted clean rows, and the maximal clock-invariant forward part \(U\) of \(F_6\) has rank three with \(F_5\cap U=K\), the literal two-axis mask space. This entire missing-local-direction branch is impossible. Together with the pure-indicator result, this excludes all rank-three \(U\) branches of the specified two-mask allocation. The literal rank-two \(U=K\) alternatives are separate.

## 1. The actual supporting pair must precede the proper clean

Use §3 of the [two-mask profile reduction](../dirk14-width-twenty-marked-full-eleven-m3-corefree-two-mask-profile-reduction/README.md). The actual nonterminal clean rows are the literal first origin and the proper fixed Lobatto root \(r\); the terminal has \(c_s=1,b_s\ne0,Ae_s=0\). Write
\[
 D=L_7'/56,\qquad P=D/(x-r),\qquad Z=P/(x-\rho)
\]
where \(\rho\) is a different proper Lobatto root. There are fifteen physical dirty rows at thirteen numerical labels. The single repeated dirty fibre is a triple at \(\rho\), consisting of the two ordinary-zero dirty rows \(i<j\) and a third ordinary-weighted dirty \(\ell\). Their three physical \(q\)-entries are nonzero, with \(M=q_i+q_j+q_\ell\ne0\). The rank-three invariant space is \(U=K+\mathbb R u\), where \(u\) is supported precisely on \(i,j\), with \(u_i=1,\ u_j=-q_i/q_j\ne0\). The actual cleared grade-five vector \(z\) and its clock multiple \(Cz\) both belong to \(F_5\), with
\[
 F_5=K+z\mathcal P_1,\quad
 F_6=K+\mathbb Ru+z\mathcal P_2,\quad
 F_7=K+\mathbb Ru+z\mathcal P_3 .
\]
Both \(u,z\) are zero at the two cleans and terminal. At any other dirty label \(t\ne\rho\), the actual head value is \(z_t=Z(t)\), with no other dirty repetition. At the triple \(z_i\ne z_j,\ z_\ell=0\), and the two paid local moment equations are
\[
 q_i z_i+q_j z_j=M Z(\rho),\qquad
 q_i z_i^2+q_j z_j^2=M Z(\rho)^2 .
\tag{1}
\]
In particular the determinant of the two columns \(u,z\) at the pair is \(z_j-u_jz_i=M Z(\rho)/q_j\ne0\). The actual fifth vector \(w=(C-\rho I)z\) has value \(P(c)\) at **all** physical dirties, including the triple, and zero at both cleans, \(K\), and the terminal. These are all consequences of the genuine prior \(B_{11}=E_{10}+CE_{10}\) pairing, not of \(q\perp E_{11}\).

Let \(T\) be the principal array obtained just by deleting the two literal masks and terminal, keeping all three dirty peers in true chronology. Since \(K=F_4\), every scalar/marked input in the following laws can be lifted with its mask entries cleared in the actual indicated grade. Removing the final column also makes no causal change. Use \(Jp(x)=\int_0^x p(t)\,dt\). For \(f\in\mathcal P_5,L\in\mathcal P_1\) and \(p\in\mathcal P_6,Q\in\mathcal P_2,\eta\in\mathbb R\) the genuine primitive laws are
\[
\begin{split}
 T(f+zL)-Jf&\in \mathbb Ru+z\mathcal P_2,\\
 T(p+zQ+\eta u)-Jp&\in \mathbb Ru+z\mathcal P_3.
\end{split}
\tag{2}
\]
Here a scalar polynomial means its numerical evaluations. Applying the degree-six law to the degree-five primitive and clock-multiplied input, and using \(xJf-J(xf)=J^2 f\), gives
\[
                (CT-TC-T^2)(f+zL)\in\mathbb Ru+z\mathcal P_3 .
\tag{3}
\]
In particular all scalar primitives through degree six are exact at the actual weighted cleans and at \(\ell\), where both head directions vanish. This also gives zero \(Tu\) and zero genuine marked images at those rows.

The actual proper-clean axis has scalar cardinal \(H_r=xP/(rP(r))\) modulo its genuine \(F_6\) and the terminal axis. Thus its actual column outside the masks has profile \(JH_r+\lambda u+zQ_3\), \(Q_3\in\mathcal P_3\), and its own diagonal is \(\delta_r=JH_r(r)\ne0\). Use the [fixed diagonal guard](../dirk14-width-twenty-marked-c2-fourteen-live-two-clean-five-before/README.md) and the [ordered distinct proper-root primitive guard](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-complete/README.md). In particular \(JH_r(\rho)\ne0\). The actual entry of this column at \(\ell\) is exactly \(JH_r(\rho)\), so **\(\ell\) is physically after the proper clean** by triangularity. Also any normal dirty predecessor (a dirty row outside the triple) has nonzero \(Z(c)\): if zero, it is at another proper fixed root of \(P\) and its zero clean-column value would require the corresponding ordered primitive zero. At dirty numerical zero or \(r\), the values are nonzero since these are not roots of \(Z\).

Now take the genuine grade-six input
\[
                    C(C-rI)\bigl(Z(\mathbf c)-z\bigr)
\tag{4}
\]
with literal mask entries cleared. Its scalar polynomial is \(x(x-r)Z=xD/(x-\rho)\), of degree six, and its marked part lies in \(z\mathcal P_2\subset F_6\). Its numerical values are zero at all normal dirties and both cleans; thus its only possible entries affecting the proper clean come from the supporting pair (the weighted third and terminal are later). Its actual primitive at the proper clean is \(J[xD/(x-\rho)](r)\ne0\) by the same ordered fixed proper-root guard with the two roots exchanged. But the actual clean row annihilates \(u\), by (2), so if only one supporting peer were earlier its tap would be zero, since its \(u\)-entry is nonzero. Therefore both supporting peers are physically before the proper clean. Their entire local pair is present in that prefix. No sign or nonzero sum of the supporting **subpool** \(q_i+q_j\) was used.

## 2. The proper clean must follow at least six distinct dirty labels

Let \(m\) count distinct dirty labels strictly before the proper clean, including a possible dirty clock zero and counting the shared supporting label once. All normal dirty predecessors have nonzero head as just proved. At least three distinct proper dirty labels other than \(r\) precede that clean: otherwise the scalar polynomial \(x(x-r)\) times the square of the hull of at most two such labels has degree at most six, zero numerical values on all accessible nodes, but nonzero oriented integral from zero to \(r\).

For any scalar polynomial \(p\) of degree at most five put \(\mu=p(0)/P(0)\), \(f=p-\mu P\). The genuine grade-five compensated input \(v=f(\mathbf c)+\mu w\), with cleared masks, has numerical values \(p\) on every dirty row, zero at the literal clean origin and \(f(r)\) at the actual proper clean. Its commutator is (3). If \(p\) vanishes on all \(m\) predecessor labels, all strict prefix inputs vanish. At the clean pivot the pure commutator is zero and equals \(-\delta_r^2 f(r)\). Hence \(p(r)=p(0)P(r)/P(0)\).

For \(m\le4\), choose \(p=xV_m\) where \(V_m\) is the monic hull of the predecessor labels. It forces \(r\) among those labels. Then \(p=V_m\) also forces zero among them. These two labels plus the three other proper donors just proved require \(m\ge5\). Thus \(m\le4\) is impossible.

If \(m=5\), use \(p=V_5\), so the actual clean pivot gives \(f(r)=0\), while \(f(0)=0\) by construction. The commutator of this compensated input vanishes through those five distinct predecessor labels by causality, including both members of the supporting pair. By (1), evaluating a vector from \(\mathbb Ru+z\mathcal P_3\) at the two support rows gives an invertible two-by-two system on its invariant coefficient and its multiplier value at \(\rho\). Thus its invariant coefficient and multiplier value at \(\rho\) are zero. Its multiplier has four additional distinct zero values at the four other live predecessor heads, so it is identically zero. The next distinct dirty debut, say \(t_6\), occurs after the proper clean. Until that debut every numerical input is zero, including any interposed weighted third at \(\rho\). The zero commutator at \(t_6\), whose input is \(V_5(t_6)\ne0\), forces its actual diagonal zero. Consequently both \(Tv\) and \(T(Cv)\) vanish through that sixth distinct dirty row and the proper clean.

The scalar polynomial \(f\) is nonzero: if \(V_5=\mu P\), all five predecessors would be at roots of \(P\), contrary to the four normal live heads proved by the proper-clean column. Set \(H=J^2 f\). The zero exact clean primitive reads of \(v,Cv\), and \(f(0)=f(r)=0\), show that \(H\) has triple roots at zero and \(r\), and \(\deg H\le7\). If the sixth head were zero, its distinct clock would be a root of \(Z\), hence different from zero, \(r\), and \(\rho\); the two zero images at that row with \(u=0\) would yield \(H'(t_6)=H(t_6)=0\). A third double root is impossible. Hence all five normal heads among the six distinct labels are live.

Put \(B=x(x-r)\) and \(H=B^3 T_1,\ H'=B^2 Q_1\), where \(\deg T_1\le1,\ Q_1=3B'T_1+BT_1'\). By (2) and \(xJf-J(xf)=H\), the two zero images imply that, on the six-label physical prefix including both supporting peers,
\[
                       H'=-a u-zF_2,\qquad H=-d u-zF_3,
               \qquad \deg F_2\le2,\quad\deg F_3\le3
\tag{5}
\]
for actual constants \(a,d\). At each normal label different from zero and \(r\), divide out the nonzero \(B^2\) from the cross of (5) to see that \(BT_1F_2-Q_1F_3=0\). At a normal endpoint label, the two primitive values are zero and the nonzero head forces both \(F_2,F_3\) to vanish there, giving the same cross without division. At \(\rho\), multiply each of the two physical equations in (5) by the local \(q\)-weights and sum over \(i,j\). The \(u\)-terms cancel, and their \(z\)-sum is \(M Z(\rho)\ne0\). If \(q_i+q_j\ne0\), these two equations give the same cross with nonzero effective head \(M Z(\rho)/(q_i+q_j)\). If \(q_i+q_j=0\), they give \(F_2(\rho)=F_3(\rho)=0\) directly. So the cross vanishes at six distinct labels. Its degree is at most five, hence it vanishes identically.

The orders of \(T_1,Q_1\) at both endpoints zero and \(r\) agree: writing \(T_1=(x-e)^k t\) at an endpoint \(e\) of \(B\), the leading coefficient of \(Q_1\) there is the nonzero \((3+k)B'(e)t(e)\). It follows from the cross that \(F_3=B L_1\) for affine \(L_1\), and \(T_1F_2=Q_1 L_1\). At every normal nonendpoint dirty label, (5) therefore gives \(B^2T_1+Z L_1=0\). Multiplying by \(x-\rho\) and using \(P=(x-\rho)Z\) gives the vanishing of
\[
                         (x-\rho)B^2 T_1+P L_1
\tag{6}
\]
at such labels. It vanishes at \(\rho\) as well, since \(P(\rho)=0\). At any normal endpoint dirty label \(e\in\{0,r\}\), (5) and the live head force \(F_2(e)=0\). In \(T_1F_2=Q_1 L_1\), cancel the equal orders of \(T_1,Q_1\) at this endpoint; the remaining quotient is nonzero there, so \(L_1(e)=0\). This pays the same vanishing of (6) at an endpoint label without division by \(B(e)\).

Thus (6), of degree at most six, is \(\gamma(x-t_6)V_5\). At zero and \(r\), \(V_5=\mu P\), and \(P\) is nonzero at both. Evaluation at these two endpoints gives \(L_1=\gamma\mu(x-t_6)\) identically. Subtracting the common term \(P L_1\) yields
\[
                           (x-\rho)B^2 T_1=\gamma(x-t_6)f .
\tag{7}
\]
The left is nonzero and has order at least \(2+\operatorname{ord}_e T_1\) at each endpoint \(e\), while \(f=H''\) has order exactly \(1+\operatorname{ord}_e T_1\). Consequently \(x-t_6\) would have to vanish at both zero and \(r\). Impossible. This is the actual \(m=5\) exclusion with the two physical supporting peers, and accommodates a zero supporting subpool.

## 3. The causal local projection and its correctly cut grade-five inputs

Now \(m\ge6\). In the principal nonmask array \(T\), remove the earliest supporting peer \(i\) by the actual local projection \(\pi\) along \(u\), retaining the other coordinates and replacing coordinate \(j\) by its difference from \(u_j\) times coordinate \(i\). Let \(E\) reinsert zero at \(i\), so \(\pi E=I\), and put \(T_*=\pi T E,\ \beta=\pi\mathbf1,\ g=\pi z\). All of these intertwinings commute with the numerical clocks, and the matrix \(T_*\) is lower triangular in actual retained order, since the subtraction uses only the earlier supporting row. There is no new smaller RK tableau assumed. All ordinary clean coordinates are untouched. Before the proper clean, the retained dirty list consists of \(m\) distinct labels (normal rows and the single retained peer \(j\) at \(\rho\)). The weighted third \(\ell\) is later. At normal dirty predecessors \(\beta=1,g=Z(c)\ne0\); at \(j\),
\[
                    \beta_j=1-u_j,\qquad
                    g_j=z_j-u_jz_i=M Z(\rho)/q_j\ne0 .
\tag{8}
\]
The literal clean origin remains a zero row, base one and head zero. Thus all \(m\) projected dirty heads before the proper clean are live, even if the supporting base \(\beta_j=0\).

The omission correction for a general grade-six lift is in the projection of \(T\mathbb Ru\subset F_7|_{\rm ext}\), by (2). Consequently the full law
\[
          T_*(\beta p+gQ)-\beta Jp\in g\mathcal P_3
                       \quad(\deg p\le6,\ \deg Q\le2)
\tag{9}
\]
is true. However a grade-five lift \(v=f+zL,\ \deg f\le5,\deg L\le1\) only has the sharpened quadratic discrepancy under the **actual omission cut**
\[
                              f(\rho)+z_i L(\rho)=0 .
\tag{10}
\]
Under (10) the lifted input already has zero omitted entry, so after projection \(v_*=\beta f+gL,\ T_*v_*-\beta Jf\in g\mathcal P_2\). Its clock multiple also has zero omitted entry and is genuine grade six. Applying (9) to its first primitive and using the scalar integration identity as in (3) gives
\[
                           (CT_*-T_*C-T_*^2)v_*\in g\mathcal P_3 .
\tag{11}
\]
Both equations are paid on the genuine cut, not by an assertion that \(u\in F_5\).

### 3.1. A nonexceptional earliest supporting value

Suppose \(z_i\ne Z(\rho)\). Given **any** numerical polynomial \(p\in\mathcal P_5\), choose the unique affine \(L\) satisfying
\[
                    L(0)=p(0)/Z(0),\qquad
                    L(\rho)=-p(\rho)/(z_i-Z(\rho)),
                    \qquad f=p-ZL .
\tag{12}
\]
Here \(Z(0)\ne0,\rho\ne0\) and the other denominator is the present case guard. Both degrees are allowed; \(f(0)=0\) and (10) holds. Thus the projected input \(v_*\) is zero at the literal clean origin, has value \(p(c)\) on every normal dirty predecessor, and at the retained peer has the value
\[
                  v_{*j}=v_j=\frac{z_i-z_j}{z_i-Z(\rho)}\,p(\rho).
\tag{13}
\]
The fixed multiplier is nonzero. In particular the physically retained peer is an input witness even if its scalar base in (8) equals zero. This gives the full degree-five polynomial hull tests on the whole retained dirty prefix before the clean.

Choose \(p\) successively as the hull of the first four and the first five distinct retained dirty labels. Their commutators in (11) vanish through the respective earlier four live heads, so are identically zero. Each compensated input first pivots at the next physical retained dirty row, with nonzero value including (13) if appropriate. These two pivots force the fifth and sixth projected diagonals zero. The commutator of the first hull input at the sixth then reduces to
\[
                 (c_6-c_5)(T_*)_{65}\,v_5=0
\]
in the notation of this retained dirty sequence. There is no other intervening retained row (the proper clean is later), and all earlier numerical inputs and their images through the fifth are zero except the fifth input. Thus the actual fifth-to-sixth retained tap is zero as well.

### 3.2. The exceptional earliest supporting value

Suppose \(z_i=Z(\rho)\). From (1), \(q_j(z_j-Z(\rho))=q_\ell Z(\rho)\ne0\); subtracting the first relation times \(Z(\rho)\) from the corresponding square relation gives \(q_j(z_j-Z(\rho))z_j=0\). Therefore \(z_j=0,\ q_\ell=-q_j\).

For this case choose \(p\in\mathcal P_5\) with \(p(\rho)=0\), let \(L(0)=p(0)/Z(0)\), choose \(L(\rho)\) arbitrarily, and again put \(f=p-ZL\). This gives \(f(0)=0\) and (10). On normal dirty predecessors the input is \(p(c)\), while its actual retained value at \(j\) is \(-Z(\rho)L(\rho)\), independently assignable. If \(j\) is among the first six retained dirty rows, this supplies the same two successive pivot tests as in §3.1. In fact, for a fifth or sixth pivot at a normal dirty choose \(p=(x-\rho)\) times the hull of all earlier normal dirty labels, and \(L(\rho)=0\). Its degree is at most five: for the sixth normal pivot in this case at least one of the previous five is \(j\), and for the fifth there are at most four predecessors. If the pivot is \(j\), take \(p=0\) and \(L(\rho)\ne0\). These inputs are zero strictly before their respective pivot and nonzero there. Their (11) commutators vanish on four prior live heads. They therefore give zero fifth and sixth diagonals and the same zero consecutive tap.

It remains only the exceptional case where \(j\) occurs after the first six retained dirty rows. These rows are all normal. Choose the actual grade-five compensated input \(v=Cz-xZ(\mathbf c)\), with masks cleared. Its omitted entry at \(i\) is zero because \(z_i=Z(\rho)\); its origin value and all six normal values through that prefix are zero. Its scalar profile is \(-xZ\), its \(z\)-multiplier is \(x\), and its clock multiple is a genuine grade-six input, again with zero omitted entry. Both actual projected primitive images are zero through the six normal rows. By the cut law and (9) this yields polynomials
\[
               H_1=J(xZ)+Z F_2,\qquad H_2=J(x^2Z)+Z F_3,
                       \quad \deg F_2\le2,\quad \deg F_3\le3
\tag{14}
\]
vanishing at those six distinct normal dirty labels. The scalar profiles have degree at most six and seven respectively. Moreover \(H_1\ne0\): otherwise \(Z\mid J(xZ)\), which gives a double root of the latter at every one of the four simple proper roots of \(Z\) by the derivative \(xZ\), impossible in degree six. Thus \(H_1\) is a nonzero scalar multiple of their monic hull and \(H_2=L_* H_1\) for an affine polynomial \(L_*\). This would imply
\[
                        J(x^2Z)\equiv L_* J(xZ)\pmod{Z}.
\tag{15}
\]

The new exact fixed-root rank check excludes (15). For every ordered pair of distinct roots \(r,\rho\) of \(D\), take \(Z=D/[(x-r)(x-\rho)]\) as above. In the four-dimensional remainder space modulo \(Z\), the three columns
\[
        \operatorname{rem}_Z J(xZ),\quad
        \operatorname{rem}_Z\bigl(xJ(xZ)\bigr),\quad
        \operatorname{rem}_Z J(x^2Z)
\]
have a nonzero coefficient minor in rows \(0,1,2\). At the two split primes 1237 and 1361, the six roots of \(D\) are distinct, \(429\) and the primitive denominators are units, and that same minor is nonzero at all thirty exact ordered roles. Their full products are respectively 702 and 956. The arithmetic uses fixed algebraic coefficients only. Indeed in a splitting field of \(D\) at a prime above either of these primes, all roots are integral with distinct reductions, and every remainder coefficient is integral (all denominators used are units there). A zero characteristic-zero minor for any actual ordered pair would reduce to one of the thirty zero minors, impossible. This proves linear incompatibility with **any real affine** \(L_*\), without reducing a moving coefficient of \(L_*\). Thus the exceptional late supporting peer is impossible.

## 4. The common rank contradiction at the first six retained dirty rows

Every surviving case has now paid zero diagonal at the fifth and sixth distinct retained dirty rows, and zero tap from the fifth to sixth. All six occur before the proper clean. The rank argument uses (9) with genuine inputs \(\beta p+gQ,\ p\in x\mathcal P_5,\ Q\in\mathcal P_2\), chosen to vanish at the first four retained dirty rows. That is at most four homogeneous conditions on nine scalar coefficients, leaving dimension at least five. Projection onto the scalar polynomial \(p\) is injective: when \(p=0\), the polynomial \(Q\) vanishes at the at least three normal nonzero-head labels among those four, so \(Q=0\). The literal clean origin has input zero, and now both the fifth and sixth output values are zero by their zero diagonals and zero tap. Thus on the first six retained dirty rows the numerical primitive \(\beta Jp\) belongs to \(g\mathcal P_3\).

If every base is nonzero there, the linear map \(p\mapsto Jp\) on those six scalar evaluations is injective unless a dirty numeric zero is among them. With no numeric zero a kernel primitive would have six distinct nonzero roots plus a double origin root in degree at most seven, impossible. Therefore the rank is at least five, exceeding the output cubic band rank at most four. With a dirty numeric zero, the five other roots and double origin give kernel dimension at most one, so rank at least four. The nonzero head at the dirty zero forces the cubic output multiplier to have a root at zero, limiting its rank to three. This is also contradictory.

If \(\beta_j=0\) and \(j\) lies in the six, scalar primitive evaluation loses just that label \(\rho\), and the nonzero \(g_j\) forces a root at \(\rho\) on every cubic output multiplier. When there is no dirty numeric zero, five normal labels plus the double origin give kernel dimension at most one, hence scalar rank at least four, but the cubic output restricted by that root has rank at most three. When there is a dirty numeric zero, four nonzero normal labels plus the double origin give kernel dimension at most two, hence rank at least three, but the output multiplier must vanish at both \(\rho\) and zero, distinct roots, leaving rank at most two. Thus this last zero-base case is impossible as well.

All \(m\) and both earliest supporting value cases are now excluded. This completes the specified rank-three missing-local-direction branch; no full rank-two or unrestricted width-twenty exclusion is asserted.

## Replay

The shared verifier pins the previous true profile reduction, fixed diagonal and ordered proper-cardinal primitive guards. The new exact standard and direct modular polynomial paths independently check the same fixed three-column rank minor at all thirty ordered roles at both primes. The rank, causal projection and grade arguments are mathematical; no native Lean proof is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
