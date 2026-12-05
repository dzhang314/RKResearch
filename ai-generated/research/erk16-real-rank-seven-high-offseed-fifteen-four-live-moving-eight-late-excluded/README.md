# Eight late seeds are impossible in the moving four-live silent-origin case

Use the original real strict order-sixteen width-26 [fifteen-seed rank-one fourth-surplus remainder](../erk16-real-rank-seven-high-offseed-fifteen-mixed-divided-one-live-rank-one-fourth/README.md), with \(f_8=10\), zero first reflected seed, \(\dim L_6=7\), and a mixed localized or divided extra \(\mathbf h\in L_4\). Assume four original living offseed sites, the literal first site silent outside the support, and a genuinely moving right-Radau hull. Let \(t_1<t<p\) be the two silent supported sites and the unique living supported site, all of clock \(x\). Then **at least nine original quadratic seed sites follow \(t\)**. The fixed Lobatto and fixed right-Radau branches retain the [eight-late conclusion](../erk16-real-rank-seven-high-offseed-fifteen-four-live-silent-origin-seven-late-excluded/README.md), not the nine-late conclusion of this note. No other origin, living count, or unrestricted width is addressed.

Write \(a,b\) for the clocks of the two proper outside living sites, in their original physical order. The [original moving chronology](../erk16-real-rank-seven-high-offseed-fifteen-four-live-moving-order-and-late-seeds/README.md) rules out \(p\) first proper. If \(p\) is second proper then \(t\) precedes the first proper living site; if \(p\) is last proper then \(t\) precedes the second proper living site. With exactly eight late seeds there are exactly seven early original seeds, all strictly before the offseed \(t\), at pairwise distinct clocks. Use
\[
 G_\eta=K_8+\eta K_7,\qquad J=G_\eta/[(X-a)(X-b)(X-x)],\qquad
 I_j(y)=\int_0^y X^j J(X)\,dX .
\]
The first expression is the genuine moving scalar pencil, and the second is the actual quintic fifth trace generator. Here \(K_j\) is monic orthogonal for \(1-X\) on \([0,1]\). The moving roots are simple; the proper living clocks are distinct and nonzero, and \(K_7\) does not vanish at any of the eight roots of \(G_\eta\).

The [original trace identities](../erk16-real-rank-seven-high-offseed-fifteen-four-live-silent-origin-seven-late-excluded/README.md#2-the-original-terminal-axis-determines-the-full-moving-trace-through-grade-ten) supply the actual \(F_7,F_8,F_9\) seed traces \(J\mathbb R[X]_{\le2}\), \(J\mathbb R[X]_{\le3}\oplus\mathbb R K_7\), and \(J\mathbb R[X]_{\le4}\oplus K_7\mathbb R[X]_{\le1}\). In \(F_8,F_9\) the indicated \(K_7\) fit also gives its actual value at every proper living offseed site; the marked \(J\)-part and the genuine seed-zero kernel are quiet there. Use the true fifth lift \(\mathbf u\) of \(J\) and the original seed-zero column \(\mathbf v=J(\mathbf c)-\mathbf u\). The other retained silent inputs comprise the four original axes \(K_5\) and the literal zero origin. Write \(\mathbf g\in K_6\) for the actual supported silent \(\mathbf h\)-null line, with \(g_{t_1}\ne0\), \(A\mathbf g\in F_7\).

## 1. The boundary with a proper living site before \(t\)

Here the original chronology requires \(a\) first proper, \(b\) second proper, and \(p\) last proper, with the site of clock \(a\) before \(t\) and the site of clock \(b\) after \(t\). The original \(XJ\) read at the first proper site is zero: no earlier living stage can contribute, the literal zero is masked, the \(A K_5\) columns are quiet there, and any tap at \(t_1\) is zero because \(A\mathbf g\) is quiet and \(t\) is not yet a causal donor. Thus \(I_1(a)=0\).

Use the two [same original masked primitive errors](../erk16-real-rank-seven-high-offseed-fifteen-four-live-silent-origin-seven-late-excluded/README.md#3-the-only-possible-seven-late-chronology-and-two-original-primitive-fits) as previously: \(A C(C-aI)\mathbf v-V_1(\mathbf c)\in F_8\) and \(A C(C-aI)(C-xI)\mathbf v-V_2(\mathbf c)\in F_9\), with
\[
                   V_1=I_2-aI_1,\qquad V_2=I_3-(a+x)I_2+ax I_1 .
\]
Their reads at \(a\) are both zero, and the second read at \(b\) is zero by the two proper masks and the \(K_5\) quietness. Thus their original \(K_7\) coefficients on seed are \(\alpha=-V_1(a)/K_7(a)\) and the affine \(R\) with \(R(a)=-V_2(a)/K_7(a),\,R(b)=-V_2(b)/K_7(b)\).

On the seven early physical seed rows, only the \(K_5\) input and the supported silent \(t_1\) can enter either read: the previous outside living input at \(a\) is masked even when its numerical clock matches a seed, and every physical seed value of \(\mathbf v\) is zero. The \(K_5\) contribution is in the actual \(F_6\) trace, and the \(t_1\) column on these rows equals \(A\mathbf g/g_{t_1}\) by strictness before \(t\). Hence each early read is modeled by one \(J\)-multiple of degree at most seven. Subtract these early read polynomials from the two global fits of degrees at most eight and nine. If \(D\) is the monic product of the seven early seed factors, the two differences are divisible by \(D\). In \(\mathbb R[X]/(J)\) this gives
\[
 r_1=V_1+\alpha K_7=D q_1,\qquad
 r_2=V_2+R K_7=D q_2,\qquad \deg q_1\le1,\quad\deg q_2\le2 .
\]
The five columns \(r_2,Xr_2,-r_1,-Xr_1,-X^2r_1\) must be dependent, by \(r_2q_1-r_1q_2=0\). If both quotients are zero, both residue columns are zero and dependence still holds.

The replay exhausts the same degree-210 squarefree left-stop dispatch as the prior seven-late proof. It verifies the unit leading residue \(1237\) at 4001, the irreducible parameter degrees \(3,16,26,46,119\), a simple endpoint-safe moving hull and exactly one left stop in each field. The proof of uniqueness and exhaustiveness is unchanged: simple moving roots lift formally; two vanishing factors would give a multiple root of the squarefree norm. Thus the distinguished \(a\) is Frobenius-fixed and the other two proper roots form a Frobenius-stable quadratic \(U\). In \(F[Y]/U\) take \(x=Y\), \(b=-U_1-Y\), covering both possible assignments. The explicitly checked \((b-a)K_7(a)K_7(b)\) and \(K_7(a)\) are units there; the replay multiplies the residue columns by these denominators before the coefficient determinant. Each determinant has gcd one with \(U\). The original characteristic-zero left stop makes its parameter integral at 4001 by the full norm degree and unit leading, and the monic moving hull makes all selected roots integral. Reduction at a prime above 4001 respects the unit guards, the unique stop and either proper orientation, contradicting the determinant requirement. This closes the branch \(a\) before \(t\).

## 2. The boundary with no proper living site before \(t\)

This includes the entire surviving chronology with \(p\) second proper as well as \(p\) last proper and \(t\) before \(a\). The two full original columns \(A C\mathbf v-I_1(\mathbf c)\) and \(A C(C-xI)\mathbf v-(I_2-xI_1)(\mathbf c)\) are in \(F_7,F_8\), respectively, by the original marked primitive and advance laws (scalar input degrees six and seven). In the second column the read at the first proper living site of clock \(a\) is zero: no prior living contributor, the literal origin and both supported silent inputs masked, and \(A K_5\) quiet. Thus its actual \(K_7\) trace coefficient \(\alpha\) is \(-(I_2-xI_1)(a)/K_7(a)\), although the obstruction below does not require its value.

On all seven early seed rows, the first read receives only the \(K_5\)-axis aggregate and possibly \(t_1\), giving an actual \(J\)-multiple as in Section 1; in the second read the \(t_1\) contribution is masked as well. Subtract these original read polynomials from the global fits and use the seven distinct early zeros. Modulo \(J\) this gives
\[
 I_1=\sigma D,\qquad I_2-xI_1+\alpha K_7=D(\beta X+\gamma).
\]
Here \(\sigma\ne0\): otherwise \(J\mid I_1\) and the five simple \(J\)-roots would all be double zeros of \(I_1\), since \(I'_1=XJ\), although \(\deg I_1=7\). Hence
\[
                 \operatorname{rank}[I_1,XI_1,I_2,K_7]\le3
                       \quad \text{in }\mathbb R[X]/(J).
\tag{1}
\]
This is a hull-only condition: \(x\) and the fitted coefficient have been absorbed into the unknown column relation, whose \(I_2\)-coefficient is one.

## 3. A full-degree symmetric norm rules out the hull-only condition

For each selection of four coefficient rows in the basis \(1,X,\ldots,X^4\), form the corresponding \(4\)-by-\(4\) minor of the four remainders in (1). For that fixed row choice take the product over the \(\binom85=56\) quintics \(J\) from the root multiset of \(G_\eta\). Each product is symmetric in the eight roots and is polynomial in \(\eta\) over \(\mathbb Z_{(4001)}\): coefficients of \(J\) are elementary symmetric expressions and monic remainder and the integrals introduce only the checked small rational denominators. No quotient by a Vandermonde of moving roots is used. At an actual rank-deficient hull, the minor for the **actual \(J\)** vanishes for every row choice, so all five symmetric products vanish, regardless of the other selections. The same polynomial expressions remain valid at repeated roots.

Here the exact degree bound is 189, not 210. At complex \(|\eta|\to\infty\), seven moving roots stay near distinct fixed \(K_7\) roots, while the eighth \(z=-\eta+O(1)\) by the root sum. For each of the \(35=\binom74\) quintics containing \(z\), write \(J=(X-z)P_4\), with \(P_4\) monic with bounded coefficients. If \(B\) is one of the four unreduced columns \(I_1,XI_1,I_2,K_7\), write \(B=R_4+Q_4P_4\) by monic division. Its remainder modulo \(J\) is \(R_4+Q_4(z)P_4\). For the first three columns the coefficient of \(z\) in \(B\) has \(X\)-degree one lower than the full degrees \(7,8,8\), since the monic factor \(J\) is affine in \(z\); the \(K_7\) column is independent of \(z\) and of degree seven. Consequently the low remainders \(R_4\) are \(O(|z|)\) in the first three columns and \(O(1)\) in the fourth, while the coefficients \(Q_4(z)\) have growth at most \(O(|z|^3),O(|z|^4),O(|z|^4),O(|z|^3)\), in order. These estimates hold uniformly when the four bounded roots approach their fixed distinct limits, since each division is monic. In each coefficient minor there can be at most one copy of the common projected \(P_4\) direction by determinant multilinearity. Hence the entire factor grows at most as \(O(|z|^6)\).

For the other \(21=\binom75\) quintics all coefficients are bounded; here \(K_7\equiv -K_8/\eta\pmod J\), since \(J\mid G_\eta\). Monic division of the fixed \(K_8\) by a bounded monic \(J\) has bounded remainder, so this column is \(O(|\eta|^{-1})\), and all others are bounded. The product is therefore \(O(|\eta|^{35\cdot6-21})\), proving the uniform degree bound \(189\) for every row choice.

At 190 distinct field parameters with simple moving roots, compute the symmetric products in the exact finite splitting fields and interpolate. All five residues have degree 189 at 4001, with respective leading coefficients \(3935,3484,2206,2872,101\); all ten pairwise gcds are one. Since reduction reaches the proved characteristic-zero degree cap, each leading coefficient is a unit in the localized integers. A common characteristic-zero parameter would be integral at this prime by one norm, and reduce to a common residue root of these full-degree polynomials, impossible. This excludes (1), closing the second chronology and completing the scoped eight-late exclusion.
