# M5 with one reverse core and zero pools: the eight-clock anchored remainder is impossible

**Scoped theorem.** No real ordinary lower triangular twenty-stage order-fourteen tableau with actual rank tuple \((e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,18,19,20)\), one reverse invariant direction and all escaping reverse \(q\)-pools zero can have eight dirty numerical clocks. Together with the [previous zero-pool dispatch](../dirk14-width-twenty-marked-full-eleven-m5-m6-one-reverse-core-zero-pools/README.md), the only remaining M5 one-core zero-pool case has nine dirty numerical clocks, local reflected cubic, and \(C(2)\). The live-pool case and unrestricted width twenty remain separate.

## 1. The genuine E8 and a short localization test

Use the previous dispatch. Its remaining eight-clock case has \(\dim U_f=3,\ f_3=2,\ F_3\subset U_f\), local reverse cubic, \(H=xD\) in the actual terminal relation \(\mathbf e_s=H(\mathbf c)+u_s\), and a genuine extra \(L_7(\mathbf c)\) line in \(F_7\). Grade is rooted order minus one. The original literal terminal is one; the seven distinct roots of \(H\) give seven contributing nonterminal ordinary pools, all nonzero. Each off-grid full nonterminal fibre indicator is in \(U_f\); at one this omits the literal terminal. The genuine forward strips have the form
\[
 F_6=U_f+h\mathcal P_2,\quad G_7=U_f+h\mathcal P_3,\quad
 E_7=\mathcal P_7(\mathbf c)+G_7,\quad
 F_4\subset U_f+\mathbb Rh,\quad F_5\subset U_f+h\mathcal P_1.
\tag{1}
\]
Here \(h\perp U_f\) is the genuine high-band head, not necessarily a true grade-four vector. The head is nonzero at each of the eight dirty clocks because \([qh]_x\ne0\). Also \([bh]_x=0\) at each clock, since \(bh\in M_6=U_r+q\mathcal P_3\) with wholly zero numerical pools; \(b\) kills every localized \(U_f\). Notation \([v]_x\) denotes the actual sum of the entries of \(v\) at clock \(x\). At each clock the actual local \(E_7\)-trace is \(V_x=(U_r|_x)^\perp=\operatorname{span}(1_x,U_f|_x,h_x)\).

The M5-double has \(\dim E_8=16\) and \(M_5=\operatorname{Ann}E_8=U_r+q\mathcal P_2\). In fact \(E_8=E_7+CE_7\): the latter annihilator is \(U_r+q\mathcal P_2\), by requiring \(C v\in M_6\) for \(v\in M_6\) and comparing the head polynomial on the eight dirty labels. The pointwise terminal relation reduces powers of degree eight through \((C-I)H(\mathbf c)\in U_f\). Thus
\[
                         E_8=\mathcal P_7(\mathbf c)\oplus U_f
                                                    \oplus h\mathcal P_4 .
\tag{2}
\]
This has the true dimension sixteen. In particular the signed row \(q\) kills every true grade-eight vector, and \(U_r\) does too.

We record the key localization observation. If \(w\in F_8\) is supported on at most three clocks, its ordinary pairings against scalar degrees through five vanish by the genuine grade-thirteen budget. At its at most three distinct support clocks the Vandermonde comparison therefore gives \([bw]_x=0\) individually. Write \(w=P_0(\mathbf c)+u+hR(C)\) by (2). Since \(b\) kills local \(U_f\) and the local head in the summed pairing, \([bw]_x=P_0(x)[b]_x\) at every clock. There are eight nonzero ordinary pools, including one, hence \(P_0=0\) by degree at most seven. Now at the at least five dirty clocks outside its support, \(w_x=0\), so \(R(x)=0\) by \(h_x\ne0\) and \(h_x\perp U_f|_x\). Degree at most four gives \(R=0\). We have proved
\[
         w\in F_8,\quad
         w\text{ supported at at most three clocks}
                                  \quad\Longrightarrow\quad w\in U_f .
\tag{3}
\]
This proof does not assume a model zero row or remove the true extra \(L_7\) line.

Some general consequences of this observation will be used below. If \(m\in F_3\) is a clock-local indicator and \(h=0\) on its support, the multiplier by \(m\) sends the actual local \(V_x\) into itself whenever it preserves \(U_f\). Thus it also preserves the symmetric orthogonal complement \(U_r\). If the local \(U_f\) is spanned by disjoint indicators, the trace restricted to such a class has dimension one, so the class has one physical row, or two with their literal difference in \(U_r\). The same reasoning applies if the generators of \(U_f\) are disjoint indicators and one whole fibre indicator which is constant on each class. In either case every actual stage vector through \(E_8\) is constant on each such class. Since \(bm\in M_3=U_r\) by genuine purity, the pooled ordinary weight of each \(F_3\) class is zero. Thus deleting whole such classes by principal restriction preserves scalar moments, and for the particular rooted recursion the raw inputs in a deleted class are paired by their actual aggregate row tap \(A m\). There is no deletion based merely on coincident clock and no assumed nonlinear order on a numerical array.

## 2. An invariant fourth forces an actual model zero

First \(f_4=4\) is impossible. It would give \(F_4=U_f+\mathbb Rh\), hence for a dirty off-grid clock \(\rho\) the indicator \(I_\rho\) and \(h\) are grade four. Their true grade-eight product \(I_\rho h\) has nonzero \(q\) pairing \([qh]_\rho\), contradicting \(q\perp E_8\). So \(f_4=3\).

Suppose \(F_4=U_f\). The invariant two-detector forces \(F_5=U_f+h\mathcal P_1\) of rank five. Products in \(U_f\) are actually in \(F_8\), supported on at most three clocks, giving a coordinatewise algebra by (3). Its basis consists of three disjoint clock-local indicators: at each clock separate the distinct nonzero coordinate evaluations by a vector and interpolate the class indicators with zero constant term. For any \(f\in F_3\subset U_f\), its product \(fh\in F_8\) (true \(h\in F_5\)) is supported on at most the three \(U_f\)-clocks, so belongs to \(U_f\) by (3). Since multiplication by \(f\) preserves \(U_f\) and \(h\perp U_f\), this implies \(fh=0\).

At least one dirty off-grid fibre exists, since there are eight dirty labels but only seven nonterminal ordinary labels. Its whole indicator belongs to \(U_f\), so it is covered by the indicator basis. Its nonzero local \(h\) necessitates a basis class on which every \(F_3\) column vanishes, by the preceding pointwise product. As \(f_3=2\), exactly two other classes remain and their indicators form an actual basis \(m_1,m_2\) of \(F_3\). There is only one dirty off-grid clock \(\rho\), since a second would need a distinct unused class. Its remaining indicator after deleting both \(F_3\) masks is the third class; a piece of either deleted mask at the same clock causes no problem. In particular \(\rho\ne0\), since zero is a contributing root of \(H=xD\).

Delete \(m_1,m_2\) by principal restriction in actual chronology. In the partial array \(A_0\), with scalar base one and actual \(x=c\), the scalar degree-three primitive discrepancy is in the remaining indicator line \(\mathbb RI_\rho\): the true residual and the omitted scalar correction \(A m_j\) are both in \(F_4=U_f\). Temporarily take the further causal quotient along \(I_\rho\) by eliminating its earliest pivot. Its omitted scalar primitive correction through degree three is contained in one line (the projected \(A_0 I_\rho\)), and the partial \(I_\rho\) discrepancy is removed. The exact scalar moments persist because every eliminated ordinary pool is zero. The scalar base is zero on retained nonterminal copies at \(\rho\) and one elsewhere.

For a degree-three scalar bank with errors in a fixed line, a base-live zero must precede the second distinct nonzero base-live label: otherwise the two-dimensional family \((x-a)(x-b_*)\mathcal P_1\) vanishes through the first two proper debuts, whereas its two primitive evaluations are independent (their joint vanishing would give five roots counted with multiplicity in degree at most four). This contradicts error rank one. Apply this test to the full quotient. Its detected zero was not at \(\rho\), so it is a literal unmasked stage \(i_0\) in the partial array. Take the earliest such zero. Before it the unmasked nonzero clocks can only be \(\rho\) and one other nonzero value \(a\), from the chronology of the quotient; this includes arbitrary \(\rho\)-interpositions. At \(i_0\) the partial primitive on \(1,x,x^2\) has no \(I_\rho\) correction, so the aggregate taps to both earlier groups and its own diagonal are zero by Vandermonde on the distinct available labels. Its original aggregate taps to \(m_1,m_2\) also vanish, since \(A m_j\in U_f\) and the unmasked clock zero is outside \(\rho\).

For each of the earlier groups \(\rho,a\), the partial scalar laws on \(1,x\) give constant aggregate row taps to each available nonzero group for a fixed receiver clock. Indeed their right-hand sides depend only on the receiver clock, including the constant \(I_\rho\) value at \(\rho\). The original aggregate mask taps \(A m_j\) are likewise constant in each group. By induction on rooted trees the earlier physical rows in a group have equal rooted values through grade eight: extension reads the same child values within each earlier/current group and the genuine equal lower-grade values on each original mask class; the equal aggregate taps give equality. Products preserve it. Applying the same recursion at \(i_0\) gives zero for every positive grade through eight using the zero aggregate taps and diagonal. This is an actual stage of the original tableau. In particular the genuine \(L_7(\mathbf c)\in F_7\) would vanish there even though \(L_7(0)\ne0\), contradiction. Thus the invariant fourth is excluded.

## 3. Moving fourth: genuine masks also give an actual model zero

The only other rank-three fourth has \(F_4=F_3+\mathbb Rv\) for an actual grade-four lift \(v=h+u\), \(u\in U_f\). The genuine \(F_3\) is clock-invariant since \(CF_3\subset F_4\cap U_f=F_3\). We keep \(h\perp U_f\) in all orthogonality arguments; it is \(v\), not \(h\), whose grade-four premise is used here.

No dirty off-grid indicator \(I_x\) belongs to \(F_3\): it would give a true \(I_x v\in F_7\) with \(q\)-pair \([qv]_x=[qh]_x\ne0\). More generally these indicators are independent modulo \(F_3\): localizing any relation in the invariant \(F_3\) reduces it to the same single indicator test. Thus exactly one dirty clock \(\rho\) is off-grid, and \(U_f=F_3+\mathbb RI_\rho\) with \(\rho\ne0\).

If \(U_f\subset F_5\), every localized multiplication by \(f\in F_3\) preserves \(U_f\), by the true \(F_3F_5\subset F_8\) product and (3). Also \(fv\in F_7\) localized belongs to \(U_f\) by (3). Hence \(fh=fv-fu\in U_f\) and \(fh\perp U_f\) by the just-paid multiplier property. It follows that \(h\) vanishes on the nonzero joint clock/amplitude classes of \(F_3\); their indicators lie in \(U_f\) by the commuting diagonal spectral projections inside \(U_f\). There are at least two by rank, and at most two because \(I_\rho\) is independent of them (it has nonzero \(h\) on its support). Thus their two indicators span \(F_3\).

Alternatively if \(F_3\) is a coordinatewise algebra, its rank-two basis is already two clock-local disjoint indicators. Each such mask multiplier preserves \(U_f=F_3+\mathbb RI_\rho\). Its true grade-seven product with \(v\) is in \(U_f\) by (3); subtract the invariant part of \(v\) and use symmetry as above to obtain \(h=0\) on both masks. This also covers the previous full-fifth case once its classes have been earned. In either case the local trace statement at the end of §1 applies, paying each genuine mask class, ordinary pooled zero, and constant rooted values through grade eight.

Delete those two genuine \(F_3\) masks by principal restriction. Now the actual scalar primitive error for degree at most three is in the single line of \(v\) restricted to the complement, since both the true discrepancy and the omitted mask taps are in \(F_4=F_3+\mathbb Rv\). The same two-debut test gives an actual unmasked zero before the second nonzero label. On \(p=x(x-a)(x-b_*)\) the input is zero through both proper debuts, so its constant \(v\)-multiplier is nonzero (the two primitive values are not both zero). Thus \(v\) is zero at every zero-clock entry in this prefix and is constant on the earlier first nonzero group \(a\). The scalar laws on \(1,x\) at the first such zero kill its aggregate taps to that group and its diagonal. Its original aggregate taps to each mask vanish since \(A m_j\in F_4\), and those same taps are constant on the preceding group since its \(v\) value is constant there. The rooted recursion of §2, now with only one possible earlier unmasked nonzero group, gives another actual zero-model stage through grade eight. Again \(L_7(0)\ne0\) contradicts the actual \(F_7\) extra line.

## 4. Missing fifth and nonalgebra third are impossible on the one exceptional fibre

It remains \(U_f\not\subset F_5\) and \(F_3\) is not an algebra. Here \(F_5\cap U_f=F_3\): the actual clock advance of the moving fourth supplies \(F_3+v\mathcal P_1\) of rank four and the cap has dimension five. Any product of two \(F_3\) vectors is in \(U_f\) by (3). By clock locality, if \(F_3\) fails closure then a product at the single clock \(\rho\) must have nonzero \(I_\rho\)-component modulo \(F_3\). Work on its nonterminal fibre, with \(I_\rho\) its full unit.

If \(\dim(F_3|_\rho)=1\), take its nonzero generator \(f\), localized at \(\rho\) by the true invariance of \(F_3\). Then \(f^2=a f+b I_\rho\) with \(b\ne0\), so \(f\) is nowhere zero on this fibre. Multiplication by \(f\) preserves \(\operatorname{span}(f,I_\rho)=U_f|_\rho\). Its true product with \(v\) is in \(U_f\) by (3), and subtracting \(fu\) puts \(fh\) there as well. Symmetry makes \(fh\perp U_f\); thus it is zero and forces \(h=0\) at this entire dirty fibre, contradiction.

Hence both \(F_3\) directions and the entire \(U_f=F_3+\mathbb RI_\rho\) are supported at \(\rho\). Let \(\chi=A\mathbf c-\mathbf c^{\odot2}/2\) be the genuine nonzero quadratic defect spanning \(F_2\), since \(C(2)\) fails. Its multiplication preserves \(F_3\): every \(\chi f\), \(f\in F_3\), is true grade five and belongs to \(U_f\) by (3), hence to \(F_5\cap U_f=F_3\). It preserves \(U_f\) too, since \(\chi I_\rho=\chi\). The same comparison of \(\chi v\) and \(\chi u\) as above yields \(\chi h=0\).

The nonzero amplitude indicators of \(\chi\) themselves belong to \(F_3\), by interpolation of a polynomial in \(\chi\) with zero constant term using preservation of \(F_3\). If there are two, they span \(F_3\) and it is an algebra, contrary to premise; more than two is impossible by dimension. Thus \(\chi\) is a nonzero multiple of one indicator \(m\). The head vanishes on \(m\); its complement in this fibre is nonempty because \([qh]_\rho\ne0\).

Multiplication by \(m\) preserves \(F_3\), so an independent second direction is either supported on \(m\) or can be chosen entirely on its complement. In the first case all \(F_3\) products are supported on \(m\), and have no \(I_\rho\)-component in \(U_f\) because the complement is nonempty. They stay in \(F_3\), contradiction. In the second case let \(f\) be that complement direction. By nonclosure \(f^2=a f+b(I_\rho-m)\) with \(b\ne0\) (mixed products with \(m\) vanish and \(m^2=m\)). Hence \(f\) is nowhere zero on the complement. Multiplication by \(f\) preserves \(U_f=\operatorname{span}(m,f,I_\rho)\), and the genuine \(fv\in F_7\), localized, belongs to \(U_f\) by (3). Subtracting \(fu\) and applying symmetry again yields \(fh=0\), making \(h=0\) on the complement as well. This contradicts the nonzero \([qh]_\rho\). The last eight-clock case is excluded.

## Replay

This proof uses the direct exact zero-pool rank and original reverse-ingress packets. The new localization argument and actual rooted-recursion deductions are mathematical, not a new native Lean certificate or an unrestricted stage-floor improvement.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
