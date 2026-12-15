# ERK12: all localized poles and omissions in the two-head living-origin chart

**Result.** In the real ordinary order-twelve width-19 [earlier-localized aligned chart](README.md#4-a-neutral-peer-restriction-at-width-nineteen), the following [invariant-third](INVARIANT-THIRD.md) configuration is impossible. Seven distinct living stages include the literal origin and terminal one; the measured spaces satisfy
\[
 (f_3,f_4,f_5,f_6)=(2,4,5,7),\quad F_3\subset U,\quad
 F_4=U+\mathbb Rw,\quad F_5=U+wP_1(C),
\]
with \(U\) clock invariant of dimension three and \(F_6\) wholly raw. Use \(Y=I-C,\ bA=bY,\ h=2bYA-bY^2,\ hE_9=0\) and the genuine localized \(\sigma\in L_3\) at a nonunit clock \(\theta\). Its latest support \(p\in\{16,17\}\) is raw with \(h_p\ne0\). Retain the actual flags
\[
 L_j=\operatorname{Ann}(E_{11-j})=hP_{j-2}(C)+\mathbb R\sigma,\qquad 3\le j\le5 .
\]
This is a written reduction to the [three-primitive determinant](EIGHT-GROUP-LIVING-FIRST.md) and the two literal-pair spill proofs. It does not change the unrestricted 19–20 interval.

The [raw-head ledger](INVARIANT-THIRD.md#raw-head-incidence-when-the-third-pure-room-lies-in-the-core) gives \(U\subset U_{\rm loc}\subset F_6\), where \(U_{\rm loc}\) is the sum of the separate raw clock kernels of \(h,\sigma\). Its dimension is three or four. There are at least seven effective labels \(s\), those with \(g_s=\sum_{c_i=s}h_iw_i\ne0\). Eligible labels are offpole active raw labels and the pole if the raw rank \(\rho\) of \(h,\sigma\) there is two. There are \(11-\dim U_{\rm loc}\) eligible labels, so at most one can be ineffective, none with a local spill.

## One small support room

Write \(T=\operatorname{supp}\sigma,\ k=|T|\), and \(S=E_4|_T=E_5|_T\), using the single clock. Only multiples of \(\sigma\) in \(L_5\) can be supported on \(T\): a cubic multiplier of \(h\) would vanish at the at least six offpole effective labels. Thus \(E_6|_T=\sigma^\perp\) on \(T\). We have
\[
                      k-2\le\dim S\le k/2 .
\]
Indeed \(U+wP_2(C)\) has codimension one in \(F_6\) and still restricts into \(S\); the upper bound is total isotropy for the nonsingular diagonal form of weights \(\sigma_i,\ i\in T\), by \(\sigma E_8=0\).

**Constant third reads give a literal pair.** If \(E_3|_T\) is constant, take any \(q\in T\setminus\{p\}\), normalize \(\sigma_p=1\), and put
\[
 \sigma'=e_p^T-e_q^T,\qquad M=I+e_p(\sigma-\sigma'),\qquad
 A'=MAM^{-1},\quad b'=b .
\]
This unit lower triangular \(M\) commutes with \(C\), fixes \(\mathbf1\), and changes only the raw read at \(p\). Thus strictness, clocks and alignment persist. On \(\sigma\)-neutral columns it copies \(q\) to \(p\).

All profiles through grade nine transform by \(M\). Advances intertwine. In a product of two positive grades totaling at most nine the two factors are \(\sigma\)-neutral, as is their product: the smaller grade is at most three and constant on \(T\), or both factors restrict into \(S\) and isotropy applies. Thus \(M\) respects the product. At grade ten the error relative to \(M\) is supported at \(p\); at eleven it is in the span of \(e_p,A'e_p\) by recursion. Both have zero output by rawness and alignment. The new tableau therefore has ordinary order twelve. The measured spaces, including \(U,U_{\rm loc}\), transport by \(M\), and the actual adjoint flags by \(M^{-1}\), with \(h'=hM^{-1},\ h'_p=h_p,\ \sigma M^{-1}=\sigma'\). The head pools are unchanged.

With this literal pair and \(\dim U_{\rm loc}=4\), use the [two-active proof](LOCAL-SPILL-TWO-ACTIVE.md) or the [silent compression](LOCAL-SPILL-SILENT-COMPRESSION.md) according as the raw Gram matrix of \(1,w\) at the exceptional clock is nonsingular or singular. This disposes of every constant-third case with a local spill.

**Nonconstant third reads give evaluation at zero.** Otherwise \(k=4,\ \dim S=2\). Choose \(u\in F_3\) nonconstant there. Then
\[
               S=\operatorname{span}(\mathbf1,u)|_T,\qquad
               h\odot u=\lambda\sigma .
\]
The row on the left kills \(E_6\). The invariant three-space \(U\) permits \(u\) at at most three clocks, one the pole. At least four offpole effective labels therefore kill its cubic multiplier in \(L_5\). So on \(T\) summation against \(h\) evaluates every quadratic in \(u\) at zero times \(H=\sum_{i\in T}h_i\), by \(\sigma\mathbf1=\sigma u=0\). Here \(\rho=2\): raw proportionality \(h=\mu\sigma,\ \mu\ne0\), would make every raw supported \(u\)-read \(\lambda/\mu\); if a peer lives then \(\lambda=0\) and that peer also has zero read.

Every member of \(U_{\rm loc}\) restricting into \(S\) belongs to \(U\). This is immediate without a spill. With one, \(F_6=U_{\rm loc}+wP_2(C)\) by dimension and independence at the effective labels, so the extra local direction must supply the missing restriction outside \(S\).

## Common raw groups and a quartic obstruction

For a literal pair without a spill, count the pair once with common reads and aggregate weights, using a living group if \(q\) lives. For nonconstant third reads, take singleton raw groups outside \(T\). If \(T\) is wholly raw, count it as one group of weight \(H\) with head the constant term of the affine read of \(w\) in \(u\). This computes the group sums of \(h,h\odot w,h\odot w^{\odot2}\) exactly. If instead a living \(\ell\in T\) occurs, then \(u_\ell=0\), so \(\lambda=0\) and \(u_p=0\). The other two reads are equal and nonzero by \(\sigma u=\sigma u^{\odot2}=0\) and full support. Thus \(\sigma_\ell+\sigma_p=0\) and the two other \(h\)-entries vanish. Count no raw group from \(T\).

Use living indicators \(d_i=e_i\), adding \(e_p\) at the living peer of the literal pair or at \(\ell\) in the nonconstant case. These indicators are \(\sigma\)-neutral and restrict into \(S\). In the nonconstant living-peer case the whole \(T\) contributes just \(h d_\ell\) to the constant sum and zero to both head sums.

In the nonconstant case with a spill all seven eligible labels are effective. Without a spill choose \(z\in F_6\) restricting outside \(S\). Its pole part is raw and \(\sigma\)-neutral but has nonzero \(h\)-sum, else it belongs to \(U_{\rm loc}=U\). No raw group at the pole can have nonzero weight: subtracting a multiple of its indicator, which restricts into \(S\), would give the same contradiction. Hence the pole is missing, leaving all seven offpole active labels effective.

At any label two nonzero raw group weights \(H_1,H_2\) give a contrast \(v=H_2\mathbf1_1-H_1\mathbf1_2\) in \(U\) by local neutrality and restriction into \(S\). The paid \(h(v^{\odot2})=h(v\odot w)=0\) force opposite weights and identical head reads. Three nonzero weights are impossible; a pair contributes zero to all three sums. Thus effective labels have one nonzero group weight each.

This leaves two situations with seven effective labels and no raw constant sum at any ineffective label: the nonconstant case just proved, and a literal pair with a canceling raw pair at the omitted label. Indeed, in the literal case the eleven raw groups have their clockwise \(h\)-kernels exactly \(U\), so eight labels have nonzero group weights. In both situations write \(\delta_s=\sum_{c_i=s}h_i w_i^2\). The moments of \(g_s,\delta_s\) through degrees five and one give \(\delta_s=g_s P(s)\) on the seven labels for a nonzero polynomial of degree at most four, by barycentric interpolation. Each effective head thus equals \(P(s)\), and
\[
                     P(c)-w-\sum_{i\ {\rm living}} P(c_i)d_i\in U
\]
by rawness, local neutrality and restriction into \(S\).

Six scalar moments of \(h(P(C)-\operatorname{diag}w)\) give \(P(c_i)h d_i=0\) at every nonterminal living site. The [reflected quartic guard](NONLIVING-ADJOINT-CUTS.md#2-class-indicators-and-a-reflected-hull-obstruction) gives \(h d_i\ne0\) at the last four proper sites: otherwise the true reflected residuals through grade five kill \(d_i\), giving a degree-four rule on at most four later living clocks. Any correction at \(p\) is strictly later than its peer. Hence those four proper clocks are the roots of \(P\). At the first proper living clock \(x\) the advance of \(C(P(c)-w)\) is zero: the mark clears the literal origin, \(AU\subset F_5\) is raw, and any correction at \(p\) is later. But \(F_6\) is raw, so that advance equals \(\int_0^x XP(X)\,dX\). After making \(P\) monic, all five proper Lobatto roots reduce to 3 above five, so five times the primitive reduces to \(-12x^5\ne0\), a contradiction in characteristic zero.

## Eight distinct group labels: the first receiver lives

Only the literal case without a spill or canceling pair remains. There are eight nonzero raw groups of distinct labels, and three silent group indicators spanning \(U\). Either all eight heads are nonzero (regular) or exactly one is zero. Gauge \(w\) to zero on the three silent groups. The first proper living receiver precedes \(p\) since it has five living successors.

Suppose a zero-head representative \(i\) precedes that receiver, at clock \(\tau\). Its \(F_5\)-reads vanish, so it is scalar exact through degree four and its earlier core taps vanish by \(AU\subset F_5\). There are at most three preceding regulars by the [fourth-regular factor](MISSING-PROPER-CLOCK.md#the-fourth-regular-row-is-impossible). At \(\tau=0\) interpolation on their distinct labels and the origin forces all taps zero, duplicating the origin.

For \(\tau\ne0\) at least two regulars are needed. With three, both primitives of \(Q_0,Q_b\) from that factor vanish at the normalized \(\tau\): the first input vanishes on the regular predecessors and the second agrees with their head reads, with \(Aw\) zero at \(i\). Factor (D) forces zero or a repeated regular label, impossible. Hence exactly two regulars precede \(i\). Its normalized order-five predecessor needs six stages, so all three core representatives precede it as well. This is the row-seven left Radau prefix.

The next row cannot be living, even at clock \(\tau\): \(Aw,ACw\) both vanish there and force both distinct regular taps to vanish. With core taps also zero the scalar rule would use just the origin and \(\tau\), impossible. Thus the next row is a third regular. The [two-primitive Radau contradiction](MISSING-PROPER-CLOCK.md#nonliving-missing-clocks-the-row-seven-receiver-cannot-be-continued) now applies: after that third regular is known to exist it uses no living-status assumption on the omitted clock.

The first proper living receiver therefore has exactly seven predecessors: at least seven by the order-six floor, at most the origin, three regulars and three core representatives by the fourth-regular veto. The [common ingress and determinant](EIGHT-GROUP-LIVING-FIRST.md#common-ingress) now apply. Its second adjoint cut uses just the distinct labels, nonzero \(h\)-sums and zero \(\sigma\)-sums of the eight raw groups. Four later raw groups could remove the four \(h\)-moments of the second proper living indicator, producing the forbidden reflected quartic. Thus positions 9 and 10 are new raw groups. The same reflected test gives nonzero \(h\)-sums on the last four proper living groups. The three primitive columns, repeated zero and final determinant require no additional condition on the omitted clock. This exhausts the measured chart.
