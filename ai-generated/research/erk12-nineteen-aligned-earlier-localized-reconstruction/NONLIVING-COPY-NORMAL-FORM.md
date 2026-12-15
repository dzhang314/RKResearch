# ERK12: one canonical copy for both active nonliving charts

**Result.** The two surviving active nonliving missing-clock charts of the exact seventh-adjoint note are equivalent for existence. In either, one may put the protected raw copy at physical 17, decouple it from the fourth proper living stage at 16, and make it copy **any earlier peer** through grade eight, even at a different clock. In particular it may copy the earliest omitted representative (the missing clock is now the numerical pole), or the first regular row (the missing clock is now off the pole). For either of those two choices, the canonical pair consists of two raw sites, and the three core representatives become three singleton silent axes. An arbitrary peer can instead be living or lie in the core; it need not stay in the named nonunit charts. The change preserves ordinary order twelve and the low genuine flags; it does not delete a stage.

Use row notation \(Y=I-C,\ h=2bYA-bY^2,\ R=bY^2A-bY^3/3\) and \(\sigma=e_p^\top-e_q^\top,\ q<p\), with \(b_p=0,\ H=h_p\ne0\). The original pair has equal profiles through grade eight. After the shared raw deletions the usable raw classes all occur by stage 15, the last proper living stages are \(x_4,x_5\) at the other position of \(\{16,17\}\) and at 18, and the living terminal is 19. Alignment is \(bA=bY\).

## Normalize the two adjacent positions

If \(p=16\), add \(u\sigma\) to \(A\), where \(u\) is supported on \(17,18,19\), \(u_{17}=-A_{17,p}\), \(bu=bYu=0\). These equations are soluble since 18,19 live at distinct clocks. This is strict. Profiles first change in grade ten by multiples of \(u\), because \(\sigma E_8=0\). Through grade eleven the only extra contexts are a clock or an advance, and \(bu=bCu=bAu=0\). Thus ordinary order, \(h\) and alignment are unchanged. Since now \(A_{17,p}=0\), interchange 16 and 17. The protected raw is at 17 and has zero tap to 16.

If \(p=17\), write \(r=A_p-A_q=hQ(C)+\lambda\sigma\), with \(Q\) genuinely quadratic, by the existing fourth-room result. Replace \(Q\) by \(Q_*\) with the same leader and roots \(x_4,x_5\); replace \(r\) by
\[
                r_*=hQ_*(C)-H Q_*(c_p)\sigma .
\]
The new difference is supported through 15, including if \(q=16\), when \(Q_*(c_p)=0\). The correction \(e_p(r_*-r)\) is strict and its row kills \(E_8\) by \(r_*-r\in L_3\). Again the first changes are in grade ten, now supported on the raw \(p\); \(be_p=bCe_p=bAe_p=0\) suffice. Ordinary order, \(h\), and alignment are retained. Call the normalized tableau \(A,b\) again.

## Choose any earlier peer

For any \(q'<17\) set \(\alpha=e_{q'}^\top-e_q^\top\), \(M=I+e_p\alpha\) and
\[
                  A'=MAM^{-1},\qquad b'=b,\qquad
                  \sigma'=\sigma M^{-1}=e_p^\top-e_{q'}^\top .
\]
Both \(M\) and \(M^{-1}=I-e_p\alpha\) are unit lower triangular and fix the constant. The new clock at \(p\) is \(c_{q'}\), the other clocks are unchanged, and the row difference \(A'_p-A'_{q'}=A_p-A_q\) is unchanged. In particular \(A'_{p,16}=0\) even for \(q'=16\).

For every stage profile \(z\) through grade nine the transformed profile is exactly \(Mz\). This follows by recursion: advance intertwines, and in a nontrivial product of grade at most nine all the factors have grade at most eight. Those factors have equal reads on \(p,q\), so \(M\) merely copies their \(q'\)-read into \(p\), respecting their product. In grade ten the difference from \(Mz\) is supported at \(p\): extensions still intertwine exactly and products are unchanged outside \(p\). In grade eleven an extension of that difference contributes only a multiple of \(A'e_p\), killed by \(bA'=bY'\) since \(b_p=0\); products of lower grades still agree outside \(p\). As \(bM=b\), ordinary order twelve holds. Alignment follows directly from \(b'M=b,\ bY M^{-1}=bY=bY'\).

## The accessory is still genuine, not just an annihilator

The new \(h'=hM^{-1}\), so \(h'_p=H\). In every normalized tableau with \(p=17\) and \(A_{17,16}=0\), the three genuine rows \(h,hA,R\) are independent. To see this, put \(z=1-x_5,\ y=1-x_4\), both nonzero and distinct. On columns 18 and 17 the triples of reads, divided respectively by \(h_{18}=-b_{18}z^2\) and \(H\), are
\[
                         (1,0,z/3),\qquad(1,-z/2,z/2).
\]
The only possible relation is therefore \(hA+3R-zh=0\). At column 16 the actual read of this combination is \(b_{16}y^2(z-y)\ne0\), by \(A_{17,16}=0\) and the definitions. This proves independence both before and after the peer change.

The original \(E_6,E_7,E_8\) are preserved by normalization up to the swap, then transported by \(M\). Their annihilators are the corresponding \(h'P_{3,2,1}(C')+\mathbb R\sigma'\): indeed \(C'M-MC=(c_{q'}-c_q)e_p\sigma\), so clock polynomials transport modulo \(\sigma'\). The three independent genuine rows force equality with the true \(L'_3\), and their clock marks then force equality at \(L'_4,L'_5\). The genuine quadratic coefficient of the pair difference is retained too, since its row is supported through 15, unchanged by the peer switch, and the normalization kept its leader.

The pure profiles and clock-invariant core transport through grade eight by \(M\); on the common pair kernel, \(C'M=MC\). The seven living sites are unchanged except for the possible swap. On the folded groups, the \(h\)-sums are unchanged: the old \(H\) returns to \(q\) and the new \(H\) is subtracted at \(q'\). All clock labels and all pure reads on these groups agree with the old folded data. Thus the raw regular pools, active omission and absence of a localized sixth spill persist. Equivalently the raw \(\sigma\)-kernel is carried to the new raw \(\sigma'\)-kernel by \(M\), preserving \(h\)-neutrality and clock locality there. Taking \(q'\) to be the earlier omission or the first regular gives the two stated nonunit choices. No numerical or Lean assertion is needed.

## Rigidity when the fourth-grade profiles are retained

**Result.** In either surviving active nonliving width-19 chart of the [exact seventh-adjoint note](NONLIVING-EXACT-L7.md), let \((A',b')\) be any strict ordinary order-twelve tableau on the same positions. Suppose it retains all original stage profiles through grade four and agrees on the literal pair through grade eight. Then it retains all profiles through grade eight, and the grade-nine split survives: \(\sigma A'|_{E_8}\) is a **nonzero** scalar multiple of \(\sigma A|_{E_8}\). No alignment, weight constraint or prescribed perturbation space is imposed on the second tableau. This is a rigidity obstruction, not a width-19 exclusion.

Use the existing chart after the raw deletions. In row notation put \(Y=I-C,\ h=2bYA-bY^2\) and likewise \(h'\). Clocks agree. Write \(\sigma=e_p^\top-e_q^\top\), \(q<p\), \(p\in\{16,17\}\) raw, \(h_p\ne0\). All other positions from 16 onward live. On the copied pair the clocks coincide. Use the original gauge \(w\in F_4\) equal to \(P(c)\) on the seven regular raw classes, zero on the cores, omission and living positions, with \(\deg P\le4\) and \(P(\tau)\ne0\) by active discrepancy. There are three core indicator groups, the seven regular groups, one omitted group, and seven living groups, counting the pair just once in its own group. Regular and omitted groups have distinct labels and nonzero aggregate \(h\).

### Two comparison rows

Ordinary order gives \(hE_9=h'E'_9=0\) without alignment. Indeed on a homogeneous profile of grade \(m\le9\) with scalar model \(kX^m\), both \(2bYA\) and \(bY^2\) read \(2k/[(m+1)(m+2)(m+3)]\), and likewise for the primed tableau. Consequently \(b'-b\) kills \(U,P_{11}(c),wP_6(C)\), and \(h'-h\) kills \(U,P_9(c),wP_5(C)\), using only the unchanged grade-four profiles and clock marks.

The core group sums therefore vanish. On the seven regular groups the first row has zero group sums by Vandermonde, and the second has sums proportional to those of \(h\), by the same seven nonzero barycentric head weights. Subtract that multiple of \(h\). The eight remaining groups (living and omitted) have distinct clocks, so their sums vanish by the scalar moments. Only pair contrasts remain. But \(h'_{18}=-b'_{18}(1-c_{18})^2=h_{18}\ne0\) by strictness, \(c_{19}=1\), and the first row's contrast support. Thus
\[
                    b'-b,\ h'-h\ \in\mathbb R\sigma .
\]

### One triangular sweep

For each next grade \(j=5,\ldots,9\), suppose all profiles through \(j-1\) are unchanged. It suffices to consider advances \(A\phi\), \(\phi\in E_{j-1}\), since products of lower grades are already unchanged. Put \(v=(A'-A)\phi\). Every row of \(A'-A\) kills \(E_{j-2}\). If the latter projects onto the first \(m\) positions, strictness forces \(v\) to vanish through \(m+1\). Use the following prefix lengths, whose short proofs are below:
\[
\begin{array}{c|rrrrr}
 j & 5&6&7&8&9\\ \hline
 m & 5&8&10&13&14\\
 \text{maximum living positions after }m+1 & 6&5&5&4&3\\
 \text{maximum raw representatives other than }p & 6&4&3&1&0
\end{array}
\]
The counts use the three early regulars \(a,b,x\), the first proper living position 8 at \(x\), the two raw positions 9,10 forced by the shared cut, and the two raw deletions. For grade 7 there are at most five living and three ordinary raw representatives after position 11.

Whenever \(\sigma A'\phi=0\), the comparison rows give
\[
          b C^i v=0\quad(0\le i\le11-j),\qquad
          h C^i v=0\quad(0\le i\le9-j).
\]
The living counts and distinct clocks make \(v\) entirely raw. For \(j\le8\) the new pair condition applies to every \(\phi\), and the old pair agrees too, so \(\sigma v=0\). Thus the two entries of the pair coincide and we can work with group sums. If the first peer lies in the vanished prefix or lives, both entries vanish. Otherwise the two form one active regular or omitted group: a core representative is already early.

At grade five alone there is one extra possible group. The same comparison on the product \(w\odot A'\phi\) gives \(h(w\odot v)=0\), of paid grade \(4+5=9\) against \(h\). Subtract it from \(hP(C)v=0\): all regular terms cancel and the active omitted group has nonzero coefficient \(\bar h_\tau P(\tau)\). Thus its read is zero as well. The remaining raw group counts for grades five through eight are at most \(5,4,3,1\); the \(h\)-moments kill them by Vandermonde. Hence \(v=0\) throughout these grades.

At grade nine, under \(\sigma A'\phi=0\), the only possible remaining entry is \(p\). Here \(h_p\ne0\) alone forces \(v=0\), without assuming \(\sigma v=0\). Consequently \(\ker(\sigma A'|_{E_8})\subseteq\ker(\sigma A|_{E_8})\). The original functional is nonzero by \(\operatorname{Ann}(E_8)=L_3\) and \(\sigma A\notin L_3\); this proves the claim.

## Prefix ranks

For \(E_3\) on positions 1–5 the noncore stages are the origin and the first regular at \(a\), with the three core representatives. The \(F_3\)-reads on the cores have rank two by the first-two-core proof. The first two regular rows \(A_a,A_b\) lie in positions 4 or 5 and 6. Set \(W=P(b)/P(a)\). The row \(A_b-WA_a\), supported on the first five positions, kills \(F_3\) because \(AF_3\subset F_4=U+\mathbb Rw\). Its scalar moments of degrees \(i=1,2,3\) are
\[
                (b^{i+1}-W a^{i+1})/(i+1)
\]
by the same pure fit. They are not proportional to \(a^i\): writing \(r=b/a\), proportionality gives \(W=r^2(3-2r)=r^2(2-r^2)\), impossible. Its core restriction therefore spans the one-dimensional annihilator of the core \(F_3\)-reads. Any row supported on 1–5 killing \(E_3\) is a multiple of that row plus origin and \(a\) terms; the three scalar moments kill the multiple and the \(a\)-term, and the constant kills the origin.

For \(E_4\) on positions 1–8, \(U\) supplies the three core coordinates; \(P_4\) separates \(0,a,b,x\) and \(w\) splits the two \(x\)-reads. On 1–10, \(E_5\) adds the two further raw labels to the scalar interpolation using \(P_5\); if one is zero, use \(wP_1(C)\) to split both duplicated labels \(0,x\). The two new labels are distinct and neither repeats \(a,b,x\).

Finally the shared reconstruction §§4–5 give \(\operatorname{Ann}(E_6)=L_5=hP_3(C)+\mathbb R\sigma\), injective on 14–18. Also \(\operatorname{Ann}(E_7)=L_4=hP_2(C)+\mathbb R\sigma\) is injective on 15–18: multiply any vanishing row by \(C-c_{14}I\) to use the previous restriction; independence kills its polynomial part and column \(p\) kills the localized remainder. These are the two remaining prefix ranks.
