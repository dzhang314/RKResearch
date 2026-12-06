# Full-eleven, M3-double, core-free DIRK14: zero signed pools are impossible

**Scoped theorem.** An original real ordinary lower triangular width-twenty order-fourteen tableau with
\[
(e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,18,20)
\]
and with zero maximal clock-invariant part in \(M_6=\operatorname{Ann}E_7\) cannot have every numerical pool of its true reverse generator \(q\) zero. The non-\(C(2)\) case was already excluded; this proves the complete zero-pool case with \(C(2)\), not a theorem about live pools, nonzero reverse cores or other rank tuples. In particular \(q\notin\operatorname{Ann}E_{11}\). The missing fifth pointwise product identity is **not** used when \(f_5=4\).

## 1. Actual ranks and the surviving fifth grade

Use the true common flag of §§1–3 of the [full-eleven non-C(2) proof](../dirk14-width-twenty-marked-full-eleven-m3-corefree-nonc2-complete/README.md). The original terminal has \(b_s\ne0,\ c_s=1,\ A e_s=0,\ q_s=0\). With \(C=\operatorname{diag}(\mathbf c)\), \(M_j=\operatorname{Ann}E_{13-j}\), \(M_j^0=M_j\cap\{z:z_s=0\}\), and \(\mathcal P_d\) denoting scalar degree at most \(d\), the true reverse bands are
\[
M_j=M_j^0=q\mathcal P_{j-2}(\mathbf c)\ (3\le j\le6),\quad
M_7^0=q\mathcal P_5(\mathbf c),\quad M_2=0 .
\]
Products by clocks in these formulas are coordinatewise. In particular the genuine clock closure \(B_{11}=E_{10}+CE_{10}\) (not all of \(E_{11}\)) is killed by \(q\) and the scalar \(q\)-moments through eleven vanish. The true ordinary products satisfy \(b\odot F_j\subset M_j\); the low signed product cap \(q\odot F_j\subset q\mathcal P_j\) is paid for \(j=2,3,4\), and for \(j=5\) only when \(f_5=5\).

Under \(C(2)\) the literal first row and clock are zero, and every pure value there is zero. Thus the degree-seven scalar overlap line \(L_7(\mathbf c)\) cannot lie in \(F_7\), since \(L_7(0)\ne0\). The exact forward ranks are \(f_3=1,\ f_6=6,\ f_7=7\), \(F_7=F_6+CF_6\). Every literal joint-zero nonterminal axis belongs to \(F_6\): its axis is in \(E_6+\mathbb R e_s=\operatorname{Ann}M_7^0\), and its degree-six scalar component vanishes by the positive scalar Gram for \((1-x)dx\) as in the common flag proof. Denote their coordinate span by \(K\), of rank \(k\). None is the literal first row.

A numerical dirty label has some physical \(q_i\ne0\), a clean nonterminal row means \(b_i\ne0,q_i=0\); let \(n\) count the dirty labels and \(m\) count the nonterminal clean rows. Suppose every numerical \(q\)-pool vanishes. The causal reverse projection in §1 of the [marked zero-pool proof](../dirk14-width-twenty-marked-rank-six-zero-pool-projection/README.md) needs precisely \(M_6=q\mathcal P_4,M_7^0=q\mathcal P_5\), the actual reflected scalar discrepancies through grade six, and the actual weighted quadrature. All these are paid by the common flag; it therefore gives \(n\ge8\) without needing \(q\perp E_{11}\). The nineteen nonterminal slots and at least two dirties per zero-pooled label give \(n\le9\). The ordinary quadrature tested against \((1-x)\) times a squared hull requires at least seven distinct labels away from one with nonzero ordinary pooled weight.

For the paid low product caps write \(qf=qR_j,\ bf=qT_{j-2}\) (coordinatewise). At a numerical dirty label with nonzero dirty \(b\)-mass, pooling \(bf=qT_{j-2}\) gives \(R_j=0\) there, because the signed pool is zero. More than \(j\) such labels make \(R_j\) identically zero and \(f\) jointly silent. At \(n=9\) there is at most one nondirty nonterminal row and at least six dirty contributing labels; the quartic cap gives \(F_4\subset K\) of rank at least two, impossible. At \(n=8\) there are at most three nondirty rows, hence at least four dirty contributing labels. The cubic cap gives at least one literal ghost, then the quartic cap (at least five dirty contributing labels) gives \(F_4\subset K\) and \(k\ge2,\ m\le1\). If \(f_5=5\), the independently earned fifth cap and at least six dirty contributing labels would make \(F_5\subset K\), impossible. If \(f_5=3\), strict growth gives \(f_4=2\); the outgoing two-detector gain excludes invariant \(F_4\) at a unit gain, so \(F_5=F_4+CF_4\subset K\), necessarily \(F_5=K\) of rank three. The genuine two-debut mask argument of §2 of the marked zero-pool proof (inputs \(x(x-a)(x-t)\mathcal P_1\) on the actual mask) contradicts \(AF_4\subset F_5\). Thus \(f_5=4\); \(f_4=3\) would make \(F_4=K\) invariant and require \(f_5\ge5\). We have proved
\[
 n=8,\qquad f_4=2,\ f_5=4,\ f_6=6,\ f_7=7.
\]
The remaining possible physical allocations are precisely
\[
(k,m,\text{dirty rows})=(3,0,16),(2,1,16),(2,0,17).
\]
The first two have eight pairs; the last has one triple and seven pairs. The terminal is not included in these counts.

## 2. A genuine pooled fifth functional replaces the absent pointwise cap

Let \(V\) be the monic hull of the eight dirty labels and \(\mu_\xi=1/V'(\xi)\). In this section brackets mean summation over the actual dirty coordinates at a fixed numerical label. For \(f\in F_5\) the moments of \([qf]_\xi\) through degree six vanish: up through five this is \(F_5\mathcal P_5\subset E_{10}\), and the sixth is in \(CE_{10}\). The eight-label Vandermonde nullspace is one-dimensional, so there is a genuine linear functional \(\Psi\) on \(F_5\) with
\[
                    [qf]_\xi=\Psi(f)\mu_\xi .
\tag{1}
\]
Also \(bf\in M_5=q\mathcal P_3\) pointwise. Since \(F_4\subset K\), it lies in \(\ker\Psi\).

For \(f\in\ker\Psi\), the actual two dirty \(q\)-entries at any pair are opposite nonzero numbers, so its two \(f\)-values agree. At a contributing dirty pair their common value vanishes: the \(bf=qT_3\) pool is zero and the pair's ordinary \(b\)-sum is nonzero. Hence \(T_3\) vanishes at that label. Even allowing the one clean and the single triple, there are at least five contributing pairs. Thus \(T_3=0\) and \(bf=0\) pointwise for every such \(f\). At each pair not entirely \(b\)-zero its common value is zero. At the triple its entries are supported on the actual \(b\)-zero coordinates with local \(q\)-dot product zero. Elsewhere it is supported only on \(K\).

Write \(U\) for the maximal clock-invariant part of \(F_6\). It contains \(K\), has dimension at most four by the actual degree-six three-detector projection, and every local component of \(U\) is pointwise \(b\)-zero and has zero \(q\)-dot product. Indeed it is pure and \(q\) annihilates \(E_6\); for a localized component its true product with \(b\) belongs to \(q\mathcal P_4\) while supported at only one label, so that polynomial has at least seven distinct roots. At clean rows and the terminal the ordinary product is zero. Clearing its \(K\) component now gives exactly the same local pair indicator and triple kernel spaces described for \(\ker\Psi\). This bounds the possible local invariant directions without assuming any individual ordinary weight positive.

First suppose \(\Psi=0\). All of \(F_5\) is in the direct clock-local space just described. Its dimension is at most four:
* For eight pairs with \(k=3,m=0\), at most one pair is entirely ordinary \(b\)-zero; with \(k=2,m=1\), at most two are entirely \(b\)-zero.
* With a triple and \(k=2,m=0\), if the triple is entirely \(b\)-zero its local \(q\)-kernel has rank two and all seven other pairs contribute. Otherwise this local kernel on \(b\)-zero coordinates has rank at most one, and at most one other pair is entirely \(b\)-zero.

Equality with rank four shows \(F_5\) is invariant and \(U=F_5\). We next exclude this situation by its actual quotient laws.

## 3. The invariant full-affine projection

Use ordinary causal coordinate elimination along \(U\), localized at each clock with earliest nonzero pivots. Thus the eliminated component \(P=I-E\pi\) maps into \(U\), commutes with the clock, and is lower triangular; \(E\) inserts zeros on omitted pivot rows, \(\pi\) retains the nonpivot entries after subtraction, and \(T=\pi AE\) is lower triangular in retained order. Invariant elimination does not assert RK order for \(T\). One-exit compression of the symmetric original clock on \(F_6/U\) gives
\[
          F_6=U+h\mathcal P_1,\quad F_7=U+h\mathcal P_2 .
\]
The original scalar moments are preserved with base \(\beta=\pi\mathbf1\) and covector \(bE\), since \(b\) kills \(U\). Put \(g=\pi h\). True scalar and marked primitive errors give
\[
\begin{array}{ll}
T(\beta p)-\beta Jp\in g\mathcal P_1&(\deg p\le5),\\
T(\beta p)-\beta Jp\in g\mathcal P_2&(\deg p\le6),\\
Tg,\ T(Cg)\in g\mathcal P_2.&
\end{array}
\tag{2}
\]
Here \(Jp(x)=\int_0^x p(t)\,dt\); the omitted scalar correction \(\pi A Pp(\mathbf c)\) is in \(\pi F_6\) because \(U=F_5\). The analogous marked correction is in \(\pi F_7\). These are the actual quotient clocks and chronological rows.

At each physical clock the full local trace of \(E_7\) is the entire coordinate fibre: otherwise a nonzero local covector annihilating it would be in \(M_6=q\mathcal P_4\), impossible by the seven other dirty labels. After elimination this local trace is spanned by \(\beta,g\), hence has at most two surviving coordinates. Every nonzero \(\beta_i\) can be normalized to one by diagonal similarity (rescaling \(g,T,bE\) consistently). At a pair with both ordinary weights zero, its invariant local direction is the full pair indicator, leaving exactly one zero-base residual. At an entirely \(b\)-zero triple the full local \(q\)-kernel leaves exactly one residual with zero base, because the total \(q\)-pool is zero. At a mixed triple with one local invariant direction on two \(b\)-zero rows, the partial \(q\)-sum of those two is nonzero (the third entry is nonzero and the total sum is zero); thus its local kernel vector has distinct nonzero coordinates. Eliminating the earlier pivot leaves a nonzero scalar base at the supporting peer, as well as the remaining third base. These statements cover every possible local direction attaining the rank four above. The literal ghost axes have simply been removed. There are at most two zero-base residuals at distinct labels, each with nonzero \(g\), and any two base-live peers at the same label have unequal normalized heads by the full local trace. The original literal first row survives with zero head, clock zero, base one, and zero row, since all pure vectors vanish there. Positive ordinary quadrature supplies at least five distinct nonzero base-live labels (if fewer, the scalar square of \(x\) times their hull contradicts the preserved integral).

The [full-affine obstruction](../dirk14-fifteen-live-three-mask-invariant-and-triple-complete/README.md#4-full-affine-two-head-bands-cannot-have-one-zero-base-residual-and-repeated-labels) applies with any number of distinct residual labels, not merely one: the following verifies the precise extension. First take \(\beta xV_3\mathcal P_1\), where \(V_3\) is the hull of the first three distinct nonzero base-live clocks. The actual input vanishes throughout the prefix before the fourth, including any zero-base residual. The rank-two primitive detector and the affine band imply no completed base-live repeat or zero-base residual anywhere in this prefix: either forces the affine multiplier to vanish at that label and leaves rank at most one. The three actual heads are then nonzero by the induction with \(Tg,T(Cg)\) of the cited proof. Its commutator on \(\beta xV_3,\beta xV_4\) is in \(g\mathcal P_2\); the three earlier values vanish, forcing fourth and fifth diagonals zero. Actual residuals and copied labels have zero scalar input throughout the needed prefixes. The constant-pivot arithmetic, which uses only the uninterrupted three donors and explicit fourth, gives the same first-four profile \(W_4\) and the nonconstant affine primitive multiplier \(P_1\) of the cited proof.

Let \(D_{\rm early}\) now contain **all** residual labels strictly before the fifth proper base-live debut and labels of completed base-live repeats in that prefix. Put \(r=|D_{\rm early}|\). The actual adjusted inputs \(\beta P-gQ\), \(P\in x\mathcal P_5,Q\in\mathcal P_1\), can be made zero on the first four proper rows and every extra row by choosing \(Q|_{D_{\rm early}}=0\). Their dimension is at least \(6+\max(0,2-r)-4\), and projection to \(P\) is injective by the three live heads. Their images vanish through the explicit fifth. The primitive quadratic multipliers vanish on **every** label in \(D_{\rm early}\), by either a residual's zero base or unequal normalized heads at a completed pair. Their rank is at most \(\max(0,3-r)\), less than the input dimension. A nonzero kernel primitive is proportional to \(x^2V_5(x)\) by its five proper roots and double origin root. Its derivative cannot vanish at any first-four proper root, so no extra label is one of those four. All other early extras force \(P_1\) to vanish at their label by the scalar input \(\beta xV_4\); hence if any exists they all share one root \(\rho\). The same mark \(\beta W_4P_1-gP_1\) vanishes through the strict fifth prefix, and the quadratic primitive multiplier vanishes at \(\rho\). The exact formulas of the cited obstruction give \(t=2/7,\rho=d_4\) (using its paid denominator guards), contrary to \(\rho\) not one of the first four proper clocks. With no extra, its final constant-pivot marked/scalar primitive comparison contradicts the distinct fifth. This proof of (2)'s impossibility uses the exact same arithmetic as the cited full-affine argument, and explicitly refunds multiple residual labels. It excludes \(\Psi=0\).

## 4. The nonzero pooled functional: rank-three core or one scalar cut

Suppose \(\Psi\ne0\) and choose \(w\in F_5\) with \(\Psi(w)\ne0\). Its pooled \(qw\) is nonzero at **all eight** labels by (1). The kernel of \(\Psi\) has rank three. For \(f\) in that kernel, the actual products \(fw,Cfw\) lie in \(E_{10},B_{11}\), so the pooled \(qfw\) has moments zero at degrees zero and one. Outside \(K\), \(f\) can be nonzero at at most two dirty labels by §2's physical count (the entirely \(b\)-zero pairs and, if allowed, the triple). Thus the local pooled \(qfw\) is zero separately at each such label by the two-row Vandermonde test. At an entirely \(b\)-zero pair this forces the common value of \(f\) to be zero, since the local pooled \(qw\) is nonzero. Therefore with eight pairs all kernel vectors lie in \(K\); \(k=2\) is impossible, and \(k=3\) gives \(\ker\Psi=K\). With a triple \(k=2\), the kernel is \(K+\mathbb R v\) for an actual nonzero vector \(v\) supported on the triple, on \(b\)-zero coordinates with local \(q\)-dot product zero. It is invariant. There is no use of equality of \(E_5\) values or any same-clock shear.

In both cases \(\ker\Psi\subset U\), so \(\dim U\) is three or four. If it is three, \(U=\ker\Psi\), and one-exit compression gives \(F_6=U+h\mathcal P_2,\ F_7=U+h\mathcal P_3\). At each pair unaffected by this extra triple direction, the projected local span of the scalar base and head has full rank two, as shown by the local \(E_7\) test. At an actual triple, eliminating its sole \(v\) direction likewise leaves two coordinates with full rank two scalar-base/head span; its scalar base is nonzero. In fact if the terminal shared any of these labels, after clearing \(K\) there would be at least three surviving coordinates there, impossible by full local trace. Therefore all eight dirty labels and the distinct terminal label have nonzero scalar base after projection. At each of the eight labels the two vectors \(\beta,g\) are independent (it also suffices to use the seven untouched pairs). Since the projected \(E_8\) contains \(\beta\mathcal P_8+g\mathcal P_4\) by \(CF_7\subset E_8\), its dimension is at least fourteen: matching these two profiles at at least five full-rank labels forces the head polynomial identically zero, then the scalar polynomial vanishes at nine distinct labels. But the actual dimension is \(e_8-\dim U=13\). Contradiction.

If \(\dim U=4\), the local directions allowed by §2 and the kernel just found leave precisely these possibilities:
* \(K\) rank three, all pairs: the extra direction is an indicator of an entirely \(b\)-zero pair.
* \(K\) rank two, triple: either its full two-dimensional \(q\)-kernel on entirely \(b\)-zero rows, or one invariant direction \(v\) on a mixed triple and one entirely \(b\)-zero pair indicator. Indeed an entirely \(b\)-zero triple forces all seven other pairs contributing; a mixed triple allows at most one entirely \(b\)-zero pair.

Under the same causal elimination, there is now exactly **one** zero-base residual, at label \(\sigma\) (the indicated full pair or full triple). Its head is nonzero by full trace. All remaining base-live rows can be normalized as in §3; their paired heads are unequal. There are at least five distinct nonzero base-live labels by preserved ordinary quadrature. Here there are no nonterminal cleans, so the literal origin is dirty. Since \(U\subset F_6\) vanishes at that first row, neither an eliminated full pair indicator nor an eliminated full triple kernel can be at its label zero. Thus \(\sigma\ne0\). The only possible base-live row at \(\sigma\) after this elimination is the original literal terminal (ghost axes are removed), which is physical last. In particular \(\sigma\) differs from the first four proper base-live witnesses. The scalar omitted component of \(p(\mathbf c)\) at all other labels belongs to \(\ker\Psi\subset F_5\); at this label its component vanishes whenever \(p(\sigma)=0\). It follows that the quadratic scalar and marked laws of (2) still hold, since \(U\subset F_6\); the affine law holds on the **actual evaluation cut** \(p(\sigma)=0,\ \deg p\le5\). Notice that we do not assume \(U\subset F_5\) or a fifth pointwise \(q\)-identity. The precise array obstruction in the next section excludes this last case.

## 5. One residual and an evaluation cut: an actual fifth primitive obstruction

We state the subsidiary claim with its precise hypotheses. A causal real array has literal zero row, zero clock and head, scalar base one at that origin, at least five distinct nonzero base-live clocks, all nonzero base values normalized to one, and at most two retained coordinates per clock. There is exactly one zero-base residual at \(\sigma\ne0\) with nonzero head; any two base-live peers have unequal heads; \(\sigma\) is not one of the first four proper base-live clocks. Assume the quadratic scalar and marked laws of (2), and its affine law on the evaluation cut at \(\sigma\). Then such an array is impossible.

Indeed \(\beta xV_3\mathcal P_2\) on the strict fourth prefix gives rank three by the double-root detector. All three heads are live, and neither a residual nor a completed repeat can occur before the fourth: either would force all quadratic multipliers to vanish at its label. The actual commutator \((CT-TC-T^2)(\beta p)\) belongs to \(g\mathcal P_2\) for \(\deg p\le5,p(\sigma)=0\), by expanding the affine law and using \(Tg,T(Cg)\) and the quadratic scalar law (as in the [one-cut commutator proof](../dirk14-four-mask-one-cut-dead-fourth-exclusion/README.md)). Take \(p=xV_3(x)(x-\sigma)\). The first three values vanish by causality and actual zeros, so the commutator vanishes identically; its fourth pivot value is minus the square of its diagonal times the nonzero fourth input. Thus the fourth diagonal is zero, whether its head is live or dead.

Normalize that actual fourth clock to one by common nonzero dilation of clock and array; it preserves the grade laws and evaluation cut. In the dead-fourth case the original uninterrupted donor derivation of §§2–3 of the one-cut proof applies unchanged: the dead explicit fourth has exact scalar primitive through degree six and its two marked images vanish, fixing the first-three hull and actual scaled head values
\[
 U=x^3-\tfrac{12}{7}x^2+\tfrac67x-\tfrac4{35},\quad
 N=(42x^2-44x+9)/84,\quad g_i=t_i/N(t_i).
\]
For \(f=x(x-1)U\), the quadratic primitive multipliers on those donors are
\[
 R_f=(14-15x)/220500,\qquad R_{xf}=-x^2/8575+13x/102900-13/771750 .
\]
They are uniquely determined by the already live first-three heads, and the first fourth row is explicit. Any **first** extra row before the distinct fifth would have zero scalar images for both \(f,xf\) (zero-base residual or a base-live repeat of an earlier label); its zero primitive at the residual or equality at the repeated label forces both multipliers to vanish at that clock. This cannot occur: \(R_f\)'s sole root \(14/15\) has \(R_{xf}(14/15)=-1/1929375\). With no extra row, the exact undivided primitive cross (11) of the dead-fourth proof excludes the fifth, spending just the paid quadratic and two marked laws.

If the fourth head is live, the [live explicit-fourth proof](../dirk14-width-twenty-marked-c2-live-explicit-fourth-direct-stop/README.md) obtains its first-four actual head interpolant from the uninterrupted degree-six scalar and affine-head compensated inputs, all zero before the explicit fourth. It uses neither a fifth pivot nor the unrestricted degree-five affine law: the two marked laws and the quadratic scalar law suffice. In its normalization the true first-four hull \(V=(x-1)U\) and matching head profile \(W\) are
\[
 U=x^3-\frac{12x^2}{7-s}+\frac{36x}{(7-s)(6-s)}
       -\frac{24}{(7-s)(6-s)(5-s)},\qquad
 W=x^2((1-x)U'+sU).
\]
Here \(s\notin\{0,1,\dots,7\}\) by the divided-difference proof and the nonreal donor pair at \(s=4\). Write \(f=xV,\ W_4=W-[x^5]W\,f\), so \(W_4\) is degree at most four and matches the first-four and literal origin heads. The actual \(f,xf\) primitive multipliers from the pinned proof are
\[
 R_f=-\frac{3s-7}{15(s-3)(s-2)}+\frac{x}{6(s-2)},\quad
 R_{xf}=-\frac{7s-13}{105(s-3)(s-2)(s-1)}
 -\frac{(7s-13)x}{42(s-2)(s-1)}+\frac{x^2}{7(s-1)} .
\]
With no extra before fifth, the pinned direct-stop cross applies immediately. Otherwise the first extra again forces both multipliers to vanish. Their common root must be \(r=2(3s-7)/(5(s-3))\), where
\[
                     R_{xf}(r)=\frac{(s+1)^2}{175(s-3)^2(s-1)} .
\]
Thus \(s=-1,r=1\). Because \(\sigma\) is not an earlier proper clock, the extra is a base-live copy of the fourth at one, and no other extra is possible before the fifth: the scalar input is still zero throughout each such prefix, both multipliers still require root one, and the local multiplicity is at most two.

At \(s=-1\) the true normalized polynomials are \(U=(2x-1)(7x^2-7x+1)/14\), \(W_4=-x(35x^3-60x^2+30x-4)/14\). Put \(M=(x-1)W_4\). In particular the adjusted marked input \(\beta M-(C-I)g\) vanishes throughout the strict fifth prefix, **including the copied fourth** because its clock is one, without asserting its head equals the original. Its genuine discrepancy is quadratic by \(\deg M\le5\) and exactly the two paid marked laws, and its multiplier on the first four is
\[
 R_M=-(x-1)(9x-7)/18,\quad R_f=-(x-1)/18,\quad
 R_{xf}=-(x-1)(9x-1)/126.
\]
Let \(z\) be the actual new fifth proper clock, with actual diagonal \(\delta\) and head \(g_z\). For \(B=xR_f-R_{xf},G=J^2f\), comparing the two scalar probes removes the fifth diagonal and gives \(g_z B(z)=G(z)\). The scalar \(f\) and adjusted marked \(M\) fourth-prefix zeros additionally give at this fifth
\[
 \delta f=Jf-g_z R_f,\qquad
 \delta (z-1)(W_4-g_z)=JM-g_z R_M .
\]
All unindexed polynomials here are evaluated at \(z\). Cross-multiply these equations and multiply by \(B(z)^2\), substituting only the paid identity \(g_z B=G\) (no division by \(B\), diagonal or head). The resulting expression vanishes at \(z\), yet the exact polynomial identity is
\[
 f(JM\,B-GR_M)B-(Jf\,B-GR_f)(x-1)(W_4B-G)
 =\frac{x^4(x-1)^6(2x-1)^2(7x^2-7x+1)^2}{691488}.
\]
It is nonzero at the distinct new proper fifth, since its only roots are the literal origin and the first-four actual hull. No additional \(C^2g\) marked law is used. This finishes the one-residual cut obstruction and so excludes the final \(\Psi\ne0\) case.

Thus all original zero numerical pools are impossible within the stated full-eleven M3-double reverse core-free rank cell. Live numerical pools must still be addressed.

## Replay

The shared verifier pins the direct mathematical endpoints. The two exact arithmetic modes check the newly needed dead/live simultaneous multiplier root guards, the \(s=-1\) first-four profile and adjusted marked cross, and the rank/slot inequalities. The proof for real arrays is the stated mathematical argument, not a finite enumeration of clocks and not a new native Lean result.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
