# Complete fifteen-live noninvariant two-pair exclusion

**Scoped theorem.** No real ordinary order-fourteen lower triangular tableau of physical width twenty in the original nonterminal \(C(2)\) window \(b_s\ne0,c_s\ne1,(e_6,e_7,e_{11})=(13,15,19)\) has fifteen distinct dirty numerical \(d\)-labels. We close the [last three-mask allocation](../dirk14-fifteen-live-three-mask-invariant-and-triple-complete/README.md): seventeen physical dirty rows with two actual pairs at distinct labels and thirteen singleton dirties, three literal joint-zero ghosts \(K\), no weighted clean, maximal invariant sixth pure part equal to \(K\). This does not close the remaining thirteen/fourteen-live support counts or any other rank window.

The decisive point is that each pair has a genuine nonzero grade-five moving mark difference, and a first proper repeated pivot refunds the scalar line in the next true grade. The first-six chronology is then reduced to the same impossibility as the previously completed sixteen-live noninvariant pair; there is one additional argument to exclude a second interposition before the sixth.

## 1. The two actual local contrasts and the next-grade band

The [fifteen-live census](../dirk14-width-twenty-nonterminal-c2-fifteen-live-census/README.md) pays \(F_5=K+\mathbb Rw,\ f_4=2,f_5=4\), the escaping product \(d\odot w\in M_7\setminus d\mathcal P_5\), a literal first dirty origin, and \(f_6=6,f_7=7\) with direct scalar/pure split at grade seven. Its maximal invariant component \(K\) and the single clock exit give the true compressed bands (as in the [three-dimensional high-live compression](../dirk14-width-twenty-nonterminal-c2-high-live-and-pair-prefix/README.md))
\[
 F_6=K+h\mathcal P_2,\qquad F_7=K+h\mathcal P_3,\qquad
 w|_{\rm ext}=hR(C)|_{\rm ext},\quad\deg R\le1 .
\tag{1}
\]
The affine multiplier bound follows from \(w,Cw\in F_6\) and the independence of the new third head power modulo \(K\) in \(F_7\); \(R\ne0\). Clear \(h,w\) on actual \(K\). The two physical peers at each repeated label \(\sigma,\tau\), \(\sigma\ne\tau\), have unequal heads, since otherwise their coordinate difference would annihilate \(E_7=\mathcal P_7+F_7\) and belong to \(M_6=d\mathcal P_4\), impossible at its local support with fourteen other dirty labels.

Let \(V\) be the monic hull of all fifteen numerical dirty labels, \(\mu_\xi=1/V'(\xi)\). The actual scalar \(d\)-moments vanish through eleven, and the \(d\odot h\) moments through seven by \(h,Ch,C^2h\in F_6\) and the true \(d\perp E_{11}\). The pooled barycentric moment nullspaces thus yield
\[
 [d]_\xi=\mu_\xi D(\xi),\quad [d\odot h]_\xi=\mu_\xi H(\xi),\qquad
 \deg D\le2,\quad\deg H\le6.
\tag{2}
\]
The scalar pooled moments of \(\mu\) vanish through thirteen; the degree caps follow directly by interpolation. At every singleton dirty \(D\ne0\) and its actual head is \(H/D\). The polynomial \(H\ne0\): otherwise the true head \(h\), cleared on masks, would be supported only at the two repeated labels, incompatible with the three independent powers in \(F_6/K\).

Define the genuine contrast
\[
 u=H(\mathbf c)-D(C)h-k \in E_6,\qquad k\in K ,
\tag{3}
\]
where \(k\) clears the literal mask entries. Its support is only the two actual physical pairs by (2), and on each pair separately \(\langle d,u\rangle_{\rm pair}=0\). Its local restriction to each pair is nonzero: if the pooled \(D=0\), then \(H\ne0\) there because of the two opposite nonzero \(d\)-entries and unequal heads; if \(D\ne0\), their two \(u\)-values differ by the nonzero \(D\) times the head difference. Since the actual two \(d\)-entries are nonzero, local annihilation then forces both actual \(u\)-entries nonzero on each pair.

The true \(d\odot w\in M_7=\operatorname{Ann}E_6\) annihilates this \(u\). At a repeated label \(r\) with rows \(i,j\), its local pairing is
\[
     \sum_{\ell=i,j}d_\ell w_\ell u_\ell
                     =R(r)d_i u_i(h_i-h_j).
\]
The factor multiplying \(R(r)\) is nonzero. The sum of the two such local pairings is zero. If \(R(\sigma)=0\), then \(R(\tau)=0\), and conversely. A nonzero affine \(R\) cannot have two distinct roots. Thus \(R(\sigma),R(\tau)\ne0\): **both actual grade-five marks \(w\) differ on their respective physical pairs**. This conclusion relies on the genuine \(E_6\) membership of (3) and not on a separately assumed local grade-five rank.

Reduce \(H/D=H_0/D_0\) by the polynomial gcd and put \(m_0=\max(\deg H_0,4+\deg D_0)\le6\). If \(m_0\le5\), multiply its scalar/profile relation at singleton rows by the two-label hull \((X-\sigma)(X-\tau)\). Both sides then vanish at all repeated peers, and correcting literal masks would put the nonzero scalar polynomial \((X-\sigma)(X-\tau)H_0\) of degree at most seven in \(F_7\), because the head multiplier \((X-\sigma)(X-\tau)D_0\) has degree at most three. Its evaluation is nonzero on the thirteen distinct singleton labels, contrary to the grade-seven direct split. Thus \(m_0=6\); in particular there is no nonconstant common factor (both original degrees would have lowered by at least one).

Now \(E_8|_{\rm ext}\) contains \(\mathcal P_8+h\mathcal P_4\) by the clock advances in (1). A relation \(p+hq=0\) with these degree bounds gives \(Dp+Hq=0\) at thirteen distinct singleton dirty labels, hence as a polynomial identity of degree at most ten. Coprimality gives \(p=H L,\ q=-D L\), with \(\deg L\le2\) because \(\max(\deg H,4+\deg D)=6\). At either pair, unequal heads force \(p(r)=q(r)=0\), so \(L(r)=0\). Conversely that condition suffices. The relation space is exactly the single line \(L\in\mathbb R(X-\sigma)(X-\tau)\). The exterior span has rank \(9+5-1=13=e_8-3\), so
\[
                         E_8|_{\rm ext}=\mathcal P_8+h\mathcal P_4 .
\tag{4}
\]
The equality \(e_8=16\) is the original rank staircase, not a hypothesis on a projected method.

All \(h\mathcal P_4\) are genuine \(F_8\). Subtract such a head component from an \(F_8\) vector in (4) and correct literal masks \(K\subset F_5\); its scalar polynomial \(p\in\mathcal P_8\) has evaluation in the true \(F_8\). Since every pure vector vanishes at literal first origin, \(p(0)=0\), and ordinary scalar/pure pairing through degree five gives \(\int_0^1p\varphi=0\) for \(\deg\varphi\le5\). Quadrature also spends at most degree thirteen. This scalar polynomial plane \(\mathcal S\) has dimension two by positive \(x\,dx\) Gram after removing the factor \(X\). Its nonzero member
\[
                   S_*=(X-\sigma)(X-\tau)H
\]
has evaluation in \(h\mathcal P_4\) off masks by (3); hence it indeed belongs to \(\mathcal S\). It vanishes at both repeated labels. At any proper repeated \(r\ne0\) evaluation is nonzero on \(\mathcal S\), since the two spanning polynomials \(X J_6^{[x]},X J_7^{[x]}\) (monic orthogonal polynomials for \(x\,dx\)) cannot both vanish at \(r\). Otherwise integrating \(x J_7^{[x]}(J_6^{[x]}/(X-r))\) gives zero by orthogonality but the positive norm of \(J_6^{[x]}\) by monicity of \(J_7^{[x]}/(X-r)\). Thus the kernel line of evaluation at a proper repeated \(r\) is precisely the known \(S_*\) line, already absorbed in the head band. Choosing \(S_0\in\mathcal S\) nonzero at that \(r\) gives the genuine containment
\[
                    F_8|_{\rm ext}\subset h\mathcal P_4+\mathbb R S_0(\mathbf c).
\tag{5}
\]
We claim neither a direct grade-eight split nor a pure \(S_0\). The argument works whether one of the two repeated labels is numeric zero or both are proper; \(S_*\) is anchored by its actual pure evaluation even if \(H(0)\ne0\).

## 2. Nothing can repeat before the fifth distinct proper debut

Delete the three literal \(K\)-axes in the actual principal array \(T\), retaining physical order. As \(K\subset F_5\), (1) pays the true principal scalar and marked laws
\[
 \begin{split}
 Tp-Jp&\in h\mathcal P_2\quad(\deg p\le5),\qquad
 Tp-Jp\in h\mathcal P_3\quad(\deg p\le6),\\
 T(h\mathcal P_2)&\subset h\mathcal P_3,\qquad Tw\in h\mathcal P_2,
                           \quad Jp(X)=\int_0^X p(x)\,dx .
 \end{split}
\tag{6}
\]
These are exactly the three-head principal laws and moving fifth law of the [sixteen-live proper-repeat completion](../dirk14-sixteen-live-noninvariant-proper-repeat-complete/README.md), now with two distinct repeated pairs. No assumption of RK order for \(T\) is made. The literal first exterior row is zero with head zero.

No proper repeated label can complete before the fourth distinct nonzero debut: the proof in §2 of that completion combines the two physical rows to kill their unequal heads, giving an exact scalar primitive through degree six at the copied proper clock. It reads only the distinct previously seen labels, regardless of physical repetitions. If at most two proper labels have appeared, the anchored squared hull test is impossible; with three, normalize the copied clock to one and the three proper hull \(V_3\) is orthogonal to \(\mathcal P_2\) for \(x\,dx\), impossible since \(V_3(1)=0\) (test \(V_3/(X-1)\)). This argument includes a possible extra origin or other completed pair in that prefix—its scalar inputs are still zero.

If an added numeric origin occurs before the fourth, the first three proper heads are live by the mark Vandermonde argument of the [sixteen-live origin completion](../dirk14-sixteen-live-noninvariant-origin-complete/README.md): at a prospective head-zero row among these three there are at most two prior proper heads and the added origin among head-live predecessors; the three marked laws kill all prior proper taps and the two scalar diagonal values disagree. The added nonzero head at zero plus these three give four independent zero-commutator witnesses for scalar \(XV_3,XV_4\) (degrees four and five, with \(V_j\) the first-\(j\) proper distinct hull). Both the fourth and fifth diagonals are zero, regardless of their heads and any other later proper copy. If instead no completed pair occurs before the fourth, the literal origin and first four proper heads are uninterrupted; those four heads are live and the fifth is explicit by the [generic three-head commutator argument](../dirk14-three-head-generic-uninterrupted-six-stop/README.md). The latter proof needs no assumption of no interpositions between fourth and fifth, since \(XV_4\) is zero also at any such copy. Thus in either case the first three proper heads are live and the fifth proper distinct clock is explicit.

In fact **both pairs cannot complete before the fifth**. Suppose they do. Use inputs \(P-hq\) with \(P\in X\mathcal P_5,\ q\in\mathcal P_2\), imposing \(q(\sigma)=q(\tau)=0\) and the four equalities of \(P\) with \(hq\) on the first four original proper witnesses. The input space dimension is at least \(6+1-4=3\), and projection to \(P\) injective since the first three distinct heads are nonzero and \(\deg q\le2\). Their numerical inputs vanish on the full strict fifth prefix (including both repeats, any added origin, and literal origin); their images also vanish at the explicit fifth. By (6) the resulting scalar primitives \(JP\) equal \(h\) times cubics, which must vanish at both repeated labels by unequal heads and equal primitive values. The output rank on five proper labels is therefore at most two. A nonzero \(P\) has all five proper primitive values zero, so \(JP=\lambda X^2 V_5\), \(\lambda\ne0\), by the double origin root and degree at most seven. At least one completed pair is proper (the two labels differ); its clock belongs to the first four proper labels and \(q=0\) there forces \(P=0\) by the matching equation. This contradicts the nonzero derivative of \(\lambda X^2 V_5\) there. The argument did not assume the fourth head nonzero in the early-origin case.

Consequently, if the added origin preceded fourth, there can be no second pair interposed before fifth. Then the selected-probe argument of the prior origin completion transfers verbatim on the actual first-five prefix: the zero scalar and marked primitive discrepancies at the live added origin are divisible by \(X\), giving affine/quadratic multipliers of \(Ch\) on the selected probes. Its exact constant-pivot cross forces fifth=fourth, contradiction. Future repeats do not affect any physical prefix input used there. Thus no pair completes before the fourth.

If a proper copy completes between fourth and fifth, the other pair cannot complete there or earlier by the preceding two-pair rank argument. Hence the exact three-unrepeated-donor reciprocal calculation and explicit-fifth cross of §2 of the proper-repeat completion apply to this literal prefix (it has no extra row beyond the single proper copy). They exclude it. If an added origin completes between fourth and fifth, again the other pair has not completed before fifth. Since \(R(0)\ne0\) by §1, the moving-grade-five compensated commutator and adjacent swap in §3 of the proper-repeat completion make that origin explicit and move it to immediately after the fifth (its mutual taps with the explicit fifth are both zero). This is merely permutation of the principal array, preserving (6) and all relevant prefix inputs; it exhibits an uninterrupted first five followed by an added origin. The endpoint multiplier gate of §4 of that proof excludes this, independently of any later extra row. Hence **the literal origin and the five distinct proper debuts are uninterrupted**.

## 3. At most one copy may occur before the sixth

The generic three-head theorem excludes an uninterrupted six-proper prefix from (6), so at least one extra row occurs after fifth and before the distinct sixth. The first such extra row is necessarily a copy of a previously seen label. The moving \(w\)-compensated commutator of §3 of the proper-repeat completion forces that first copy explicit since its local \(w\)-values differ by §1. A proper donor copy (one of first four) would have zero tap from the original explicit fifth by the scalar \(XV_4\) commutator, and the adjacent swap would move it between fourth and fifth. Any second extra row remains after fifth, so the previously cited single-copy cross excludes it. An added origin as first extra is excluded immediately by the endpoint multiplier gate, which uses only the first-five prefix and that explicit copied row. Thus this first extra row is a copy of the original fifth proper clock itself.

The same endpoint gate of §4 of the proper-repeat completion rules out a dead fifth and, for a live fifth, gives the normalized hypergeometric parameter \(s=-1\), with normalized fifth clock one. All the original five proper heads are now live and the first copy explicit. Use its exact live-first-five mesh \(U,V=(X-1)U,N,W\) under the guarded \(A,M\ne0,\ U(0)U(1)\ne0\) of the generic three-head proof. Write \(f=XV,\ m=(X-1)W\). The actual numerical inputs \(f,\ m-(C-I)h,\ Xf,\ Xm-C(C-I)h\) vanish through the literal first origin, original five proper rows, and first copied fifth. Their scalar degrees are six, six, seven and seven respectively; the last marked input uses \(h,Ch,C^2h\in F_6\). The true degree-seven scalar primitive errors and marked images, after literal-mask correction, belong to \(F_8\). As in the previous n16 proof, the exact endpoint zeros are
\[
                            J(Xf)(1)=J(Xm)(1)=0.
\]
At the two first copied fifth peers, the last two actual discrepancies have two zero values. In the genuine grade-eight containment (5), selected with this proper repeated label, the unequal heads force the quartic head multiplier to vanish at one, and the remaining scalar coefficient zero by its nonzero value at this proper repeated label. Thus both discrepancies are genuine numerical \(h\mathcal P_4\) multiples on the entire exterior. Their uniquely determined multipliers on the original five live donors are
\[
 Q_f=\operatorname{rem}_{V}(NJ(Xf)/X),\qquad Q_m=\operatorname{rem}_{V}(NJ(Xm)/X),
\]
as in the n16 first-copy refund. A possible later interposed second copy does not disturb this actual deduction from earlier physical values.

Suppose a **second proper copy** occurs before the distinct sixth. Its clock \(r_2\ne0,1\) is one of the first four original proper clocks since the two repeated labels differ. The scalar inputs \(f,Xf\) are still zero through that copy (all preceding labels are among origin and the five distinct proper labels). Their actual numerical outputs are zero at both original and copied \(r_2\). Their discrepancies have the genuine head cubic/quartic forms just earned, so equal primitive values and unequal heads force both multiplier values zero there, hence
\[
                           Jf(r_2)=J(Xf)(r_2)=0 .
\]
At one the same \(Jf(1)=0\) follows from the first copy comparison for \(f\), and \(J(Xf)(1)=0\) is already checked. The ordinary polynomial \(J^2f=XJf-J(Xf)\), of degree eight, has triple roots at both \(1\) and \(r_2\) (its successive first two derivatives there are \(Jf,f\), both zero). It also has an origin root of order at least three because \(f(0)=0\). Those nine root multiplicities are impossible in degree eight. This excludes a second proper copy before the sixth.

If an **added origin** is the second extra row before sixth, its head is nonzero and the clock-multiplied inputs \(Xf,\ Xm-C(C-I)h\) still vanish through it, including both first-fifth peers and the new numeric origin. Their actual images and scalar primitives vanish at the new origin, so \(Q_f(0)=Q_m(0)=0\) in the genuine refunded quartic head band. At the guarded \(s=-1\) mesh the exact formulas are
\[
 U(0)=-(5A+M-60)/840,\quad
 Q_f(0)=\frac{(5A+M-60)(20A+13M-420)}{3556224000},\quad
 Q_m(0)=\frac{(5A+M-60)(13M-420)}{630AM}.
\]
The hull guard \(U(0)\ne0\) and reciprocal \(A,M\ne0\) are already paid. Both zero equations would force \(13M=420\) and \(20A+13M=420\), hence \(A=0\), contradiction. This excludes the added origin as second extra.

Thus there is exactly one copied physical row strictly before the sixth distinct proper debut, namely the explicit live own-fifth copy with \(s=-1\). The other numerical pair necessarily completes later.

## 4. Finish the actual first-six contradiction

The final sixth comparison of §5 of the [sixteen-live proper-repeat completion](../dirk14-sixteen-live-noninvariant-proper-repeat-complete/README.md#5-genuine-next-grade-and-the-live-own-fifth-copy) has precisely these hypotheses:
* the literal origin, original five distinct proper live heads with explicit fifth, its explicit unequal-head copy, then the distinct sixth without another interposition;
* the genuine degree-five/six scalar and marked laws (6), and \(w=hR,\ R(\rho)\ne0,\ Tw\in h\mathcal P_2\);
* the true grade-eight containment of the form \(h\mathcal P_4+\mathbb RS_0\), with \(S_0\) nonzero at the proper fifth repeated label, as in (5), so the two clock-multiplied probes have the exact refunded quartic multipliers.

All these hypotheses have been earned in this original two-pair chart; no future row is used in that proof. Consequently its exact two-probe cross forces \(M=20,\ z_6=(8-A)/9\) with \(\delta_6=0\), and its moving-grade-five and scalar zero commutators force both actual taps from the fifth pair into the sixth zero. Its two guarded primitive residuals then require \(A=4/5\) and \(A=-10\) simultaneously. This contradiction excludes the last two-pair allocation.

The prior invariant-and-triple completion, four-mask one-clean and dirty-pair completions and five-ghost exclusion already cover the other fifteen-live census allocations. Thus the entire original fifteen-live count is impossible. No unrestricted stage-count increase or lower live-count closure is claimed.

## Replay

The first and final cross identities are pinned from earlier exact mathematical endpoints. The only new coefficient check is the two \(s=-1\) grade-eight origin multiplier formulas and primitive root multiplicities in §3. Both exact modes verify them, using symbolic integration/inversion in direct mode. The profile, chronology and local pair arguments are mathematical, not a native Lean certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
