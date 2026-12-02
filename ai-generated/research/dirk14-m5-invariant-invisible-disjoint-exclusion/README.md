# Real DIRK14 width 19: no invariant invisible two-mask disjoint branch

There is no tableau in the real width-19, terminal-one C(2) ordinary DIRK \(M_5\) shape \((\dim E_7,\ldots,\dim E_{11})=(14,15,17,18,19)\) with \(k=1,z=2,\ F_4=U_f,\ f_5=4,\ 0\ne d\in U_r\), nonzero numeric pooled reverse \(q\), and **neither true mask overlapping \(w\)**. In particular this excludes both nonzero-\(B\) common-origin counts \(m=14-j\) and \(m=15-j\). In fact no hypothesis on \(B\) is needed: the same disjoint argument includes \(B=0\). This proof uses a forward linear transfer and not the signed reverse norms of either an overlap or an escaping chart. It makes no claim when a mask overlaps \(w\), or about the unrestricted stage bound.

## 1. Literal class scope and scalar bands

Work with the [actual class algebra](../dirk14-m5-invisible-class-reflected-contacts/README.md), §1, in which
\[
 E_{10}=B_\infty=\operatorname{Ann} d
 =\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_7(c),
 \qquad E_8=\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_4(c).
\]
Here the \(E_8\) identity is the initial step of the [numerical clock bands](../dirk14-m5-reverse-core-zero-pools/README.md), §1. The true fixed masks \(H_1,H_2\) span \(U_f=F_4\); their clocks are distinct and nonzero. In the current disjoint case \(w=0\) on both. The genuine \(w,Cw\) belong to \(F_5\), with \(m\ge8\) distinct actual head clocks. The true terminal identity is
\[
             e_s=G(c)+u_s+w S(c),\qquad
 G(x)=xD(x),\qquad \deg S\le3,\qquad c_s=1,\quad Ae_s=0,
\]
where \(D=L'_7/56\), \(L_n\) is the \(n\)-th shifted Legendre polynomial, \(G(1)=1\), and \(u_s\in U_f\). The literal origin row is zero with \(w=0\), off both masks.

A single numerical clock block restricted to the mask complement has all its \(E_{10}\) evaluations of the form \(\alpha+\gamma w\). Distinct literal classes there are exactly distinct \(w\)-values; equal \(w\) and equal clock imply equality on the whole displayed \(E_{10}\). In fact at most **two** distinct classes are possible: \(w^2\) is true \(E_{10}\) by the square of a true \(F_5\) vector and must have the same affine local form. The monic quadratic \(X^2-\gamma X-\alpha\) cannot have three distinct real roots. This rules out a third total unmasked state, *including a clean state*, regardless of the ordinary class weights. It does not say there are at most two physical rows at that clock; the one actual duplicated class of two physical rows from the class algebra has not been deleted from the method.

For the linear grades used here,
\[
   F_5=U_f+w\mathcal P_1,\quad
   F_6=U_f+w\mathcal P_2,\quad
   F_7=U_f+w\mathcal P_3.
\]
These are the caps in the [no-overlap class geometry](../dirk14-m5-invariant-invisible-class-geometry/README.md), §2. Alternatively \(E_7=\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_3(c)\) follows by dimension and genuine grades of \(w,Cw\) and their advances by \(C\). A pure \(F_7\) scalar model in this band has orthogonality through degree six and value zero at the original origin, hence vanishes. The lower caps then follow by \(C F_i\subset F_{i+1}\), invariance of \(U_f\), and the independent head powers. A pure \(F_8\) error in the actual \(E_8\) formula above with zero value at the literal origin has at most the scalar line \(H_8=L_6+L_7\), in addition to \(U_f+w\mathcal P_4\). Indeed its scalar polynomial has degree at most seven and has true zero moments against all degrees through five (the grade sum is at most 13); after subtracting the already genuine pure head and core terms, this leaves \(\operatorname{span}(L_6,L_7)\). Its value at zero cuts that span down to \(H_8\). No positivity of individual \(b\)'s is used.

## 2. One actual compensated lower triangular matrix for all three tests

For any anchored scalar input \(p(c)\), subtract \(\sum_i p(c_{H_i})H_i\) to clear both masks. More generally \(P\) denotes the linear projection that subtracts the two mask values times their indicators on actual class-constant vectors. It is the identity on the complement, and \(CP=PC\) since each mask has one true clock. Pure mask corrections do not change the model of the input and cost grade at most four. Head inputs used below already vanish on the masks. Thus the operator \(P A\) on vectors with zero masks models precisely the actual principal lower triangular complement matrix \(N\). In a two-step read the first output is cleared **before** using it as the next input, so \(N^2\) is the same masked matrix squared, not the complement of an unapplied physical correction. The first mask corrections add pure terms in grades at most six to a two-step commutator, never a spurious \(H_8\) term.

All inputs, intermediate masked values and outputs in the following ledger are of grade at most eight, and hence are class-constant by actual \(E_{10}\). For these reads only one can retain earliest representatives and move a removed copy's taps to its representative. At a retained early row a later donor could not have contributed originally, and every moved tap sees an equal input, also when the input is an intermediate advance. Thus this chronological compression preserves both advances and \(CN-NC-N^2\). It is not a nonlinear RK contraction and does not identify the physical weights of a signed duplicate. The earliest representative's diagonal is unchanged, since a later copy cannot contribute to that row. The anchored origin class with \(x=w=0\) is zero on every tested input and every output, including \(H_8(0)=0\), and may be dropped. Any actual active zero is one of the two possible unmasked states at zero, not the discarded origin.

Write \(x\) for the retained clock and \(Jp(x)=\int_0^x p(u)\,du\). The following are true reads of this one reduced linear bank, with \(w\) the retained actual head:
\[
\begin{array}{c|c|c}
 \text{input and output} & \text{grade of pure error at most} & \text{error after clearing}\\ \hline
 Np-Jp,\ p(0)=0,\ \deg p\le4 &5&w\mathcal P_1\\
 Np-Jp,\ \deg p=5,6&6,7&w\mathcal P_2,\ w\mathcal P_3\\
 N(w),\,N(xw),\,N(x^2w)&6,6,7&w\mathcal P_2,\ w\mathcal P_2,\ w\mathcal P_3\\
 (CN-NC-N^2)p,\ \text{anchored }p,\ \deg p\le4&6&w\mathcal P_2\\
 (CN-NC-N^2)p,\ \deg p\le5\ \text{or a grade-five head input}&7&w\mathcal P_3\\
 (CN-NC-N^2)p,\ \deg p=6&8&\mathbb R H_8+w\mathcal P_4\\
 Np-Jp,\ \deg p=7&8&\mathbb R H_8+w\mathcal P_4 .
\end{array}
\]
Scalar polynomials in this table are anchored. The commutator has scalar model zero by \(xJ-Jx=J^2\). The originating grade-eight errors vanish at the literal origin, so the \(H_8\) entry is the actual anchored leak just established, not an arbitrary degree-seven error. If an anchor first becomes nonzero at a new pivot, the numerical commutator there is \(-N_{ii}^2 p(x_i)\) by triangularity. The dimensions just paid suffice for the [five-prefix classification](../dirk14-m4-invariant-fourth-five-head/README.md), §§2–5, in this same bank. No scalar moment of grade fourteen is needed.

## 3. Complete forward dispatch

The classification starts with four active states; either fourth is the actual active zero and fifth is new proper, or the first four are proper and fifth is an unequal repeat of the fourth proper clock. The literal terminal cannot enter any of the tested stages: at least eight distinct head clocks remain in the bank, and at most seven can have been seen through the tested prefix. Disjoint masks remove no head clocks. At a nonterminal unmasked row, the genuine terminal equation is \(G(x)+S(x)w=0\).

* **Fourth active zero, fifth clean.** Here \(S(0)=0\) by the actual active-zero identity. At the new fifth \(t\ne0\), \(w=0\) gives \(D(t)=0\); all six such real possibilities lie in \((0,1)\). The zero diagonal is paid in the grade-five anchored commutator (four earlier distinct head zeros). The [Gaussian sixth](../dirk14-m4-dormant-fifth-gaussian-exclusion/README.md), §§1–3, needs only this true row, the three earlier ordinary active donors, the actual active zero, and the three cap levels from the table. It forces the exact three-node Gaussian hull for \(x\,dx\) on \([0,t]\) and after normalization the sixth fresh active clock \(13/15\). It handles a putative clean or unequal repeated sixth in its two primitive reads before evaluating that fresh clock. For its final terminal fit, \(D(tx)=\Sigma(x)w\) at every proper ordinary row, with \(\deg\Sigma\le2\) by the exact factor \(S(0)=0\). Thus the exact fixed gcd with \(D\) excludes the sixth for every real fifth \(t\). In particular there is no need to assert a degree-five clean remainder. For nonzero \(B\), the clean-pivot lemma separately forces \(B(t)=0\) at the actual earliest clean row. At \(m=14-j\) with common origin, \(t\) would have to be the unique noncommon clean clock; at \(m=15-j\), a proper common root. The same exact Gaussian exit covers both, with neither count needed.
* **Fourth active zero, fifth active proper.** Again \(S(0)=0\) and the ordinary terminal fit is \(D(tx)=\Sigma(x)w\), with degree at most two. This equality is true even at a proper common \(G,S\) root: both sides are then zero. It involves no division by \(S\), \(B\), or any weight. The ledger exactly supplies the [all-active seventh](../dirk14-m4-all-active-seventh-exclusion/README.md), §§1–4, including the genuine degree-six commutator and degree-seven primitive with the single anchored \(H_8\) line. Its own repeated/dormant/fresh sixth cases use that same scalar identity. Its arithmetic rules out the later repeated proper seventh on its established old knot guards and gives the actual zero diagonal and terminal determinant for a fresh seventh (dormant or active). There is no second active-zero class in the reduced bank.
* **Four proper active clocks, fifth an unequal proper repeat.** The repeated clock \(t\) has exactly its two unmasked states from §1, no third one later, and the repeated state may be clean. Both old states are literal nonterminal and the two distinct terminal-equation readings force \(G(t)=S(t)=0\). Therefore \(t\) is an interior \(D\) root and the divided terminal fit with \(S(tx)/(x-1)\) in the [repeated-fifth seventh](../dirk14-m4-repeated-fifth-seventh-exclusion/README.md), §§1–4, is guarded. The contrast there uses the actual difference of the two amplitudes, including when one is zero. The same physical bank pays its degree-six commutator refund: its scalar leak is killed by the two actual clock-\(t\) readings and the **fixed** \(H_8(t)\ne0\). Its degree-seven primitive can use only the same single anchored \(H_8\) line. The remaining sixth and seventh tests cover a later active zero and all fresh or old proper cases, with a dormant fresh seventh allowed, exactly as in that packet. No premise about \(E_9\) from \(M_4\) is imported.

This exhausts the actual prefixes. These scalar transfers neither replace a signed class weight by its numeric pool nor assume an all-positive method; indeed the tested principal bank does not use a physical ordinary weight after the actual band has been paid.

## Replay and scope

Run `bash replay.sh`, `lean -j1 DisjointInvisible.lean`, and `sha256sum -c SHA256SUMS`. The shell reruns the immutable Gaussian, all-active and unequal-repeat scalar certificates. The module-style source verifies a field-local two-amplitude ceiling and the scalar first-diagonal commutator identity. The rooted grade transfer, chronology and exhaustion are proved mathematically, not yet a single native full-tableau theorem. No overlap or escaping-chart results are invoked in the dispatch.
