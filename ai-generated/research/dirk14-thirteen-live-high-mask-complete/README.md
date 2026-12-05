# Thirteen live DIRK14 labels: all effective four-mask and larger allocations are impossible

**Scoped theorem.** In the original real ordinary order-fourteen lower triangular width-twenty nonterminal \(C(2)\) rank window
\[
          b_s\ne0,\quad c_s\ne1,\qquad(e_6,e_7,e_{11})=(13,15,19),
\]
suppose the true second reflected defect \(d\) has thirteen distinct dirty numerical labels with live pools. Let \(K_*\) be the literal ghost coordinate space excluding the literal first axis if it is itself a ghost. Then \(\dim K_*\le3\) is necessary. Thus the actual literal mask count \(k\) is at most three if the first row is not a ghost, at most four if the first row is a ghost. Smaller effective mask allocations remain open.

## 1. A general noninvariance refund pays every nonfirst mask at grade six

Use the true rank facts in the [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md), [fifteen-live census](../dirk14-width-twenty-nonterminal-c2-fifteen-live-census/README.md), and [fourteen-live high-mask closure](../dirk14-fourteen-live-high-mask-complete/README.md). These earn \(f_6=6,f_7=7\), the direct seventh scalar/pure split, and \(F_7=F_6+CF_6\). Every true pure vector has first value zero at the literal zero row. All \(F_6,F_7\) vanish at every weighted clean. All nonfirst literal ghost axes are in \(F_7\) by the previously proved scalar-profile refund. The maximal invariant rank in \(F_6\) is at most four.

We need the following stronger refund, avoiding any extra count premise: **\(F_7\) cannot be clock-invariant.** If it were, causally eliminate this actual invariant subspace in same-clock echelon order, with reduction \(\pi\), zero reinsertion \(E\), projection \(Q=I-E\pi\) onto \(F_7\), and retained lower triangular operator \(T=\pi A E\). The projection commutes with clocks. Set \(\beta=\pi\mathbf1\); ordinary scalar moments are preserved by the output functional \(b^{\mathsf T}E\), because \(b\) annihilates genuine \(F_7\). The actual degree-at-most-six scalar primitive error \(A p(\mathbf c)-Jp(\mathbf c)\) is in \(F_7\), so the retained primitive error is exactly the omitted correction
\[
                    T(\beta p)-\beta Jp=-\pi A Qp(\mathbf c).
\]
Its range has rank at most one, since \(Q\) takes values in \(F_7\) and \(A F_6\subset F_7\) with \(F_6\) of codimension one in \(F_7\). This is not an order claim for the projected array.

The preserved ordinary moments give at least three distinct nonzero base-live clocks (otherwise the ordinary positive square of the anchored hull of at most two proper labels contradicts scalar quadrature). Let \(a_1,a_2,a_3\) be their first actual debuts. The inputs \(\beta X\prod_j(X-a_j)\mathcal P_2\) vanish throughout the prefix through the third such row, including base-zero rows. Their three primitive evaluations there have rank three: a simultaneous kernel primitive has degree at most seven and a double root at zero and at all three proper labels, so is zero. The nonzero base values only rescale these evaluations. Thus the retained error range has rank at least three, contrary to rank one.

If now \(K_*\not\subset F_6\), since \(K_*\subset F_7\) and \(f_7=f_6+1\), the exterior traces of \(F_6,F_7\) outside \(K_*\) coincide. They are clock-invariant from \(CF_6\subset F_7\). Since \(K_*\) is invariant and lies in \(F_7\), this makes \(F_7\) itself invariant: for any \(v\in F_7\), \(Cv\) has an exterior trace in the common trace and differs from a genuine \(F_7\) representative by \(K_*\). This contradicts the general noninvariance just proved. Therefore \(K_*\subset F_6\), and \(\dim K_*\le4\) by the existing invariant cap. All larger effective mask cases are excluded.

## 2. Four effective masks have the genuine one-cut rank-two head law

Suppose \(\dim K_*=4\). This is either \(k=4\) with first row not a ghost and \(m\le3\) weighted cleans, or \(k=5\) with first row ghost and \(m\le2\) weighted cleans, from \(k+m\le7\). The invariant cap makes \(K_*\) precisely the maximal invariant part of \(F_6\). Thus the one-exit compression with complementary rank two pays
\[
                  F_6=K_*+h\mathcal P_1,\qquad F_7=K_*+h\mathcal P_2 ,
\tag{1}
\]
where the actual \(h\) is cleared on \(K_*\) and has zero value at the literal first row.

We claim \(\dim(F_5\cap K_*)\ge3\). All the stated clean counts give \(F_4\subset K_*\), with \(f_4\ge2\). The true fifth map \(\Gamma:F_5\to M_7/(d\mathcal P_5)\) has target rank one. If a weighted clean exists, \(\Gamma=0\) by the genuine \(C(2)\) clean argument; if the first row is a ghost, \(\Gamma=0\) as well, since otherwise the first axis in \(E_6\) would have zero scalar profile by positive Gram and then violate the literal pure zero. In the possible \(\Gamma\ne0\) zero-clean case the kernel lies in \(K_*\) by the no-clean square gate. If \(f_5=3\), the unit advance from rank-two \(F_4\) forces \(F_4\) noninvariant by the outgoing two-detector cut, giving \(F_5=F_4+CF_4\subset K_*\), contrary to \(\Gamma\ne0\). Thus \(f_5\ge4\) and the kernel has rank at least three.

If \(\Gamma=0\), the familiar fifth clean-supported contrast \(bP_5-dQ_3\) has its silent kernel in \(K_*\). Its visible quotient has rank at most one in all of these allocations. For at most two cleans this is the universal two-clean fifth gate. For the three-clean case the first row is not a ghost: if dirty, a nonzero contrast supported on two cleans would give the complementary quintic of two Gauss roots, nonzero at zero, contradicting the literal pure value. If the first row is a weighted clean origin, two supported Gauss cleans would omit it, contradicting the nonzero complementary quintic at zero times its actual nonzero ordinary weight. Thus every nonzero contrast uses all three slots, giving image rank at most one. If the visible quotient is zero, \(f_5\ge3\) gives the claim. If it is nonzero, the same unit-gain argument just used forbids \(f_5=3\), since \(F_4\subset K_*\) and such a unit gain would keep \(F_5\subset K_*\). Thus the silent kernel again has rank at least three.

In the principal array \(T\) deleting only \(K_*\), the true laws are therefore
\[
 Tp-Jp\in h\mathcal P_2\quad(\deg p\le6),\qquad
 Th,\ T(Ch)\in h\mathcal P_2 .
\tag{2}
\]
These follow by the genuine grade-six mask refund and true advancements. The affine law through degree five on one scalar cut is paid by the three-dimensional subspace of \(F_5\cap K_*\): take its defining covector on \(K_*\), and restrict the scalar polynomial to those for which its actual omitted mask inputs lie in this subspace. This corrects the omitted \(A\)-images within \(F_6\) on the cut, giving the affine error. All these are genuine numerical laws, not RK order of the principal array.

At any numerical clock, local values of \(E_7\) on the retained rows are spanned by a constant and \(h\), by (1). Thus multiplicity at most two, with unequal heads when repeated, is required: otherwise a nonzero locally supported covector belongs to \(M_6=d\mathcal P_4\), impossible by the other twelve distinct dirty labels. This includes a clean/dirty overlap or a dirty zero sharing the first literal ghost's origin. The [generic four-mask repeat gate](../dirk14-four-mask-generic-fifth-repeat-gate/README.md) therefore applies to (2), its paid affine cut, the retained literal first zero row and at least twelve distinct nonzero dirty labels. Its necessary prefix is four nonzero-head proper distinct debuts after the origin, followed by a live explicit fifth, its immediate unequal-head explicit copy, then a distinct sixth, with normalized parameter \(s=-2\).

## 3. Three exceptional labels pay exactly the grade-eight scalar refund

The retained exterior has sixteen physical rows, thirteen distinct dirty labels, and three physical additions to that minimum dirty count. The additions consist of weighted clean rows, additional dirty peers, and the literal first ghost if present. Their three exception labels are pairwise distinct: two extra dirty rows at one clock would make a triple; two weighted cleans cannot share a clock; a weighted clean plus a repeated dirty pair would make a triple; and if the literal first ghost is present, no weighted clean has clock zero, while a dirty pair at zero would also make a triple. A clean or literal first ghost may share a singleton dirty label, which is included. Every repeated proper exterior clock is among these exceptions. Denote the exception labels by \(\sigma,\tau,\rho\).

Let \(V\) be the hull of the thirteen distinct dirty labels and \(\mu_\xi=1/V'(\xi)\). Their actual signed moments through eleven imply \([d]_\xi=\mu_\xi D\) for a constant \(D\ne0\), since the pools are live. The \(d\odot h\) moments through six (using \(h,Ch\in F_6\) and \(d\perp E_{11}\)) imply
\[
                    [dh]_\xi=\mu_\xi H(\xi),\qquad \deg H\le5 .
\]
At every singleton dirty row \(Dh=H\). If \(H=0\), the head cleared on \(K_*\) is supported only on the repeated dirty labels (the cleans and literal first ghost have head zero), at most three distinct clocks. As its first three powers in \(F_7/K_*\) are independent, it would have support on exactly three numerical clocks and \(h\mathcal P_2\) would then be clock-invariant by local interpolation. This would make \(F_7\) invariant by (1), contrary to §1. Thus \(H\ne0\).

The actual \(E_6\) contrast \(H(\mathbf c)-D h-k_0\), with \(k_0\in K_*\) correcting mask entries, is supported at the three exception labels. If its local restriction at one label vanished, multiply it by the hull of the other two exception clocks. The actual result is zero, putting a nonzero scalar polynomial of degree at most seven in \(F_7\), because the multiplied head belongs to \(h\mathcal P_2\) and the masks are genuine pure. Its evaluation is nonzero at thirteen dirty labels by the degree cap, contradicting seventh directness. Consequently the local contrast is nonzero at each exception; in particular \(H\) is nonzero at each individual extra clean or literal first ghost, even if sharing a singleton dirty label.

In the \(E_8\) exterior, both \(\mathcal P_8\) and \(h\mathcal P_3\) are genuine subspaces. A relation \(p+hq=0\) implies \(Dp+Hq=0\) on at least ten singleton dirty labels (thirteen minus at most three repeated labels), hence identically in degree at most eight. As \(D\) is a nonzero constant, write \(p=HL,\ q=-DL\) with \(\deg L\le3\). At a repeated dirty pair, unequal heads give \(p=q=0\) there, hence \(L=0\). At an extra clean or literal ghost with head zero the nonzero \(H\)-value likewise gives \(L=0\) there. These conditions apply also when that individual row shares a singleton dirty label. Conversely the three exception roots suffice. Therefore the relation dimension is one, with \(L\) a multiple of \((X-\sigma)(X-\tau)(X-\rho)\). The exterior span has rank \(9+4-1=12=e_8-4\), and is the entire genuine \(E_8\) exterior.

Subtracting a true grade-eight head component and correcting on \(K_*\) as in the [fourteen-live nonorigin four-mask proof](../dirk14-fourteen-live-four-mask-nonorigin-complete/README.md) gives a scalar pure polynomial of degree at most eight, anchored at zero and orthogonal to \(\mathcal P_5\). These form a two-dimensional plane by positive \(x\,dx\) Gram. One nonzero line, \((X-\sigma)(X-\tau)(X-\rho)H\), is already absorbed into \(h\mathcal P_3\), and vanishes at the proper copied fifth label \(r\) of the generic repeat gate. At any such \(r\ne0\) the evaluation functional on this plane is nonzero, because its spanning polynomials \(XJ_6^{[x]}, XJ_7^{[x]}\) cannot share a proper root by the positive consecutive-orthogonal-polynomial norm argument. Hence we may choose the remaining scalar line \(S_0\) with \(S_0(r)\ne0\), obtaining
\[
                      F_8|_{\rm ext}\subset h\mathcal P_3+\mathbb R S_0(\mathbf c).
\tag{3}
\]

## 4. The true degree-eight two-probe comparison excludes this prefix

We have paid precisely the hypotheses of the [complete zero-eight \(C(2)\) grade-eight comparison](../dirk14-width-twenty-nonterminal-zero-eight-c2-complete/README.md), §§2--3, or its fourteen-live transfer. Neither the exact cross nor its grade-eight refund requires eight scalar labels, two dirty peers at every label, or any particular signed pool values. It uses only the true scalar/marked bands (2), grade-eight containment (3) with nonzero scalar line at the proper copied fifth, genuine mask refund, and the repeat gate's specific \(s=-2\) physical first-six prefix. All have been earned here.

Normalize the occupied fifth to one, with first-four hull \(U\), first-five hull \(V_5=(X-1)U\), and the exact donor interpolant \(W\) of that proof. The actual scalar and marked probes \(f=XV_5,\ M-(C-I)h\), \(M=(X-1)W\), and their clock multiples vanish through both physical fifth peers. The genuine grade-eight discrepancies for the clock multiples have scalar endpoint primitive zero at one. Their two zero values at the unequal-head peers force the cubic head multiplier's value zero there and the remaining scalar coefficient zero in (3). Thus their actual multipliers \(Q_f,Q_M\), along with the lower quadratic \(R_f,R_M\), are exactly the previous guarded remainders. At the distinct sixth \(z\), comparing the actual diagonal-only evaluations of each probe and its clock multiple gives the same undivided cross
\[
          (J^2f)(XR_M-Q_M)-(J^2M)(XR_f-Q_f)
                     =X^3(X-1)^4 U(X)/336 .
\]
It must vanish at \(z\), but \(z\ne0,1\) and \(U(z)\ne0\) by distinctness. Contradiction. This excludes all effective rank-four mask allocations, including any first ghost with two weighted cleans.

Thus only effective mask dimensions at most three can remain in the thirteen-live chart. No unrestricted stage bound is claimed.

## Replay

All arithmetic is a transfer of the pinned exact earlier endpoints; the invariant-\(F_7\) refund and rank/exception arguments are genuine mathematical claims. The replay uses the shared manifest verifier, without copying earlier arithmetic. No new Lean certificate is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
