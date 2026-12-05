# Fifteen-live three-mask allocation: invariant extra core and noninvariant triple excluded

**Scoped theorem.** Consider the original real ordinary width-20 order-fourteen lower triangular \(C(2)\) tableau, \(b_s\ne0,c_s\ne1,(e_6,e_7,e_{11})=(13,15,19)\), with fifteen distinct dirty \(d\)-labels, three literal joint-zero ghosts \(K\), no weighted cleans, and seventeen actual dirty rows. This is the last allocation of the [fifteen-live census](../dirk14-width-twenty-nonterminal-c2-fifteen-live-census/README.md) after its four- and five-mask cases were excluded. Let \(U\) be the maximal clock-invariant part of \(F_6\). We prove \(U=K\), and that its seventeen dirties must be distributed as **two pairs and thirteen singleton labels**, not a triple and fourteen singletons. The remaining noninvariant two-pair case is not excluded here.

## 1. The extra invariant vector is local

The census pays \(F_5=K+\mathbb Rw\), \(f_4=2,f_5=4\), and the actual escaping fifth product \(d\odot w\in M_7\setminus d\mathcal P_5\); the literal first row is dirty at zero. Also \(f_6=6,f_7=7\), and the general clock-invariant dimension bound of that census is \(\dim U\le4\). Since \(K\subset F_5\), either \(U=K\) or \(U\) has rank four. Assume the latter.

The extra invariant direction may be chosen supported on a single repeated label: clock localization of \(U\) decomposes it into its actual same-clock components, and the actual \(d\)-annihilation on \(F_6\) kills any singleton dirty coordinate in a localized vector, after clearing the literal mask entries. As \(\dim(U/K)=1\), there is one extra nonzero vector \(u\) supported only on actual dirties at one repeated label, with \(U=K+\mathbb R u\). The actual \(b\odot u\in M_6=d\mathcal P_4\) has that same local support; a representing polynomial must vanish at the other fourteen dirty labels, so \(b\odot u=0\) pointwise. Thus all its supporting physical rows have ordinary weight zero. Also
\[
                         \langle d,u\rangle=\langle d\odot w,u\rangle=0
\]
by the genuine \(F_6\) annihilator and escaping fifth product. In particular \(u\) has support of size at least two. All dirty multiplicities are two pairs or one triple, so its possible support sizes are two or three.

The one-exit symmetric clock compression on the dimension-two complement of \(U\) in \(F_6\) gives
\[
                  F_6=U+h\mathcal P_1,\qquad F_7=U+h\mathcal P_2 ,
\tag{1}
\]
as in the dimension-two compression of the [sixteen-live invariant-pair proof](../dirk14-width-twenty-nonterminal-c2-sixteen-live-invariant-pair/README.md). Here \(h\) is cleared on the literal masks, and its first two clock powers modulo \(U\) are independent. In particular \(h\) and \(Ch\) cannot both be supported at just one clock.

## 2. A three-coordinate invariant support is impossible

If \(u\) has support three, this is the actual dirty triple at label \(\sigma\); all three ordinary weights there vanish. Since every genuine pure vector vanishes at the literal first origin, that actual first row cannot be a support row of \(u\), hence is a singleton dirty at zero (\(\sigma\ne0\)).

Use the pooled scalar label hull \(V\) of the fifteen dirty labels and \(\mu_\xi=1/V'(\xi)\). The actual \(d\)-moments vanish through degree eleven, and the actual \(d\odot h\) moments through degree six by \(h,Ch\in F_6\) and \(d\perp E_{11}\). Hence their pooled vectors have the forms
\[
             [d]_\xi=\mu_\xi D(\xi),\qquad [d\odot h]_\xi=\mu_\xi H(\xi),
                    \qquad\deg D\le2,\quad\deg H\le7 .
\]
This is just the fifteen-label barycentric moment nullspace: moments through degree thirteen vanish for \(\mu\). At every singleton dirty \(D\) is nonzero, and its genuine \(h=H/D\) there. The polynomial \(H\) cannot be identically zero: then \(h\), cleared on masks, would be supported only on the triple, giving \(Ch=\sigma h\) in contradiction to (1). At the singleton literal origin, \(h=0,\ D(0)\ne0\), so \(H(0)=0\).

The actual vector \(H(\mathbf c)-D(C)h\) is supported only on the triple and literal ghosts. All their ordinary weights are zero. For any scalar \(p\) of degree at most six, \(D(C)h\in F_7\) by (1), and the actual scalar/pure product through grade thirteen has zero ordinary pairing. Consequently
\[
 \int_0^1 H(x)p(x)\,dx=b^{\mathsf T}(H(\mathbf c)p(\mathbf c))=0
\]
by ordinary degree-thirteen quadrature. Thus \(H\) is a nonzero multiple of shifted \(L_7\) by positive Gram, which has nonzero value at zero. This contradicts \(H(0)=0\). No division at the possibly zero triple pool was performed.

## 3. Two-coordinate supports: shear or genuine scalar-base projection

Suppose \(u\) has precisely two nonzero entries at actual dirty rows \(i<j\) of a repeated label. Both ordinary weights are zero. The two local annihilations of §1 give \(w_i=w_j\) (subtract \(w_j\langle d,u\rangle\), and \(d_i u_i\ne0\)). As \(F_5=K+\mathbb Rw\) and the clocks agree, every actual \(E_5\) vector agrees on those two rows.

If \(d_i+d_j\ne0\), the [causal same-clock shear](../dirk14-degree-six-causal-same-clock-shear/README.md) is paid with parameter \(d_i/(d_i+d_j)\), whose invertibility follows from \(d_j\ne0\). It produces \(d'_i=0,d'_j=d_i+d_j\), preserves both ordinary weights zero, exact order through fourteen, \(C(2)\), and all original ranks and terminal marks. In the two-pair case the other repeated pair is unchanged; in the triple case the third original dirty is unchanged and the modified triple becomes a pair. In either case the new chart has four literal ghosts, sixteen physical dirties at fifteen distinct dirty labels (none lost because the merged sum is nonzero), and no weighted cleans. The [complete fifteen-live four-mask dirty-pair exclusion](../dirk14-fifteen-live-clock-one-dirty-pair-complete/README.md) applies to this genuine transformed tableau. Thus this possibility is impossible.

Suppose instead \(d_i+d_j=0\). The actual \(u\) is a multiple of the pair indicator, since \(d_i u_i+d_j u_j=0\); normalize it to that indicator. The two actual head values \(h_i,h_j\) differ: if equal, all \(E_7=\mathcal P_7(\mathbf c)+U+h\mathcal P_2\) values on those two rows would agree (the local \(U\) values are constant there). Their coordinate difference would belong to \(M_6=d\mathcal P_4\), impossible because of its support and the other fourteen dirty labels. Modulo \(U\), the actual \(w\in F_5\), \(Cw\in F_6\) give a constant multiple of \(h\), because \(C^2h\) is a new independent direction by (1). But \(w_i=w_j\) and \(U\) is constant on those rows, so the constant multiple is zero. Thus \(w\in U\) and \(F_5=U\) by the ranks.

Perform a causal linear reduction along \(U\), deleting the three literal masks and the earlier pair row \(i\), and replacing the retained pair row \(j\) by its difference from row \(i\) (subtract the input at \(i\) times the actual pair indicator before deletion). Write \(\pi\) for reduction, \(E\) for zero reinsertion, \(Q=I-E\pi\) for projection onto \(U\). They commute with the actual clocks in the respective spaces; \(T=\pi A E\) is lower triangular in retained order because the sole difference uses an earlier row. Put \(g=\pi h\), \(\beta=\pi\mathbf1\). Then \(\beta\) is one on every retained ordinary coordinate except the single residual at row \(j\), where it is zero, and \(g_j=h_j-h_i\ne0\). The literal first origin cannot be one of the pair-indicator's support rows, since pure vectors are zero there; it is retained with \(\beta=1,g=0\) and literal zero row. If the original multiplicities were two pairs, the other pair remains base-live (both \(\beta=1\)); its two heads differ because \(U\) is zero there and otherwise their coordinate difference lies in \(M_6\) as above. If they were a triple, its third member is base-live at the same clock as the residual, which is allowed below. Thus there are at least five distinct nonzero base-live labels.

Because \(Q\) takes values in the genuine \(U=F_5\), the projected scalar primitive errors obey
\[
 T(\beta p)-\beta Jp\in g\mathcal P_1\ (\deg p\le5),\qquad
 T(\beta p)-\beta Jp\in g\mathcal P_2\ (\deg p\le6),\qquad Tg,T(Cg)\in g\mathcal P_2.
\tag{2}
\]
In fact the scalar omitted correction is \(\pi A Qp(\mathbf c)\in\pi F_6\) since \(U=F_5\); the genuine scalar errors are \(F_6,F_7\), respectively. For the two marked laws use \(h,Ch\in F_6\) and the same \(U\)-correction. We have not asserted RK order for the projected array. We next prove (2) impossible with its precise scalar-base pattern.

## 4. Full affine two-head bands cannot have one zero-base residual and repeated labels

Consider the projected array of §3. The sole zero-base residual may share a label with a base-live row. At a repeated base-live label the head values differ; that case can also be present in the theorem, provided its stated head inequality holds.

Write \(V_j\) for the hull of the first \(j\) distinct nonzero base-live labels. The detector family \(\beta X V_3 p,\deg p\le1\), has all numerical inputs and images zero through the entire prefix before the fourth base-live proper debut, regardless of the physical copies/residual there. Its primitive map on the first three proper labels has rank two by the four-double-root argument in degree at most six. If a base-live repeat had completed there, the equal primitive values and unequal heads would force all affine multipliers in (2) to vanish at that clock. Likewise if the zero-base residual occurred there, its zero scalar primitive and nonzero head would force that same root condition. Either would reduce the rank to at most one, contradiction. Thus this entire earlier prefix is just literal origin and the first three distinct proper rows. Their heads are live by induction: a head-zero proper row has zero \(Tg,T(Cg)\) values, killing its at most two previous proper taps by their nonzero distinct heads, and the scalar \(X,X^2\) primitive diagonal values disagree.

For scalar degree at most five the numerical commutator of \(\beta p\) lies in \(g\mathcal P_2\) by (2). Use \(p=XV_3,XV_4\), which vanish on their full causal prefixes including any interposed residual and copies. Three live witness values force both commutators identically zero, so the fourth and fifth distinct proper base-live rows are explicit. At fourth the scalar probes \(XV_3,X^2V_3,X^3V_3\) have zero numerical image on the first four proper rows and yield affine, affine and quadratic multipliers by (2). The [constant-pivot arithmetic, §1](../dirk14-width-twenty-marked-c2-fifteen-live-rank-four-exclusion/README.md#1-the-first-four-scalar-primitives-force-an-affine-constant-branch) gives its normalized first-three cubic
\[
 V=X^3-X^2+tX-\frac{t^2}{9(1-2t)},\quad d_4=\frac{t}{12t-3},\quad
 F_0=L(V),\quad LX^j=X^j/(j+2).
\]
It pays \(t,2t-1,3t-1,4t-1,10t-3,16t-5\ne0\), and \(W_4=X^2F_0-XV_4/5\), \(V_4=(X-d_4)V\), has degree at most four and matches the first-four actual base-live heads and literal origin (including a possible zero fourth head).

Let \(D_{\rm early}\) be the set of numerical labels of completed base-live repeats strictly before the fifth proper base-live debut, together with the residual's label if the residual occurs strictly before that fifth. Set \(r=|D_{\rm early}|\). Consider \((P,q)\) with \(P\in X\mathcal P_5,\ q\in\mathcal P_1\), requiring \(q|_{D_{\rm early}}=0\) and \(P\) to equal \(gq\) at the first four proper witness rows. Their space has dimension at least \(6+\max(0,2-r)-4\), and projection to \(P\) is injective (if \(P=0\), its first three nonzero-head matches kill the affine \(q\)). Their actual numerical input \(\beta P-gq\) vanishes throughout the strict fifth prefix: at any repeat label \(q=0\) and the matched \(P=0\); at a base-live origin copy \(P=0,q=0\); at residual \(\beta=0,q=0\). Its image is zero also at the explicit fifth. The scalar primitive \(\beta JP\) on this prefix equals \(g\) times a quadratic by (2); at every label in \(D_{\rm early}\) the quadratic multiplier must vanish, by unequal base-live heads at identical primitive values or by the residual's zero scalar primitive with nonzero head. Hence its rank on the five proper witnesses is at most \(\max(0,3-r)\), strictly smaller than the input dimension. There is a nonzero \(P\) with \(JP\) zero at all five distinct proper labels. Its degree is at most seven and it has a double origin root, so \(JP=\lambda X^2 V_5,\lambda\ne0\). Its derivative is nonzero at every one of the five proper labels, contradicting \(P=0\) at any first-four label in \(D_{\rm early}\). Therefore no completed proper base-live repeat occurs before fifth, and the residual cannot occur there at any of the first four proper labels.

If there remains any extra row before fifth, its label is either an origin repeat or a zero-base residual at some \(\sigma\) not among the first four proper labels. The scalar input \(\beta XV_4\) is zero through the entire strict fifth prefix, and its primitive affine multiplier is
\[
             P_1(X)=\frac{90tX+t-30X}{9(16t-5)}-d_4
\]
by the [optional residual proof](../dirk14-width-twenty-nonterminal-c2-sixteen-live-invariant-pair/README.md#4-a-rank-four-scalarhead-obstruction-with-an-optional-zero-base-residual), §4. It is nonconstant by the paid guards. Any such extra row requires \(P_1(\sigma)=0\): the residual has zero base, while a copied numeric origin has two equal zero primitive values and unequal heads. Thus all such extra labels coincide at a single \(\sigma\). The adjusted mark \(\beta W_4P_1-gP_1\) vanishes throughout that strict prefix, including the residual because \(P_1(\sigma)=0\), and including the copied origin if present because its clock is the root of \(P_1\). Its actual image is zero through the explicit fifth. The resulting quadratic head multiplier \(P_2\), uniquely determined on the first three proper live heads, must vanish at \(\sigma\) (again either the zero base or the zero primitive at numeric origin). The exact prior arithmetic using \(P_1(\sigma)=0\) gives
\[
 \sigma=\frac{t(22t-7)}{15(3t-1)(4t-1)},\qquad
 P_2(\sigma)=-\frac{t^2(7t-2)^2}{135(3t-1)(4t-1)^2(10t-3)} .
\]
All denominator guards are paid. Consequently \(t=2/7,\sigma=d_4\), impossible because \(\sigma\) is not among the first four proper labels. This argument also covers a residual shared with the **fifth** base-live label, or with the literal origin; neither case was incorrectly excluded by a distinct-label premise.

Hence no extra row occurs through the preceding strict fifth prefix. The scalar \(\beta XV_4\) and the actual mark \(\beta W_4-g\) have zero numerical images through the explicit fifth, giving the exact affine/quadratic primitive comparison of the [constant-pivot proof, §2](../dirk14-width-twenty-marked-c2-fifteen-live-rank-four-exclusion/README.md#2-the-actual-head-mark-forces-the-fifth-to-reuse-the-fourth-clock). It forces the fifth proper clock equal to \(d_4\), contradicting distinctness. Thus (2) is impossible with its actual scalar-base pattern. This closes the zero-sum invariant support-two case, and therefore all \(\dim U=4\) cases.

## 5. The noninvariant triple cannot supply three local coordinate values

We now know \(U=K\). One-exit clock compression on the dimension-three complement gives \(F_6=K+h\mathcal P_2,\ F_7=K+h\mathcal P_3\) (same as the three-dimensional compression of the high-live proof). At a prospective actual dirty triple label \(\sigma\), all \(E_7=\mathcal P_7+F_7\) restrictions to the three physical rows lie in the span of the constant three-vector and the actual restriction of \(h\). That is dimension at most two, so a nonzero local covector on the three rows annihilates all of \(E_7\). Extending by zero on the other actual coordinates yields a nonzero member of \(M_6=d\mathcal P_4\) supported just on that triple. A representing polynomial must vanish on the fourteen other distinct dirty labels, so it is zero. Contradiction. This excludes the noninvariant triple without any projection or sign assumption.

Therefore the only remaining fifteen-live three-ghost allocation has \(U=K\) and precisely two actual dirty pairs at distinct numerical labels. No wider result is claimed here.

## Verification

The new claims use the exact previously verified rank/primitive identities, with their hypotheses paid on the actual physical projection, and one elementary orthogonal-polynomial pairing. No new coefficient calculation or duplicated verifier is required. The shared verifier pins all direct mathematical endpoints. No standalone Lean certificate is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
