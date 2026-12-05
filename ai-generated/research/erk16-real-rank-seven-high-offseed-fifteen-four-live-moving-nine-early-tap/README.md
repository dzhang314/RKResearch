# Nine late seeds force a nonzero read from the first proper site before the last silent support

Use the [original real rank-one fourth-surplus fifteen-seed chart](../erk16-real-rank-seven-high-offseed-fifteen-mixed-divided-one-live-rank-one-fourth/README.md): strict explicit order 16, width 26, \(f_8=10\), zero first reflected seed, actual \(\dim L_6=7\), and mixed localized or divided \(\mathbf h\in L_4\). There are four original living offseed sites, a literal outside silent origin, and a genuinely moving right-Radau hull. The silent supported sites \(t_1<t\) and the living supported site \(p>t\) have the same clock \(x\). Suppose there are exactly nine original seed sites after \(t\), and \(p\) is last proper in physical order. Write \(i_a,i_b\) for the first and second proper living sites, at clocks \(a,b\). Then:
1. \(t_1<i_a<t<i_b<p\), and some original seed strictly between \(i_a\) and \(t\) reads column \(i_a\) nontrivially.
2. There are at least three nonzero numerical seed clocks before \(i_a\), and at least six original seed sites after \(i_b\). In the mixed localized case its unique seeded support \(s\) is after \(i_b\) and reads it nontrivially.

The proof gives a full-degree finite parameter reduction and a stronger exact exclusion for the case of **zero** \(i_a\)-tap on all six early seed rows, which includes \(t<i_a\). It does not exclude the nonzero-tap chronology, the exact nine-late chart as a whole, or any other origin or living count.

## 1. Three genuine measurements in the zero-tap chart

Use the [original rank and profile identities](../erk16-real-rank-seven-high-offseed-fifteen-four-live-silent-origin-seven-late-excluded/README.md#2-the-original-terminal-axis-determines-the-full-moving-trace-through-grade-ten). In particular
\[
 G_\eta=K_8+\eta K_7=(X-a)(X-b)(X-x)J
\]
with \(J\) the monic quintic fifth trace and \(K_j\) monic orthogonal for \(1-X\) on \([0,1]\). The proper living and \(J\)-roots are the eight simple roots of \(G_\eta\), and \(K_7\) is nonzero at them. The exact original pure seed traces in grades seven, eight and nine are \(J\mathbb R[X]_{\le2}, J\mathbb R[X]_{\le3}\oplus\mathbb R K_7, J\mathbb R[X]_{\le4}\oplus K_7\mathbb R[X]_{\le1}\), respectively. In grades eight and nine the \(K_7\)-polynomial times \(K_7(c_i)\) gives the actual original pure value at the three proper living sites, by the original terminal-axis lift and its first mark. The actual marked \(J\)-part and the common seed-zero kernel vanish at those receivers. Grade seven is quiet at every living offseed site.

Let \(\mathbf u\in F_5\) be a genuine seed lift of \(J\) and let \(\mathbf v=J(\mathbf c)-\mathbf u\), zero at all original physical seeds. Put \(I_j(s)=\int_0^s X^jJ\). There are exactly six original early seed rows strictly before the offseed site \(t\), with pairwise distinct clocks; let \(D\) be their monic hull. The [earlier chronology](../erk16-real-rank-seven-high-offseed-fifteen-four-live-moving-order-and-late-seeds/README.md) gives \(t<i_b\). Assume in this section that the actual \(i_a\)-column tap is zero at each of the six early seeds. This is automatic if \(t<i_a\) and also holds if \(i_a<t\) but all early seed rows precede \(i_a\).

Use the original forward primitives and errors for the three marked inputs
\[
   C\mathbf v,\qquad C(C-xI)\mathbf v,\qquad C(C-aI)(C-xI)\mathbf v .
\]
Their scalar primitives are \(I_1,\ V_1=I_2-xI_1,\ V_2=I_3-(a+x)I_2+axI_1\). Their full original errors belong to \(F_7,F_8,F_9\), respectively: the actual scalar inputs have degrees six, seven and eight, and the three advances of the genuine marked pure lift have the corresponding same output grades. At \(i_a\) the second and third reads are zero. The literal zero and both silent support inputs at \(x\) are masked, the original four outside silent axes have quiet original advances in \(F_6\), and there is no earlier living contributor to the first proper site. At \(i_b\) the third read is also zero, because its only earlier proper living contributor \(i_a\) is masked, and \(p\) is physically later. Thus the actual \(K_7\)-fit coefficients of the second and third errors are
\[
 \alpha=-V_1(a)/K_7(a),\qquad R(a)=-V_2(a)/K_7(a),\quad R(b)=-V_2(b)/K_7(b),\quad \deg R\le1 .
\]

On the six early seed rows the first read has only the outside silent-axis aggregate and possibly \(t_1\) as donors: the literal zero is masked, \(i_a\) has zero taps by hypothesis, and \(i_b,p,t\) are later. The aggregate has one true \(F_6\) trace in \(J\mathbb R[X]_{\le1}\). The \(t_1\) tap equals \((A\mathbf g)_i/g_{t_1}\) on these rows because \(t\) is later, where \(\mathbf g\) is the actual supported silent \(\mathbf h\)-null vector of the true \(K_6\). Thus the \(t_1\) contribution is a single \(J\mathbb R[X]_{\le2}\) trace. The other two reads already mask \(t_1\). Numerical coincidences with offseed clocks cannot add a physical seed input since \(\mathbf v\) is zero at every physical seed. Comparison of the actual global fits of degrees at most seven, eight and nine with these early read polynomials yields, in \(\mathbb R[X]/(J)\),
\[
  r_0=I_1=Dq_0,\qquad
  r_1=V_1+\alpha K_7=Dq_1,\qquad
  r_2=V_2+R K_7=Dq_2,\qquad
         \deg q_0\le1,\quad \deg q_1\le2,\quad \deg q_2\le3.
\tag{1}
\]
Here \(q_0\ne0\), because \(J\mid I_1\) would give five double roots of the degree-seven \(I_1\) by \(I_1'=XJ\). Therefore the five-column determinant for \(r_1q_0-r_0q_1=0\) vanishes, and the ten-by-nine coefficient matrix
\[
            r_1 q_0-r_0q_1=0,\qquad r_2 q_0-r_0q_2=0
\tag{2}
\]
has nonzero kernel. These are actual independent conditions for the replay: the first is used only as a finite parameter filter, the second uses the separately paid grade-nine read at \(i_b\). Neither divides by \(r_0\) modulo \(J\).

## 2. An orientation-sensitive norm has full degree 2184

For fixed \(J\) and an ordered pair \((a,x)\) among the three remaining roots, the first determinant in (1) is equivalent to the determinant of the five remainders
\[
     S,\ XS,\ I_1,\ XI_1,\ X^2 I_1 \pmod J,\qquad
     S=K_7(a)I_2+\big(x I_1(a)-I_2(a)\big)K_7 .
\]
Indeed \(K_7(a)r_1=S-xK_7(a)I_1\), and the change by \(I_1,XI_1\) is absorbed by other columns. No \(a\) or \(x\) is divided out. Take the product over the 56 choices of \(J\) and six ordered pairs for each. It is symmetric in all eight roots and is polynomial in \(\eta\) over the localization at 4001, since remainders are by a monic polynomial and all integral denominators are units. These polynomial formulas apply also at repeated roots.

As complex \(|\eta|\) tends to infinity, seven roots stay bounded near the distinct roots of \(K_7\); the eighth is \(z=-\eta+O(1)\) by the monic root sum. At every bounded root \(c\), \(K_7(c)=-K_8(c)/\eta=O(|\eta|^{-1})\). The determinants have the following exact degree upper bound, with the four possibilities disjoint.

* If \(z\in J\), write \(J=(X-z)P_4\). For any input polynomial \(B\), monic division by \(P_4\) takes its remainder modulo \(J\) to \(R_4(B)+Q_4(B)(z)P_4\). The low remainders for \(I_1,XI_1,X^2 I_1\) are \(O(|z|)\), with high coefficients \(O(|z|^3),O(|z|^4),O(|z|^5)\): the inputs have degrees seven through nine and the terms multiplying \(z\) are one \(X\)-degree lower. For \(K_7\) and \(XK_7\) their low remainders are \(O(|\eta|^{-1})\), since \(P_4\mid G_\eta\), with high coefficients \(O(|z|^3),O(|z|^4)\). Here \(a,x\) are bounded, \(K_7(a)=O(|z|^{-1})\), and \(x I_1(a)-I_2(a)=O(|z|)\). Thus \(S,XS\) have low remainders \(O(1)\) and high coefficients \(O(|z|^4),O(|z|^5)\). The determinant expands multilinearly with at most one copy of the common \(P_4\) direction. Its growth is at most \(O(|z|^8)\). There are \(35\cdot6=210\) factors of this kind.
* If \(z=a\), \(J\) is bounded. The remainder of \(K_7\) modulo \(J\) is \(O(|z|^{-1})\) by the same identity, while \(K_7(a)=O(|z|^7)\) and \(x I_1(a)-I_2(a)=O(|z|^8)\). So \(S,XS\) have remainder \(O(|z|^7)\) and the determinant is \(O(|z|^{14})\). There are \(21\cdot2=42\) factors.
* If \(z=x\), \(a\) and \(J\) are bounded and the numerator \(x I_1(a)-I_2(a)\) is \(O(|z|)\), while both the \(K_7\) remainder and \(K_7(a)\) are \(O(|z|^{-1})\). The determinant is \(O(1)\) in each of 42 factors.
* If \(z\) is the unused root \(b\), \(a,x\) and \(J\) are bounded. Both first columns are \(O(|z|^{-1})\), so each of the last 42 determinant factors is \(O(|z|^{-2})\).

The product is thus of degree at most \(210\cdot8+42\cdot14-42\cdot2=2184\). Exact interpolation at 2185 distinct simple moving specializations modulo 4001 reaches degree 2184 and leading residue 801. The norm is squarefree in this residue field; its irreducible parameter degrees are \(4,5,12,14,28,44,383,415,578,701\). This supplies an actual finite reduction, independently of the extra grade-nine test.

## 3. The original grade-nine test excludes every orientation in the finite reduction

For one root of each parameter factor, the exact replay checks that \(G_\eta\) is squarefree, coprime to \(K_7\), and does not vanish at zero or one. Because the parameter norm is simple, there is exactly one vanishing ordered determinant factor at such a parameter in the algebraic closure. Each moving root lifts formally at a simple specialization; two vanishing factors would imply a double zero of the product. The unique set \(J\) is therefore Frobenius-stable, and the ordered \(a,x\) are individually Frobenius-fixed. The remaining root \(b\) is also fixed. It suffices to enumerate ordered distinct triples of roots in the parameter field: the third root determines \(J\) as its five-root complement. The replay verifies exactly one candidate in each of the ten fields.

On those candidates the proper \(K_7\)-values and \(b-a\) are nonzero, so construct the actual residues \(r_0,r_1,r_2\) of Section 1. Gaussian elimination gives rank nine for the ten-by-nine matrix (2) in each field. Thus none of the finitely reduced orientations lifts to the required original grade-nine condition. An original characteristic-zero parameter passing the first determinant is integral at 4001 by the full degree and unit leading coefficient of the symmetric norm. Its eight selected roots are integral by monicity. Reduction at a prime of their number field above 4001 preserves the determinant equations and the checked denominator guards. Every residue field of a root of the same irreducible parameter factor is conjugate to the tested one. This excludes the entire stated zero-\(i_a\)-tap branch, not just a selection of small residue fields.

## 4. Independent consequences for the surviving original chronology

The preceding exclusion forces \(i_a<t<i_b<p\) with a nontrivial \(i_a\)-tap at an original seed strictly between \(i_a\) and \(t\). The [early affine prefix](../erk16-real-rank-seven-high-offseed-fifteen-four-live-silent-origin-seven-late-excluded/README.md#1-the-actual-early-pure-flag-and-the-first-supported-silent-site) excludes a proper nonzero living receiver before \(t_1\), so \(t_1<i_a\). At \(i_a\), before \(t\), the \(t_1\) tap is zero by actual \(A\mathbf g\) quietness. The only possible nonzero-clock donors into this first proper site are earlier original seeds, because the four outside silent-axis advances are quiet and the literal origin has clock zero. Every monomial scalar primitive with input degree one through six is exact here by \(F_7\) quietness. Thus the ordinary row represents \(\int_0^a XQ(X)\,dX\) on \(\deg Q\le5\) using those earlier nonzero seed nodes. If there were at most two, test the square of their hull, of degree at most four. Its integral for the weight \(X\) is positive after scaling \(X=aY\), yielding a factor \(a^2\) also for negative \(a\). This proves at least three earlier nonzero seed clocks.

The original \(I_1(a)=0\), from the same causal situation with the true seed-zero input \(C\mathbf v\): all seed entries are zero and the other earlier donors have zero reads. The [degree-210 left/right norm gcd](../erk16-real-rank-seven-high-offseed-fifteen-four-live-moving-order-and-late-seeds/README.md#2-exact-replay-of-the-independent-forward-and-reflected-conditions) then guarantees that \(R_b=\int_b^1(1-X)J\ne0\). At the outside column \(i_b\), the true degree-six reflected law after removing the genuine signed seed fit in \(D_5\) has no signed defect (it lies in \(P\) and this is outside). Its only later living nonunit output is \(p\), so
\[
                     b_{i_b}R_b=b_p(1-x)J(x)a_{p,i_b},
\]
forcing \(a_{p,i_b}\ne0\). If at most five original seed sites followed \(i_b\), the five actual reverse rows \(NC^k\mathbf d\in L_{k+2}\subseteq P\), \(0\le k\le4\), vanish at its outside column. Vandermonde on those distinct original later seed clocks then makes all later seed taps into that column zero. The true row \(N\mathbf h\in L_5\subseteq P\) at this outside index would have only the later supported offseed input \(h_p a_{p,i_b}\), hence force it zero, contradiction. Finally in the mixed localized case its only seeded support \(s\) has \(h_s\ne0\) and shares clock \(x\). The same \(N\mathbf h\) identity reads \(h_p a_{p,i_b}+h_s a_{s,i_b}=0\), so \(a_{s,i_b}\ne0\) and \(s>i_b\) by strictness. These additional restrictions are necessary, not an exclusion of the remaining nonzero-tap placement.
