# Sixteen live DIRK14 labels: exact invariant-pair exclusion/reduction and the singleton rational head

**Scope.** Let the original real ordinary width-20 order-fourteen lower triangular tableau satisfy \(C(2)\), \(b_s\ne0,c_s\ne1,(e_6,e_7,e_{11})=(13,15,19)\). Suppose the actual quadratic adjoint defect \(d\) has precisely sixteen distinct dirty labels and live numerical pools. Grades are rooted order minus one. Write \(K\) for the literal joint-zero axes at \(b_i=d_i=0\); dirty rows have \(d_i\ne0\), weighted clean rows have \(d_i=0,b_i\ne0\).

We prove:

* There are no weighted clean rows. Either four literal ghosts and sixteen singleton dirties occur, or three literal ghosts and seventeen dirties with one repeated pair.
* In the singleton case the first physical row is a dirty origin, \(K\subset F_6\), and
  \[
  F_6=K+h\mathcal P_1(C),\quad F_7=K+h\mathcal P_2(C),\quad
  f_4=2,\quad f_5=3\ {\rm silent}\ \text{or}\ 4\ {\rm moving}.
  \]
  The full literal rank-four fifth mask and the rank-five fifth head are impossible. The exterior head has the exact coprime rational profile below.
* In the repeated case \(F_5=K+\mathbb Rw\) is rank four. If the maximal clock-invariant part of \(F_6\) is larger than \(K\), the repeated-pool-zero branch is impossible, and the repeated-pool-nonzero branch transfers by a genuine same-clock shear to the singleton chart with \(f_5=4\). In particular the new zero-pool exclusion does not presume that all sixteen pools vanish or that the repeated pair has zero individual ordinary weights.

The repeated case with no extra invariant direction and the two remaining singleton fifth ranks are not excluded.

## 1. The literal census and the first dirty origin

Use the original spaces and bands of the [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md). In particular \(D_1=0\), \(f_6=6\), \(M_j=d\mathcal P_{j-2}(C)\) for \(2\le j\le6\), \(d\mathcal P_5(C)\) has codimension one in \(M_7\). The first literal zero row of \(C(2)\) makes \(f_7=7\) and the scalar/pure grade-seven split direct. The original nonzero cubic defect gives \(f_4\ge2\), and \(F_3\subset K\).

Let \(k=\dim K\), \(m\) the number of weighted clean rows. We have \(k+m\le4\) and \(k\ge1\); the quartic gate therefore gives \(F_4\subset K\). If \(k=2\), equality \(F_4=K\) invariant forces \(f_5\ge4\) by the genuine outgoing two-detector cut, whereas the at-most-two-clean fifth bound gives \(f_5\le k+1=3\). Thus \(k\ge3\).

Define the actual fifth map \(\Gamma(f)=[d\odot f]\) into \(M_7/(d\mathcal P_5)\). A weighted clean row cannot coexist with \(\Gamma\ne0\): then \(M_7\) would be supported only on dirties, putting the clean axis in \(E_6\). Decompose it into a scalar polynomial of degree at most six and a pure \(F_6\) vector. Multiplying by \(C-c_i I\) gives its scalar polynomial times \(X-c_i\) in \(F_7\), so the direct seventh scalar/pure split forces the scalar polynomial zero. The axis would be pure despite its nonzero ordinary weight. This is the direct-split case of the [third-clean argument](../dirk14-width-twenty-nonterminal-live-three-clean-exclusion/README.md#1-an-escaping-fifth-signed-product-cannot-coexist-with-two-distinct-clean-labels).

If \(k=3\) and \(\Gamma=0\), then at most one clean label occurs, so the genuine kernel square gate gives \(F_5\subset K\), hence \(F_5=K\) of rank three. This is impossible by the two-debut primitive rank: use \(p=X(X-a)(X-t)\mathcal P_1\) with the first two distinct nonzero exterior labels, whose inputs vanish on their exterior prefixes. Their actual \(A\)-outputs on those witnesses are their two independent primitive evaluations since \(F_5=K\). But \(AF_4\subset F_5\) and \(f_4=2\) make the actual exterior map out of \(K\) have rank at most one. The primitive rank is two by double roots at \(0,a,t\) in degree at most five.

Therefore \(k=3\) implies \(\Gamma\ne0,m=0\). The count leaves one repeated dirty pair. If \(f_4=3\), \(F_4=K\) invariant would force \(f_5\ge5>k+1\). If \(f_5=3\), its unit clock gain from the noninvariant rank-two \(F_4\) would give \(F_5=F_4+CF_4\subset K\), also contrary to \(\Gamma\ne0\). Hence \(f_4=2,f_5=4,F_5=K+\mathbb Rw\), with \(\ker\Gamma=K\). Also \(M_7=d\mathcal P_5+\mathbb R(d\odot w)\). In particular the first row cannot be a literal ghost.

The alternative \(k=4\) has \(m=0\) and sixteen singleton dirties. We must separately check the first row, since a joint-zero first axis is not automatically pure when \(C(2)\) holds. If it were a literal ghost and \(\Gamma\ne0\), the dirties-only support of \(M_7\) would put that first axis in \(E_6\). Its scalar degree-at-most-six profile is zero by pairing with ordinary scalar polynomials through degree six and the positive Gram (the axis has \(b\)-weight zero). It would be pure, impossible at the literal zero first row. If instead \(\Gamma=0\), the no-clean square gate puts \(F_5\) inside the three-dimensional \(K_0\) of literal ghosts other than the first, since every pure vector is zero at the first. Thus \(F_5=K_0\), \(f_4=2\). The same two-debut primitive rank contradicts the rank-one limit now for \(A|_{K_0}\): choose inputs \(X(X-a)(X-t)\mathcal P_1\), also zero at the omitted first origin. This eliminates the first-ghost possibility as well. Therefore in the singleton chart the actual first row is dirty.

## 2. The singleton refund is complete at grade six

Every literal ghost axis belongs to \(E_7=\operatorname{Ann}(d\mathcal P_4)\). Its scalar profile is orthogonal to \(\mathcal P_6\), hence is a multiple of \(L_7\) by the positive scalar Gram. Since the first row is dirty at zero and all \(F_7\) vanish there, that profile has value zero at origin, so the multiple is zero. Thus \(K\subset F_7\).

If \(K\not\subset F_6\), then \(F_6\cap K\) has rank three, by \(F_6\subset F_7\) of codimension one. The exterior traces of \(F_6,F_7\) would both have dimension three and coincide. Since \(CF_6\subset F_7\), this trace would be clock-invariant. But at singleton distinct dirty labels, localization of a nonzero invariant trace gives an exterior coordinate axis, impossible since every \(F_6\) vector is annihilated by the actual \(d\), which is nonzero at every exterior row. Thus \(K\subset F_6\).

The same localization shows the maximal invariant part of \(F_6\) is exactly \(K\). With one clock exit into \(F_7\), symmetric compression on its two-dimensional complement gives
\[
                 F_6=K+h\mathcal P_1(C),\qquad F_7=K+h\mathcal P_2(C).
\tag{1}
\]
This is the one-exit compression of §2 of the [high-live profile](../dirk14-width-twenty-nonterminal-c2-high-live-and-pair-prefix/README.md) in dimension two. Clear \(h\) on the actual \(K\).

If \(\Gamma\ne0,f_5=5\), the no-clean kernel gate makes \(F_5=K+\mathbb Rw\), where \(w\) is a genuine fifth head that can be cleared on the actual \(K\) at grade five. Its exterior values are proportional to \(h\): initially \(w=hR_1\) there, but \(Cw\in F_6\) and the independent next power \(C^2h\) in \(F_7\) force the linear coefficient zero. These are precisely the hypotheses of the [refunded five-knot obstruction](../../lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md), with actual literal masks in \(F_5\) and at least five distinct nonzero exterior clocks. Hence \(f_5=5\) is impossible. If \(\Gamma\ne0,f_5=3\), the unit advance from \(F_4\) is noninvariant and gives \(F_5\subset K\), impossible; if \(f_4=3,f_5=4\) the same unit advance would do so. Therefore the moving alternative is \(f_4=2,f_5=4\).

If \(\Gamma=0\), then \(F_5\subset K\). The rank-four option \(F_5=K\) is excluded by the scalar/head argument of §4 below, without a residual base-zero coordinate. Hence the silent option is \(f_5=3,f_4=2\). In this option the exact early-mask proof in §4 of the [high-live/pair-prefix packet](../dirk14-width-twenty-nonterminal-c2-high-live-and-pair-prefix/README.md) applies unchanged: it uses \(F_4\subset K\), rank two, silent \(F_5\subset K\) of rank three and two-debut primitive ranks, not pair multiplicity. All four ghosts precede the second distinct proper exterior clock, and at least three precede the first.

## 3. Singleton rational profiles

For either remaining singleton rank, let \(V\) be the degree-sixteen hull of the dirty labels, and \(\mu_i=1/V'(c_i)\). Barycentric moments vanish through degree fourteen, and equal the leading coefficient at degree fifteen. The actual \(d\) annihilates scalar moments through eleven; \(d\odot h\) annihilates through six because \(h,Ch\in F_6\) and \(d\) annihilates \(E_{11}\). Thus
\[
          d_i=\mu_iD(c_i),\quad d_i h_i=\mu_iH(c_i),
                       \quad\deg D\le3,\quad\deg H\le8 .
\tag{2}
\]
The actual denominator is nonzero at every dirty label.

Reduce \(H/D=H_0/D_0\) and put \(r=\max(\deg H_0,5+\deg D_0)\le8\). If \(r\le7\), \(H_0(\mathbf c)=hD_0(C)\) off \(K\) would give a scalar degree-at-most-seven vector in \(F_7\) after correcting literal \(K\), impossible by directness. Thus \(r=8\). For \(j=7,\ldots,11\) it follows that \(D_0\mathcal P_j+H_0\mathcal P_{j-5}\) equals all of \(\mathcal P_{j+3}\): the intersection is \(D_0H_0\mathcal P_{j-8}\) by coprimality (zero at \(j=7\)), giving rank \(j+4\). Evaluation is injective at sixteen distinct labels (degree at most fourteen) and matches exactly the exterior rank \(e_j-4=j+4\). Clock advances provide both summands in the actual exterior \(E_j\). Therefore the actual exterior \(E_j\) is \(\mathcal P_{j+3}(\mathbf c)/D_0(\mathbf c)\).

Now write \(D=D_0B\); annihilation of the full \(E_{11}\) by \(d\) yields \(\sum_i\mu_i B(c_i)p(c_i)=0\) for all \(\deg p\le14\). If \(B\) nonconstant, use \(p=X^{15-\deg B}\) to contradict the nonzero barycentric leading coefficient. Thus
\[
                \gcd(H,D)=1,\qquad
                E_j|_{\rm ext}=\mathcal P_{j+3}(\mathbf c)/D(\mathbf c)
                             \quad(7\le j\le11).
\tag{3}
\]

The true \(b\odot h,b\odot Ch\in M_6=d\mathcal P_4\) yield \(b\odot h=dQ(C)\) with \(\deg Q\le3\) by comparison on all sixteen labels. Consequently \(b_iH(c_i)=\mu_i D(c_i)^2Q(c_i)\). Since the literal origin is dirty, \(H(0)=0,\ D(0)\ne0\). Scalar quadrature on \(H p\), \(\deg p\le5\), gives
\[
                  \int_0^1H(x)p(x)\,dx
                            =\sum_i\mu_iD(c_i)^2Q(c_i)p(c_i)=0
\]
by the degree-fourteen barycentric bound. The positive \(x\)-weighted square test with \(H/x\) excludes degrees at most six. Thus \(H\) is an anchored degree-seven or degree-eight orthogonal mesh, as in the seventeen-live packet. Degree seven requires \(\deg D=3\) by \(r=8\), and \(\deg Q=3\): otherwise exact quadrature on \(H^2/X\) (degree thirteen) yields a positive integral equal to the barycentric moment of \(D^2Q(H/X)\) of degree at most fourteen, impossible.

For the moving fifth rank, the actual grade-five head has exterior values proportional to \(h\), since its clock multiple lies in \(F_6\) and \(C^2h\) adds an independent direction. Squaring this actual grade-five vector and using \(d\in M_2\) gives \(\sum_i\mu_i c_i^k H(c_i)^2/D(c_i)=0\) for \(k=0,1\). Thus the interpolant \(G\) of those rational values has degree at most thirteen. Comparing all sixteen roots, with degree at most sixteen, gives
\[
                             H^2-DG=\kappa V.
\tag{4}
\]
Here \(\kappa\ne0\): otherwise \(D\mid H^2\) contradicts coprimality for nonconstant \(D\), and constant \(D\) requires \(\deg H=8\), whereas \(\deg G\le13\). No identity (4) is claimed in the silent grade-six-only head case.

## 4. A rank-four scalar/head obstruction with an optional zero-base residual

We first prove the following exact array fact. Let \(T\) be a real lower triangular array with a scalar base vector \(\beta\) which equals one on a set of distinct numerical *base-live* labels and equals zero on at most one other coordinate at a distinct label \(\sigma\). The first physical row is a zero row at a base-live origin. Suppose a head \(\mathbf h\) vanishes there and is nonzero at the optional zero-base coordinate, and at least five distinct nonzero base-live labels exist. Assume the true array laws
\[
 \begin{array}{ll}
 T(\beta p)-\beta Jp\in\mathbf h\mathcal P_1,&\deg p\le5,\\
 T(\beta p)-\beta Jp\in\mathbf h\mathcal P_2,&\deg p\le6,\\
 T\mathbf h,\ T(C\mathbf h)\in\mathbf h\mathcal P_2 .
 \end{array}
\tag{5}
\]
Here scalar polynomial expressions denote actual clock evaluations. We show these laws are impossible. No RK order for \(T\) itself is assumed.

Let \(a,b,c\) be the first three distinct nonzero base-live labels and \(V_3=(X-a)(X-b)(X-c)\). The input family \(\beta X V_3\mathcal P_1\) is zero strictly before the fourth proper base-live debut, also at any zero-base residual there. Its primitive evaluations at \(a,b,c\) have rank two by four distinct double roots at \(0,a,b,c\) in degree at most six. If the optional zero-base coordinate occurred in that prefix, (5) would force every affine head error multiplier to vanish at \(\sigma\) since its head is nonzero and both its scalar input and primitive outputs there are zero. This would cut that rank to one. Thus there is no residual before the fourth.

The first three proper heads are nonzero: if the first vanishes, its scalar laws at powers \(X,X^2\) require its isolated diagonal simultaneously \(a/2,a/3\). If the second vanishes, \(T\mathbf h=0\) at that row kills the one earlier proper tap, giving the same contradiction. If the third vanishes, \(T\mathbf h,T(C\mathbf h)=0\) there kill the two earlier proper taps by distinctness and nonzero heads. The origin head is zero and no residual intervenes.

By expanding (5), \((CT-TC-T^2)(\beta p)\in\mathbf h\mathcal P_2\) for \(\deg p\le5\), using \(XJ-JX=J^2\). For \(p=XV_3\) the commutator vanishes at the first three proper witnesses, forcing the entire quadratic multiplier zero. Its literal fourth pivot has value minus the square of the diagonal times the nonzero input there. Thus the fourth proper debut \(d_*\) is explicit. For \(p=XV_4\), \(V_4=(X-d_*)V_3\), the same argument gives explicit fifth debut \(e\), even if the residual occurs between the fourth and fifth (its base is zero, so it does not create an earlier nonzero input).

On the first four proper rows the primitive inputs \(XV_3,X^2V_3,X^3V_3\) have zero numerical \(T\)-outputs: there are no interposed residuals before the fourth, and that diagonal is zero. Their respective multipliers are affine, affine, quadratic by (5). These are exactly the hypotheses of the [constant-pivot arithmetic](../dirk14-width-twenty-marked-c2-fifteen-live-rank-four-exclusion/README.md#1-the-first-four-scalar-primitives-force-an-affine-constant-branch); that arithmetic requires only the actual first-three nonzero heads, fourth proper distinct debut and scalar primitive values. Normalize clocks and \(T\) by the nonzero sum of the first three proper clocks, and normalize the head scale. Henceforth use its normalized variable
\[
 V=X^3-X^2+tX-\frac{t^2}{9(1-2t)},\qquad d_*=\frac{t}{12t-3},\qquad
 F_0=L(V),\quad LX^k=\frac{X^k}{k+2}.
\]
The guards \(t,2t-1,3t-1,4t-1,10t-3,16t-5\ne0\) are all paid by the old proof. The four active head values are exactly \(X^2F_0\) on their clocks, including the fourth whether or not its head vanishes. Set
\[
       W_4=X^2F_0-XV_4/5,\qquad V_4=(X-d_*)V,\qquad
       P_1=\frac{90tX+t-30X}{9(16t-5)}-d_* .
\tag{6}
\]
Here \(W_4\) has degree at most four and matches the actual head on the first four base-live proper rows and origin. The actual affine primitive multiplier of \(XV_4\) on the five base-live proper debuts is \(P_1\), as determined on the first three heads by the same arithmetic. It is nonconstant since \(3t-1\ne0\).

Suppose the residual occurs strictly before the fifth proper debut. The input \(\beta XV_4\) is zero at all earlier rows, so its scalar primitive error at that residual forces \(P_1(\sigma)=0\). Equation (6) gives
\[
                    \sigma=\frac{t(22t-7)}{15(3t-1)(4t-1)}.
\tag{7}
\]
Use the **adjusted head mark** \(\beta W_4P_1-\mathbf h P_1\). It is zero at every earlier row, including the zero-base residual because \(P_1(\sigma)=0\). Its numerical \(T\)-output is also zero at the explicit fifth debut. The scalar part has degree at most five and the marked part is an affine head, so (5) puts \(\beta J(W_4P_1)\) on this prefix in \(\mathbf h\mathcal P_2\). At the first three proper heads the required quadratic multiplier is uniquely
\[
                   P_2=\operatorname{rem}_V\frac{L(W_4P_1/X)}{F_0}.
\tag{8}
\]
The polynomial remainder of the quotient means multiplication by the inverse of \(F_0\bmod V\), legitimate since its values are nonzero at all three first proper heads by the inherited normalization. Its value at the residual must be zero. The new exact polynomial calculation, using only (6)--(8), gives
\[
            P_2(\sigma)=-\frac{t^2(7t-2)^2}
                       {135(3t-1)(4t-1)^2(10t-3)} .
\tag{9}
\]
All denominators are among the prior guards. Thus \(t=2/7\), which yields \(\sigma=d_*=2/3\), contradicting the stipulated distinct numerical label of the zero-base residual.

Consequently the residual, if present, is strictly after the fifth proper debut. Now the original head mark \(\beta W_4-\mathbf h\) is zero throughout the earlier prefix, as is \(\beta XV_4\), and their images are zero at the explicit fifth. The [old final scalar/marked comparison](../dirk14-width-twenty-marked-c2-fifteen-live-rank-four-exclusion/README.md#2-the-actual-head-mark-forces-the-fifth-to-reuse-the-fourth-clock) makes \(e=d_*\), impossible. This transfer uses precisely (5) at those actual base-live rows. This proves the optional-residual array obstruction.

For the singleton rank-four fifth mask \(F_5=K\) in §2, use the principal exterior array, \(\beta=1\), \(\mathbf h=h\). The genuine scalar errors after omitting literal \(F_5\) satisfy the two scalar laws of (5) by (1), and \(h,Ch\in F_6\) give the mark laws. All sixteen exterior labels are distinct, the actual first row zero at origin and head zero there. Thus the array obstruction excludes that rank.

## 5. The repeated invariant pair

In the \(k=3\) repeated chart, the original \(F_5=K+\mathbb Rw\) is grade five and \(M_7=d\mathcal P_5+\mathbb R(d\odot w)\) by §1. If the maximal invariant part of \(F_6\) exceeds \(K\), its localizations and \(d\)-annihilation on the other fifteen singleton dirty labels show that the extra direction is supported on the unique dirty pair \(i<j\) with common label \(\sigma\). Its two nonzero \(d\)-entries force a one-dimensional local kernel. Write
\[
                       U=K+\mathbb Ru,\qquad
          u_i,u_j\ne0,\quad d_i u_i+d_j u_j=0
\]
for this maximal invariant part, with \(u\) supported only on the pair. Since \(d\odot w\in M_7=\operatorname{Ann}E_6\), one also has \(d_iw_i u_i+d_jw_j u_j=0\), hence \(w_i=w_j\).

If \(d_i+d_j\ne0\), both ordinary weights of the pair must be zero: the actual pure \(u\in F_6\) satisfies \(b_i u_i+b_j u_j=0\) and \(b_i u_i^2+b_j u_j^2=0\) by genuine scalar pairing through grade twelve. If either weight nonzero, both are nonzero and these two equalities imply \(u_i=u_j\), contradicting the nonzero \(d\)-pool. We therefore have two b-zero rows with identical entries of every \(E_5\) vector (common clock, \(F_5=K+\mathbb Rw\), equal \(w\)). The [causal shear](../dirk14-degree-six-causal-same-clock-shear/README.md) applies with parameter \(d_i/(d_i+d_j)\): its invertibility guard holds since \(d_j\ne0\). It sets \(d'_i=0,d'_j=d_i+d_j\) while preserving both b-zero weights, every order condition through fourteen, \(C(2)\), and the original ranks. The terminal weighted row cannot be one of these b-zero rows, so both terminal marks are preserved. It gives sixteen singleton dirties and four literal joint-zero ghosts. The fifth rank is still four, and §2 excludes the silent full-mask rank four. Hence this branch reduces to the singleton moving case, not automatically to impossibility.

Consider now \(d_i+d_j=0\). Then \(u\) is a multiple of the pair indicator and \(b_i+b_j=0\) since \(b\) annihilates \(F_6\). The maximal invariant \(U\) has rank four. One clock exit on the complementary rank two gives \(F_6=U+h\mathcal P_1,F_7=U+h\mathcal P_2\) as before. The pair's head values differ: otherwise every \(E_7\) vector has equal values on that pair (clock equal and \(U\) constant there), making the physical coordinate difference belong to \(M_6=d\mathcal P_4\). A representing polynomial supported on this label would have roots at the fifteen other singleton labels, impossible. The actual \(w\in F_5\) and \(Cw\in F_6\) make its class modulo \(U\) a constant multiple of \(h\), since \(C^2h\) provides the new independent direction. As \(w_i=w_j\) and \(h_i\ne h_j\), that multiple must be zero. Thus
\[
                         F_5=U=K+\mathbb Ru.
\tag{10}
\]
Neither the original first row nor its literal origin can lie on this pair: the pair indicator in \(F_5\) would be nonzero at the first row if it were in the pair. More precisely the literal first row lies neither on \(K\) nor on the pair, so it is a singleton dirty origin; because all singleton labels are distinct from \(\sigma\), the latter is not zero.

Perform a **causal linear projection** along the literal masks and the actual pure pair indicator in (10): delete the three ghost axes, and delete the earlier pair coordinate \(i\) by subtracting its value times the pair indicator. Retain row \(j\) as the difference of its original value and the earlier one. Denote reduction by \(\pi\), reinsertion with zero on the deleted coordinates by \(E\), and the projection onto \(U\) by \(Q=I-E\pi\). All commute with the actual clock in the appropriate spaces. The array \(T=\pi A E\) is lower triangular in retained order by the causal elimination. This is not an asserted order-preserving smaller RK tableau.

Its scalar base \(\beta=\pi\mathbf1\) is one at every singleton and zero at the retained pair difference; the latter is a single residual at the distinct clock \(\sigma\). The projected head \(\mathbf h=\pi h\) is nonzero there by the strict pair difference, and zero at the literal first singleton origin. For scalar inputs \(\deg p\le5\) the true primitive error lies in \(F_6\), and the correction \(\pi A Qp(\mathbf c)\) also lies in \(\pi F_6=\mathbf h\mathcal P_1\) because \(Q\) takes values in \(F_5\). This gives the first law of (5); \(\deg p\le6\) similarly gives its quadratic law from \(F_7\). The images \(T\mathbf h,T(C\mathbf h)\) lie in \(\pi F_7=\mathbf h\mathcal P_2\) using the original \(h,Ch\in F_6\) and the same pure \(U\)-correction. There are fifteen singleton labels including the origin and fourteen nonzero ones. Thus every hypothesis of the optional-residual obstruction in §4 is earned, excluding the repeated invariant **zero-pool** chart.

If there is no extra invariant direction in \(F_6\), this projection is not justified, and this remaining repeated case is open.

## Replay

The shared verifier pins the previous exact rank cuts and constant-pivot arithmetic. The new short exact polynomial replay verifies (7)--(9) by polynomial division over \(\mathbb Q(t)\), with two routes for the quadratic remainder, and checks all specialization denominators, the degree-15 barycentric moment budgets and rank guards. The causal arguments are mathematical, not a new end-to-end Lean certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
