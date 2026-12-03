# Real DIRK14: two actual proper-formal readings cannot fit in a three-clock prefix

**Scope.** Original real ordinary lower triangular RK of order 14 and width 19, full \(E_{11}\), actual \(M_6\) gain, \(k=z=2\), live numerical \(q,bw\), exactly twelve actual heads, and escaping \(F_4\). Assume that the unique proper formal label \(a\) is headed. In chronological inverse order (clock \(1-c\)), the first literal prefix in which the ordinary and headed profiles have rank two at \(1-a\) modulo restricted \(U_r\) contains at least four distinct nonzero numerical clocks. In the original forward order the analogous assertion at \(a\) holds if the actual \(f_5=3\). Additional raw zero weights, repeated clock zero, a \(d\) or \(e\) carrier anywhere, and nonmonotone clock order are allowed. The extra forward hypothesis is **not** used for the inverse conclusion. The rank refers to the actual seen coordinates, not to pooled weights or to a class quotient of the method. No width interval changes.

## 1. A causal three-clock lemma with signed or zero weights

Use the following notation for just one chronological orientation. \(L\) is an actual lower triangular linear map, \(x\) its physical clock vector, and \(\beta\) the scalar-input vector (all ones in the forward application, signed ordinary weights in the inverse one). For a polynomial \(p\), \(Ip(X)=\int_0^X p(t)\,dt\). Products of vectors in the following assumptions are coordinatewise. Let \(U\) be invariant under multiplication by \(x\), let \(r\) be the headed profile, and let \(h\in U\) be supported at a single nonzero clock \(\sigma\). Assume:

1. The actual defect \(L(\beta p(x))-\beta Ip(x)\) belongs to \(U+r\mathcal P_3(x)\) for every \(\deg p\le5\), and \(L(U+r\mathcal P_2(x))\subset U+r\mathcal P_3(x)\).
2. The true linear and quadratic monomial equations are
   \[
   L(\beta x)=\beta x^2/2,\qquad L(\beta x^2)=\beta x^3/3+h .
   \]
   The cubic and quartic monomial defects are
   \[
   L(\beta x^3)-\beta x^4/4=B r+\alpha_4h,\qquad
   L(\beta x^4)-\beta x^5/5=M(x)r+\alpha_5h
   \]
   with \(B,\alpha_4,\alpha_5\) real constants and \(M\) affine.
3. For the target \(a_*>0\), every clock \(u\in(0,a_*)\) that occurs on a raw row satisfies the numerical local trace relation
   \(\beta|_u\in U|_u+\mathbb R r|_u\). This does not assert any new grade for an arbitrary localized \(r\).

Take **any** actual chronological prefix where the restrictions of \(\beta,r\) at \(a_*\) are independent modulo the restriction of \(U\) to those seen raw \(a_*\) coordinates. Then it has at least four distinct nonzero numerical labels.

To prove it, extend the actual functional on those seen \(a_*\) coordinates that kills \(U,r\) and gives \(\beta\) value 1 by zero outside those coordinates. Denote it by \(\Lambda\). Every true \(U+r\mathcal P_3(x)\) vector is killed by \(\Lambda\). If scalar \(p\) vanishes at all raw clocks of the prefix, the lower triangularity gives \(L(\beta p(x))=0\) on the whole prefix. The same statement holds whenever the actual input \(\beta p(x)\) is zero on the prefix, even if \(p\) is nonzero at a clock whose weights there are all zero. Whenever \(\deg p\le5\), the first assumption implies \(Ip(a_*)=0\) in either case.

If the nonzero clock hull consists of \(a_*\) and at most one other nonzero clock, let \(W\) be the monic hull of those other clocks (or 1). Test \(p=X(X-a_*)W^2\), of degree at most four. It vanishes on the prefix but its integral from 0 to \(a_*\) is strictly negative. The rank-two target thus needs at least three nonzero clocks.

Suppose exactly three, \(a_*,s,t\). Then the true two tests \(p,Xp\) for \(p=X(X-a_*)(X-s)(X-t)\) say that \((X-s)(X-t)\) is orthogonal to \(1,X\) for the positive weight \(X(a_*-X)\) on \([0,a_*]\). The nonsingular two-by-two moment equations give
   \[
   s+t=a_*,\quad st=a_*^2/5,\quad
   \{s,t\}=\{a_*(1/2-\sqrt5/10),\,a_*(1/2+\sqrt5/10)\},\qquad
   Ip(X)=\frac{X^2(X-a_*)^2(2X-a_*)}{10}.
   \tag{1}
   \]
Both \(s,t\) lie strictly inside \((0,a_*)\); neither is \(a_*/2\). Both \(s,t\) occur with an individually nonzero \(\beta_i\) in the prefix: if \(\beta\) were entirely zero there at \(s\), test \(X(X-a_*)(X-t)\) on this prefix. Its input is zero but its primitive at \(a_*\) is \(a_*^3(2t-a_*)/12\ne0\), and the argument is symmetric at \(t\). No statement about a signed numerical pool is made.

We need also nonzero actual \(r\) on some seen numeric-zero raw, not just a nominal numeric-zero label. Suppose that on the zero-clock part of the prefix, \(r\) agrees with a restriction of \(U\) (vacuously if absent). Put \(p_s=X(X-a_*)(X-t)\). The local relation at \(s\) gives a true \(u_s\in U\) supported at \(s\) and a real \(\kappa\) with \(\beta p_s(s)=u_s+\kappa r\) there. Clock invariance permits the indicated localization. Choose \(R\in\mathcal P_2\) with \(R(s)=\kappa\), \(R(a_*)=R(t)=0\). The possible value \(R(0)\) is canceled on the seen raw zeros by a true local element of \(U\), according to the supposition. Thus \(\beta p_s(x)\) matches an actual \(U+r\mathcal P_2(x)\) input through the whole prefix. Advance through the original \(L\); by causality and assumption 1, the difference has zero seen read, so \(\Lambda\) gives \(Ip_s(a_*)=0\). This contradicts the nonzero primitive just computed. Consequently \(r\) is visible modulo \(U\) at zero and is nonzero on at least one raw zero in the prefix. This argument does not move that row or assume its \(\beta_i\) is live.

Finally \(p\) in (1) is identically zero as a physical input through the prefix. Using only the four actual low monomials,
   \[
   L(\beta p(x))=\beta Ip(x)+(M(x)-2a_*B)r
                    +(\alpha_5-2a_*\alpha_4+6a_*^2/5)h .
   \tag{2}
   \]
At the seen numeric-zero raw where \(r\ne0\), \(h=0\) and \(Ip(0)=0\), so \(M(0)=2a_*B\). At the target use a second actual prefix functional killing \(U\) and giving \(r\) value 1, which exists by the rank condition and also kills \(h\in U\). Since \(Ip(a_*)=0\), we get \(M(a_*)=2a_*B\). The real affine \(M\) must be constant. Of \(s,t\), choose one different from the support clock \(\sigma\). At a seen individually nonzero \(\beta_i\) there, equation (2) would now give \(Ip(s)=0\) or \(Ip(t)=0\), contrary to (1). This finishes the purely causal lemma; in particular no arithmetic is spent on all-fourth-contact tableaux.

## 2. Actual forward application, using the true \(f_5=3\)

Use the [genuine live Gram](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md) and [actual unsaturated escaping calibration](../dirk14-m6-two-two-live-bw-unsaturated-escaping-first-two-calibration/README.md). With \(h=Ac^2-c^3/3\), take the actual \(v=Ah-\sigma h/2\), where \(\sigma\) is the first physical nonzero forward clock. The calibration proves \(h\in U_f\) supported at \(\sigma\), \(F_5=\operatorname{span}(h,v,Cv)\), and the genuine two monomial error equations with \(B\) constant and \(M\) affine. One may rescale the head generator so \(v=w+u\), \(u\in U_f\); this does not change the bands. The paid \(F_6=U_f+v\mathcal P_2(c)\) and \(F_7=U_f+v\mathcal P_3(c)\) give assumption 1: a causal \(A\)-advance increases the actual grade by one, and the scalar-model difference at \(\deg p\le5\) is true \(F_7\). At each clock in \((0,a)\), the definition of a formal clean and uniqueness of the proper formal \(a\) give \(1|_x\in U_f|_x+\mathbb R v|_x\), even at a nongeneric actual core block. The rank-two detector eventually exists because \(a\) is both actually headed and formal. Apply the lemma with \(L=A,x=c,\beta=\mathbf1,U=U_f,r=v,a_*=a\).

## 3. Actual inverse application; no forward fifth saturation

Use original physical order reversed, \(Y=\operatorname{diag}(1-c)\) in that order, \(N\) the reversed \(A^{\mathsf T}\), and \(\beta\) the reversed ordinary weights. In particular \(N\) is lower triangular. The [original terminal and rank facts](../dirk14-width-nineteen-full-eleven-dispatch/README.md) and [M6 flag read](../dirk14-m6-original-low-core-exits/README.md) give the true scalar adjoints
   \[
     N(\beta y)=\beta y^2/2,\quad
     d=N(\beta y^2)-\beta y^3/3,\quad
     M_3=\mathbb Rd,\quad M_5=M_4+Y M_4 .
   \]
The actual \(d\) is clock-local. Its clock \(\sigma\ne0\) is the first physical inverse weighted nonzero clock (first index with \(\beta_i y_i\ne0\)): the prior inputs of \(\beta y,\beta y^2\) are zero; at that row the first displayed equation fixes the literal diagonal \(\sigma/2\) and yields \(d_i=\beta_i\sigma^3/6\ne0\).

Define \(r=Nd-\sigma d/2\), a true \(M_4^0\) vector. It vanishes through the prefix before the first physically weighted different nonzero clock \(\tau\). Indeed on that prefix \(N(\beta y^2)=\sigma N(\beta y)\), so \(d\) equals \(\beta \sigma^3/6\) on its \(\sigma\) rows and zero on all other rows there, including ordinary-zero raw rows. Applying \(N\) to this \(d\) and using the first equation proves the stated vanishing. At the actual \(\tau\)-debut row \(i\) with \(\beta_i\ne0\), the only possible nonzero weighted donor clocks through this row are \(\sigma,\tau\). Their true first two moments give the actual \(\sigma\)-aggregate \(\beta_i\tau^3/[6\sigma(\tau-\sigma)]\), so \(r_i=\beta_i\sigma^2\tau^3/[36(\tau-\sigma)]\ne0\). Such \(\tau\) exists by the original real scalar moment rank (at least seven distinct nonzero ordinary pools by the positive scalar degree-six Gram, allowing at most one at inverse zero). Thus \(M_4=\operatorname{span}(d,r)\), \(M_5=\operatorname{span}(d,r,Yr)\). In particular \(r=\kappa q+U_r\) with \(\kappa\ne0\), since \(M_4\) is not \(Y\)-invariant and \(U_r\) is. The actual third and fourth monomial defects are in \(M_4\) and \(M_5\) respectively. Thus they have exactly the affine representations required in assumption 2 with \(h=d\in U_r\); no arbitrary projected scalar model is substituted.

For \(\deg p\le5\), the true \(N(\beta p(y))-\beta Ip(y)\in M_7^0\) follows directly by ordinary integration by parts (or Fubini) against all actual \(E_6\) inputs with their true scalar models. The adjoint and weight products have total grade at most 13; at the literal original terminal, \(Ae_s=0\) and \(y_s=Ip(0)=0\), so the covector is zero there. The true \(M_6=U_r+r\mathcal P_2(y)\) advances under \(N\) into \(M_7^0=U_r+r\mathcal P_3(y)\), from \(AE_6\subset E_7\) and \(Ae_s=0\). This earns assumption 1 without an \(E_8\) numerical equality.

At a clock \(y\in(0,1-a)\) the corresponding original \(c\) lies in \((a,1)\) and is nonformal. The real trace gives \(1|_c\in U_f|_c+\mathbb R v|_c\) for any genuine forward escape \(v=w+u\). Multiply this local relation by the actual ordinary weights. The [genuine grade-four pairing](../dirk14-m6-two-two-live-bw-escaping-true-cube-unsaturated-transfer/README.md) gives \(bU_f\subset U_r,\ bv\in\lambda q+U_r,\ \lambda\ne0\). Thus the **physical** local \(\beta|_y\) belongs to \(U_r|_y+\mathbb R r|_y\), even if some or all original ordinary weights at that clock vanish. For actual independent weighted reads at the whole \(1-a\) block, pair them with true local \(V=\operatorname{Ann}U_r\). The two covectors \(\beta,\lambda q\) give the original signed ordinary pairings with \(1,v\). Since \(a\) is genuinely headed and formal, \(1,v\) are independent in \(V|_a/U_f|_a\), on which the signed form is nondegenerate by the live Gram theorem. The two weighted covectors are consequently independent modulo \(U_r|_{1-a}\). Hence there is an actual first chronological prefix of inverse rank two. The causal lemma applies with \(L=N,x=y,U=U_r,r=r,a_*=1-a\). This proof does not identify a reflected raw \(b=0\) row as deleted or silently exchange the two directions.

## 4. Exact replay

The two standard-library calculations independently recover the normalized moment solution, both nonzero primitive guards in the actual real quadratic, and the signed weighted inverse calibration. They verify the direct mathematical input manifests. The general support, grades, and prefix theorem are the written proof above. No native compilation or new stage bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
