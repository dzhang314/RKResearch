# Sixteen live labels, noninvariant repeated pair: a genuine local scalar profile and a variance identity

**Scope.** Consider the original real ordinary width-twenty order-fourteen lower triangular tableau in the nonterminal \(C(2)\) window \(b_s\ne0,c_s\ne1,(e_6,e_7,e_{11})=(13,15,19)\). Use the notation and census of the [sixteen-live restriction](../dirk14-width-twenty-nonterminal-c2-sixteen-live-invariant-pair/README.md). In this packet there are sixteen distinct actual dirty labels, with live numerical \(d\)-pools, exactly three literal joint-zero ghosts \(K\), seventeen actual dirty rows (fifteen singleton labels and one repeated label \(\sigma\)), and no weighted cleans. The maximal clock-invariant part of \(F_6\) is precisely \(K\). Let \(i<j\) be the two physical dirty peers at \(\sigma\).

The genuine fifth head and sixth flag then admit a coprime pooled rational profile with numerator degree at most seven and denominator degree at most three. The numerator is not arbitrary: it is the scalar profile of a nonzero actual \(E_7\) vector supported on the physical pair. If \(\sigma\ne0\), this profile, up to a nonzero constant, is the degree-six reproducing kernel for \(x\,dx\), multiplied by \(X\) and evaluated against \(\sigma\). If \(\sigma=0\), the pair's later ordinary weight is zero. The profile has a genuine global squared-head identity on the fifteen singleton clocks, with nonzero product coefficient measured exactly by the unequal physical pair values. These are new necessary restrictions, not exclusion of the whole remaining repeated chart.

## 1. An actual local contrast and the pooled profiles

The [previous census](../dirk14-width-twenty-nonterminal-c2-sixteen-live-invariant-pair/README.md#1-the-literal-census-and-the-first-dirty-origin) supplies
\[
   F_5=K+\mathbb Rw,\quad f_4=2,\quad
   M_7=d\mathcal P_5(C)+\mathbb R(d\odot w),\qquad d\odot w\notin d\mathcal P_5(C).
\]
The original first row is dirty at zero. The three-dimensional complement of \(K\) in \(F_6\) has one clock exit; by the same symmetric compression as in the [seventeen-live proof](../dirk14-width-twenty-nonterminal-c2-high-live-and-pair-prefix/README.md#2-a-rational-head-with-exactly-the-full-defect-denominator),
\[
   F_6=K+h\mathcal P_2(C),\quad F_7=K+h\mathcal P_3(C),
                  \quad w|_{\rm ext}=hR(C)|_{\rm ext},\quad\deg R\le1 .
\tag{1}
\]
The head \(h\) is cleared on \(K\). The degree cap on \(R\) follows from \(Cw\in F_6\) and the independent fourth head power in \(F_7\), as before; \(R\ne0\). At the two dirties of the repeated clock we must have \(h_i\ne h_j\). Otherwise all \(E_7\) vectors agree there by (1), and the coordinate difference belongs to \(M_6=d\mathcal P_4\). A polynomial representing a vector supported just on that clock has fifteen other dirty roots, impossible.

Let \(V(X)\coloneqq\prod_{\xi}(X-\xi)\) be the hull of the sixteen distinct dirty labels, \(\mu_\xi\coloneqq1/V'(\xi)\), and write \([z]_\xi=\sum_{c_\ell=\xi}z_\ell\) for the actual pooled sum of a vector at a dirty clock (all vectors being pooled below are zero on \(K\)). The barycentric leading-coefficient rule on sixteen labels gives zero moments through fourteen and the leading coefficient in degree fifteen. As \(d\) annihilates scalar moments through eleven, and \(d\odot h\) through seven (use \(h,Ch,C^2h\in F_6\) and the true \(d\perp E_{11}\)), we have exact polynomials
\[
          [d]_\xi=\mu_\xi D(\xi),\qquad
          [d\odot h]_\xi=\mu_\xi H(\xi),
                      \quad\deg D\le3,\quad\deg H\le7 .
\tag{2}
\]
At every singleton dirty clock \(D\ne0\), and its individual head is \(H/D\). The nonzero head \(H\) cannot vanish identically: otherwise \(h\) would be supported only on the repeated label and its first three powers could not be independent. Hence at least eight of the fifteen singleton labels carry nonzero \(h\)-values.

Define the actual vector \(u\) by
\[
                  u\coloneqq H(\mathbf c)-hD(C)-k ,
\tag{3}
\]
where \(k\in K\) clears the literal mask coordinates. By (2) this is supported only on the physical pair, and \(u\in E_7\) has scalar profile \(H\), since \(hD(C)\) is in \(F_7\). Also \(d_i u_i+d_j u_j=0\) by the pooled identities. It is nonzero: if \(D(\sigma)\ne0\), unequal head values make the two components of (3) unequal; if \(D(\sigma)=0\), then \(d_i+d_j=0\) and \(H(\sigma)=[d\odot h]_\sigma/\mu_\sigma\ne0\) by unequal heads. Thus both physical \(u_i,u_j\ne0\). The latter argument also shows that \(D,H\) never vanish simultaneously at any dirty label, including the repeated one.

## 2. No cancellation and the exact rank filtration

Reduce the polynomial fraction \(H/D=H_0/D_0\) by its greatest common divisor. Put
\[
                      m_0=\max(\deg H_0,4+\deg D_0)\le7 .
\]
If \(m_0\le6\), the scalar polynomial \(P=(X-\sigma)H_0\) of degree at most seven has evaluation \(h(X-\sigma)D_0\) on all exterior rows: on singletons use the fraction, on the pair both vanish. The head multiplier has degree at most three. Correcting on \(K\) would put \(P(\mathbf c)\) in \(F_7\). This contradicts the direct scalar/pure grade-seven split paid by the literal zero origin. Its scalar evaluation is nonzero on the fifteen distinct singleton labels. Hence \(m_0=7\).

For \(j=7,\ldots,11\), the actual exterior \(E_j\) contains the scalar polynomials through degree \(j\) and \(h\mathcal P_{j-4}\) by (1) and clock advancement. Any relation \(p+hq=0\) on the exterior, with those degree bounds, gives on the singleton labels \(D_0p+H_0q=0\). This is a polynomial identity, because its degree is at most \(j+3\le14\) and there are fifteen singleton roots. By coprimality it is \(p=H_0L,q=-D_0L\), with \(\deg L\le j-7\). At the pair, subtracting its two equalities and using unequal heads forces \(q(\sigma)=0\), hence also \(p(\sigma)=0\). Since \(D_0,H_0\) are relatively prime, this is equivalent to \(L(\sigma)=0\). Conversely this condition makes the actual pair values zero. So the complete relation space has dimension \(j-7\) and the indicated exterior span has dimension
\[
                        (j+1)+(j-3)-(j-7)=j+5 .
\]
It is the full actual exterior \(E_j\), whose dimension is \(e_j-3=j+5\) since literal \(K\subset F_5\). This is a genuine raw-coordinate description; the two physical pair entries have not been identified.

Furthermore the polynomial sum \(D_0\mathcal P_j+H_0\mathcal P_{j-4}\) has intersection dimension \(j-6\) (the same divisibility computation but without the extra root at \(\sigma\)). Thus this polynomial sum fills \(\mathcal P_{j+3}\). Write \(D=BD_0,H=BH_0\). Annihilation of the real \(E_{11}\) by \(d\) gives, for all \(p\in\mathcal P_{11},q\in\mathcal P_7\),
\[
   0=\left\langle d,p(\mathbf c)+h q(C)\right\rangle
      =\sum_\xi\mu_\xi B(\xi)\big(D_0(\xi)p(\xi)+H_0(\xi)q(\xi)\big).
\]
The expression in parentheses ranges over \(\mathcal P_{14}\). If \(B\) were nonconstant, the multiplier \(X^{15-\deg B}\) would give its nonzero leading coefficient by the barycentric rule. Thus \(B\) is constant and
\[
                  \gcd(D,H)=1,\qquad
                  \max(\deg H,4+\deg D)=7 .
\tag{4}
\]
No division by the possibly zero numerical pool at \(\sigma\) occurred.

The pair contrast \(u\) in (3) is not in \(E_6\). Otherwise its unique scalar profile in the direct grade-seven split would have degree at most six, and \(hD(C)=H(\mathbf c)-k-u\) would be in \(E_6\cap F_7=F_6\) by the same directness. Comparing its values on the at least eight singleton head-live labels with the genuine \(h\mathcal P_2\) band forces \(\deg D\le2\). These degree bounds contradict (4). But \(u\) annihilates \(d\mathcal P_5(C)\) by its local \(d\)-pair relation. The additional condition for it to lie in \(E_6=\operatorname{Ann}M_7\) is precisely
\[
       \langle d\odot w,u\rangle
                     =R(\sigma)d_i u_i(h_i-h_j)=0 .
\]
Thus \(R(\sigma)\ne0\), so the true grade-five pair values already differ.

## 3. The numerator is the scalar profile of the local pair

The true \(b\odot h,b\odot C^2h\in M_6=d\mathcal P_4\) give
\[
                              b\odot h=dQ(C),\qquad\deg Q\le2 ,
\tag{5}
\]
by comparing polynomial coefficients on the sixteen actual dirty labels. Let \(B_u=b_i u_i+b_j u_j\). Since \(u\in E_7\) has actual scalar profile \(H\), the order-fourteen ordinary pairing is
\[
                          \int_0^1 H(x)p(x)\,dx
                               =B_u p(\sigma)\qquad(\deg p\le6).
\tag{6}
\]
Indeed the non-scalar remainder is genuine \(F_7\), and its product with \(p(\mathbf c)\) is annihilated by \(b\) at grade at most thirteen; scalar quadrature of \(Hp\) is exact.

If \(\sigma\ne0\) the physical first origin is a singleton dirty, so \(u_1=h_1=0\) and \(H(0)=0\). Also \(B_u\ne0\): if it were zero, (6) and the positive Gram would give \(H\) proportional to the shifted Legendre \(L_7\), whose value at origin is nonzero, contradiction. Hence put
\[
                           H(X)=B_u X K_6^{[x]}(X,\sigma),
\tag{7}
\]
where \(K_6^{[x]}(X,\sigma)\) is the ordinary degree-six reproducing kernel polynomial for the positive weight \(x\,dx\) on \([0,1]\). In detail it is the unique polynomial \(q(X)\) of degree at most six satisfying \(\int_0^1 x q(x)p(x)\,dx=p(\sigma)\) for all degree-at-most-six \(p\). This exists by nonsingularity of that Gram. Equality (7) follows directly from (6) after removing \(X\) from \(H\). The kernel has \(K_6^{[x]}(\sigma,\sigma)>0\) for every real \(\sigma\) (expand in any orthonormal polynomial basis including the constant). Thus \(H(\sigma)\ne0\) here. No assumption that \(\sigma\) is interior or Gaussian was made. In particular \((X-\sigma)H\) is an anchored degree-at-most-eight polynomial orthogonal to \(\mathcal P_5\), with its genuine evaluation in \(F_8\) because \((C-\sigma I)u=0\).

If \(\sigma=0\), the literal first dirty row is the earlier member \(i=1\). Since \(h_i=0\), (5) and \(d_i\ne0\) force \(Q(0)=0\). Since \(h_j\ne h_i\), the same equation gives \(b_j=0\). By (3) \(u_i=H(0)\ne0\), and (6) is then exactly
\[
                       \int_0^1H(x)p(x)\,dx=b_i H(0)p(0)
                                         \quad(\deg p\le6).
\]
This origin case retains its own profile and is not silently replaced by (7). If \(b_i=0\), it specializes to a nonzero multiple of \(L_7\).

## 4. The exact singleton hull and physical pair variance

The genuine \(w\in F_5\) and \(h,Ch,C^2h\in F_6\) have products annihilated by \(d\) through total grade eleven. In the exterior coordinates this is the vanishing of the first three pooled moments of \(d_\ell h_\ell^2R(c_\ell)\). Thus there is \(G\) of degree at most twelve with
\[
          [d\odot h^{\odot2}]_\xi R(\xi)=\mu_\xi G(\xi) .
\]
At each singleton \(G=H^2R/D\), so \(H^2R-DG\) vanishes at all fifteen singleton clocks and has degree at most fifteen. Define \(W=V/(X-\sigma)\), the monic hull of those fifteen clocks. We obtain the genuine polynomial identity
\[
                              H^2R-DG=\kappa W .
\tag{8}
\]
Its coefficient is nonzero even when the repeated \(d\)-pool vanishes. In fact at the repeated clock (2) and the defining pooled values of \(G\) give
\[
 \begin{split}
 H(\sigma)^2R(\sigma)-D(\sigma)G(\sigma)
 &=\frac{R(\sigma)}{\mu_\sigma^2}
   \left((d_i h_i+d_j h_j)^2
                  -(d_i+d_j)(d_i h_i^2+d_j h_j^2)\right)\\
 &=-\frac{R(\sigma)d_i d_j(h_i-h_j)^2}{\mu_\sigma^2}\ne0 .
 \end{split}
\tag{9}
\]
The last conclusion uses the earned \(R(\sigma)\ne0\), both actual \(d\)-entries nonzero, unequal heads, and the barycentric denominator nonzero. Hence
\[
                   \kappa=-R(\sigma)d_i d_j(h_i-h_j)^2 W(\sigma)\ne0,
\]
using \(\mu_\sigma=1/W(\sigma)\). This is a physical, not pooled nonzero witness. Equations (4), (8), and the nonzero \(D\)-values at all singleton roots imply \(\gcd(D,R)=1\). If \(\deg D\le2\), then \(\deg H=7\) by (4); constant \(R\) would make the degree of both terms on the left of (8) at most fourteen, impossible. Thus \(R\) is nonconstant in those cases.

There is also a simple terminal chronology restriction. If the later pair member \(j\) is the actual last row \(s\), some distinct weighted dirty must occur between \(i\) and \(s\). Otherwise all nonzero ordinary weights at or after \(i\) are at the pair's common clock \(\sigma\); in the formula for actual \(D_2\), the true \(D_1=0\) then gives
\[
                     d_i=b_i(1-\sigma)^2/2,\quad
                     d_j=b_j(1-\sigma)^2/2 .
\]
The terminal guard \(\sigma=c_s\ne1\) and actual \(d_i,d_j\ne0\) make both ordinary weights nonzero. Formula (5) would consequently give \(h_i=h_j=(1-\sigma)^2Q(\sigma)/2\), a contradiction. This is a restriction only on terminal repeated pairs, not all chronologies.

## Replay

The shared verifier pins the preceding genuine rank and invariant-pair theorems. The compact exact checks verify the two possible denominator/numerator budgets, raw versus pooled ranks, and symbolic pair variance without dropping an actual zero-pool branch. No native Lean completion or new unrestricted stage bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
