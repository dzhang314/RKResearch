# Full-eleven M3-double: exact remaining two-mask two-clean fifth profiles

**Necessary conditions, not a full closure.** Work in the original real ordinary width-twenty order-fourteen lower triangular rank tuple
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,18,20)
\]
with zero maximal reverse invariant core. By the preceding full-eleven results, a surviving \(C(2)\) live-pool branch must have exactly two literal joint-zero ghosts, exactly two nonterminal weighted cleans, and forward invariant dimension two or three. This note reduces these remaining branches to specific profile and local multiplicity cases, and excludes the rank-three-core / missing-local-direction two-row case by an exact local square pairing. It does not decide all remaining two-mask arrays.

## 1. True rank-five escape and the fixed visible fifth vector

Use the [full-eleven live escape dispatch](../dirk14-width-twenty-marked-full-eleven-m3-corefree-live-four-mask-dispatch/README.md), [forward rank-four/core completion](../dirk14-width-twenty-marked-full-eleven-m3-corefree-invariant-four-two-clean-three-mask-complete/README.md), and [last three-mask result](../dirk14-width-twenty-marked-full-eleven-m3-corefree-three-mask-silent-pair-complete/README.md). Here \(k=\dim K=2,\ m=2,\ F_4=K\subset F_5\), \(f_5=4,\ f_6=6,\ f_7=7\), \(U\) the maximal clock-invariant part of \(F_6\), and \(2\le \dim U\le3\). There are exactly fifteen physical dirty rows. The two actual weighted clean nonterminal coordinates are the literal first origin at zero and a proper fixed Lobatto clock \(r\ne0\). The terminal has \(c_s=1,b_s\ne0,Ae_s=0,q_s=0\). Write \(D=L_7'/56,\ P=D/(x-r)\); this fixed degree-five polynomial has simple proper roots, with \(P(0),P(r),P(1)\ne0\).

The actual fifth escape map is
\[
 \Gamma:F_5\longrightarrow
 \operatorname{Ann}(E_5+CE_5+\mathbb R e_s)/M_7^0,\qquad
 f\longmapsto[q\odot f].
\]
The target has dimension at most one because \(F_5\) is not invariant. If \(\Gamma=0\) the true signed fifth cap and two-clean contrast force at most one visible fifth direction, i.e. \(f_5\le k+1=3\), impossible. Thus the map and target have rank one, \(\dim(F_5+CF_5)=5\), and \(\ker\Gamma\) has rank three. On that kernel the true contrast gives exactly one visible direction proportional to \(P\) on all dirties. Clear its literal \(K\)-entries, and denote the true resulting fifth vector by \(w\), with
\[
          w_i=P(c_i)\ \text{on all physical dirties},\qquad
          w=0\ \text{on }K,\text{ the weighted cleans and terminal}.
\tag{1}
\]
The actual ordinary product \(bf=qT_3,\deg T_3\le3\), holds for all \(F_5\) vectors. Throughout, the true \(q\) kills \(B_{11}=E_{10}+CE_{10}\), not full \(E_{11}\); it has scalar moments zero through degree eleven, and its numerical pools need at least thirteen distinct nonzero labels.

The exact local invariant characterization of §1 of the rank-four completion applies at either remaining dimension: outside \(K\), every local invariant direction at a dirty label is supported on ordinary-zero dirty coordinates with local \(q\)-dot product zero, and conversely every such vector is genuinely in \(F_6\). The full local trace of \(E_7\) follows from \(M_6=q\mathcal P_4\) and at least thirteen labels, and all clean and terminal head values through grade seven are zero.

## 2. Literal forward invariant core of rank two

Suppose \(U=K\). One-exit compression gives
\[
                         F_6=K+h\mathcal P_3,\quad F_7=K+h\mathcal P_4 .
\]
The actual \(F_5\) projection modulo \(K\) is \(h V\) for a two-dimensional polynomial subspace \(V\subset\mathcal P_2\) (use \(CF_5\subset F_6\) and independence of the next head power). Its clock sum \(V+xV\) has dimension three by the actual \(F_5+CF_5\) rank five. Thus \(V=R\mathcal P_1\) for a nonzero affine polynomial \(R\): the two planes \(V,xV\) intersect in a line, so there is a nonzero \(v\in V\) with \(xv\in V\); they are independent, span \(V\), and \(xv\in\mathcal P_2\) implies \(\deg v\le1\). Clear \(h\) on \(K\), set \(z=hR(C)\), and then \(z,Cz\) are actual \(F_5\) vectors and
\[
                               F_5=K+z\mathcal P_1.
\tag{2}
\]
Every dirty label has at most two physical dirties because after literal masks are cleared the local \(E_7\) span is \(\mathbf1,h\); a true pair has unequal actual heads (also a clean-sharing pair has unequal heads).

If \(R\) is constant, normalize \(z=h\). The true \(z,Cz\in F_5\) give \(qz^{\odot2}\)-moments through degree three: the products of these two true fifth vectors are in \(E_{10}\), and their clock multiples in \(B_{11}\). Thus \(qz\) annihilates \(h\mathcal P_3\). It also annihilates \(K\) and scalar polynomials through degree six and vanishes at the terminal, so \(\Gamma(z)=0\). The actual visible kernel line is (1), giving \(h=P\) on all dirties after common scaling. Equal-clock dirty values now coincide, so no dirty pair is possible by full local trace. Hence there are fifteen singleton dirty labels.

Let \(V_{\rm dirty}\) denote their monic hull and \(\mu_\xi=1/V_{\rm dirty}'(\xi)\). The scalar \(q\)-moments give \(q_i=\mu_{c_i}D_q(c_i)\) with \(\deg D_q\le2\). The \(qh\)-moments vanish through degree eight because \(h,C h,C^2h,C^3h\) are genuine \(F_6\) and \(F_6\mathcal P_5\subset B_{11}\): the degree-five scalar products use grade ten plus one numerical clock. Thus \(q_i h_i=\mu_{c_i}H_q(c_i)\), \(\deg H_q\le5\). These barycentric forms are exactly the appropriate Vandermonde nullspaces, since \(\sum_\xi\mu_\xi p(\xi)=0\) for \(\deg p\le n-2\) on \(n\) distinct labels. Now \(H_q=D_q P\) identically by the fifteen distinct samples and degree at most seven, forcing \(D_q\) a nonzero constant. This branch has the actual fixed head \(h=P\), fifteen singleton dirties and precisely the constant barycentric \(q\) profile.

Suppose instead \(R=x-\rho\), after a common nonzero scale. Consider the true linear functional on scalar \(\mathcal P_4\)
\[
                           L(p)=\langle q\odot z,\ h p(C)\rangle .
\]
It annihilates \(R\mathcal P_3\): \(q z\) and \(q(Cz)\) both annihilate \(F_5+CF_5\), whose moving part is \(h R\mathcal P_2\). Hence \(L(p)=\lambda p(\rho)\) by polynomial division by \(x-\rho\). Here \(\lambda\ne0\): otherwise both \(qz\) and \(q(Cz)\) would annihilate \(F_6\), in addition to their true scalar/terminal conditions, making \(\Gamma=0\). In particular \(\Gamma(z)\ne0\) and \(\Gamma(Cz)=\rho\Gamma(z)\); the omitted one-dimensional annihilator distinction is detected by \(F_6\), and the scalar/terminal parts already vanish. Thus the true fifth kernel line (1) is a scalar multiple of \((C-\rho I)z\). Rescale the head so that on every dirty row
\[
                                h R^2=P,\qquad z=hR .
\tag{3}
\]
No division at a possible actual pole has been made.

Every dirty label different from \(\rho\) is singleton, since \(h=P/R^2\) there and equal \(h\)-values contradict full local trace. At \(\rho\) there can be at most two dirties, and its presence forces \(P(\rho)=0\). On the \(n\) distinct dirty labels, the true pool forms are
\[
 [q]_\xi=\mu_\xi D_q(\xi),\quad [qh]_\xi=\mu_\xi H_q(\xi),\quad
 \deg D_q\le n-13,\quad \deg H_q\le n-10 ,
\]
from the same scalar moments and \(qh\)-moments through eight. Pool brackets always sum only actual dirty coordinates, not a formal regular value. Equation (3) gives \(R^2 H_q=D_q P\) at every numerical dirty label and hence identically (degree at most \(n-8<n\)). There are two possibilities.

* If \(P(\rho)\ne0\), the actual denominator root is absent from dirty labels, so there are fifteen singleton dirties. Also \(R^2\mid D_q\), giving \(D_q=aR^2,H_q=aP,\ a\ne0\).
* If \(P(\rho)=0\), it is a simple fixed proper root, and \(R\mid D_q\). The root \(\rho\) cannot be absent from dirty labels: otherwise \(z=P/R\) everywhere on physical dirties (a polynomial of degree four), hence \(qz=q(P/R)\in M_7^0\), contradicting the actual \(\Gamma(z)\ne0\). Here \(M_7^0=q\mathcal P_5\) and every nondirty \(q\)-entry is zero, so this cap would be pointwise. Thus \(\rho\) is an actual dirty label and its total \(q\)-pool is zero since \(D_q(\rho)=0\). As all true dirty entries are nonzero, this requires two physical dirty peers, their \(q\)-entries opposite. All other labels are singleton, so \(n=14\) and \(D_q=aR,H_q=aP/R,\ a\ne0\). The actual peer \(h\)-values remain distinct, and the actual \(z\)-values at both are zero, not the formal nonzero scalar value \((P/R)(\rho)\).

This exhausts the literal two-dimensional core. In both nonconstant cases the true \(b\odot h=qT_1\), \(\deg T_1\le1\), follows by \(h,C^3 h\in F_6\) and comparison of their degree-four representing polynomials at at least thirteen distinct dirty labels. No actual pole denominator is divided through below.

## 3. Forward invariant rank three with the extra local direction missing at grade five

Suppose \(\dim U=3\). Its extra \(U/K\) direction is a single clock-local vector \(u\) on exactly two ordinary-zero dirty rows \(i,j\) at some label \(\rho\). This follows from the precise invariant characterization: at least two supporting nonzero dirties are required by local \(q u=0\), while three ordinary-zero dirties at one label would give two independent local kernel directions, making \(U/K\) have rank at least two. Write \(U=K+\mathbb R u\). The actual \(F_6=U+h\mathcal P_2,\ F_7=U+h\mathcal P_3\). The intersection \(F_5\cap U\) has dimension two or three because its moving projection lies in \(h\mathcal P_1\). Consider first intersection exactly \(K\) (dimension two).

In this case the \(F_5\)-projection fills \(h\mathcal P_1\), and the projection of \(F_5+CF_5\) fills \(h\mathcal P_2\); its actual intersection with \(U\) must be exactly \(K\) by rank five. Choose actual \(z,v\in F_5\) projecting respectively to \(h,Ch\). Their true difference \(Cz-v\in (F_5+CF_5)\cap U=K\); clear the literal mask entries to obtain \(v=Cz\) exactly. Thus \(F_5=K+z\mathcal P_1,\ F_6=U+z\mathcal P_2,\ F_7=U+z\mathcal P_3\).

The escape map is detected by adjoining \(u\) to the true \(F_5+CF_5\) and the scalar/terminal parts. Hence \(\Gamma(z)\) is represented by its nonzero local pairing \(\langle qz,u\rangle\) (it must be nonzero because the pairing for \(Cz\) is its \(\rho\)-multiple and the map has rank one). Consequently \(\Gamma(Cz)=\rho\Gamma(z)\) and the actual fifth kernel head (1) is a nonzero constant multiple of \((C-\rho)z\). Rescale \(z\) so
\[
                                (C-\rho)z=w.
\tag{4}
\]
The local \(q u=0\) with both coefficients nonzero and the escaping pairing gives \(z_i\ne z_j\). By (4), \(P(\rho)=0\) at the support rows. Therefore \(\rho\) is a proper fixed root distinct from the two clean clocks and terminal.

At every dirty clock different from \(\rho\) all \(z\)-values equal the scalar polynomial \(Z=P/(x-\rho)\) of degree four, since the root of \(P\) is simple. No repeated dirty label there is possible: the full local trace would lie in the two-vector span \(\mathbf1,z\) with constant \(z\), since \(u\) is supported at \(\rho\). Thus only one dirty fibre can repeat. At \(\rho\) its local trace lies in \(\mathbf1,u,z\), so at most three actual dirties can occur there.

The two-row possibility leads to an exact local square contradiction with **no pool inversion**. The genuine fifth vector \(z\) and its square have global \(q\)-pairings zero by \(q\perp E_{10}\); the scalar \(Z,Z^2\) have degrees four/eight and their \(q\)-pairings are zero by the genuine scalar moments. At all other dirty coordinates these pairs of values coincide. Hence at this sole remaining fibre
\[
 \sum q_\alpha z_\alpha=(\sum q_\alpha) Z(\rho),\qquad
 \sum q_\alpha z_\alpha^2=(\sum q_\alpha) Z(\rho)^2 .
\tag{5}
\]
If it consists of the two support dirties \(i,j\) and their pool is zero, the first equation immediately forces \(z_i=z_j\). If the pool is nonzero, multiply the second equation by the pool and subtract the square of the first to obtain \(q_iq_j(z_i-z_j)^2=0\). Both true \(q_i,q_j\ne0\), again impossible over the reals. Therefore this fibre is necessarily a **triple**, with the two ordinary-zero support rows and a third dirty row \(\ell\) of nonzero ordinary weight (a third ordinary-zero row is impossible by local invariant dimension). There are thirteen dirty numerical labels, and all numerical pools are nonzero. By the true \(b z=qT_3\) product, \(T_3(\rho)=0\) at the ordinary-zero support dirties, so \(z_\ell=0\). The two support \(z\)-values differ and satisfy (5) with \(Z(\rho)=P'(\rho)\ne0\). This scoped triple geometry survives; no claim that its individual \(q\)-weights are positive or its fifth values coincide has been made.

## 4. Forward invariant rank three with the extra local direction already pure at grade five

Now \(F_5\cap U=U\), so \(F_5=U+\mathbb Rw\). The same supporting pair \(i,j\) of \(u\) has \(q_i u_i+q_j u_j=0\). As \(u\in F_5\), its square is in \(E_{10}\), hence \(q_i u_i^2+q_j u_j^2=0\). Eliminating these two real equations, with both \(q_i,u_i\ne0\), forces \(u_i=u_j\). Thus normalize \(u\) to the actual indicator of those two physical ordinary-zero rows, and their two \(q\)-entries are opposite. This is a zero **subpool** of the support pair; if a third dirty shares the clock its actual total pool includes that third entry. The local product \(qu\) is nonzero supported only on the two rows, so \(\Gamma(u)\ne0\) (it cannot be \(q\mathcal P_5\) with at least twelve other dirty labels).

The causal projection along \(U\subset F_5\) now gives exact scalar base \(\beta=\pi\mathbf1\) equal to one on all retained coordinates except a single zero-base residual at the later supporting peer of this pair, whose projected \(h\)-value is nonzero by full local trace. The literal origin (the weighted clean at zero) and proper clean \(r\) remain. The scalar and marked laws are paid with full invariant refund:
\[
 \begin{array}{ll}
 T(\beta p)-\beta Jp\in g\mathcal P_2 &(\deg p\le5),\\
 T(\beta p)-\beta Jp\in g\mathcal P_3 &(\deg p\le6),\\
 T(g\mathcal P_2)\subset g\mathcal P_3,\qquad T(\pi w)\in g\mathcal P_2 ,
 \end{array}
\]
where \(g=\pi h\), and all numerical inputs are on the true retained order. In particular the actual moving projected fifth line is \(g R\) for some affine \(R\), by \(CF_5\subset F_6\). Since \(w=P\) at both support rows, \(\pi w=0\) at the residual. Its \(g\ne0\) forces \(R(\rho)=0\); hence normalize \(R=x-\rho\). Clearing the literal \(K\) gives the original actual relation
\[
                                  w=(C-\rho I)h+P(\rho)u ,
\tag{6}
\]
since the difference belongs to \(U\), and its sole additional coefficient is determined by the two supporting entries. Outside this fibre \(h=P/(c-\rho)\) on actual dirties. All other dirty labels are singleton: otherwise equal actual heads there contradict the full local trace (which involves only \(\mathbf1,h\) away from \(\rho\)). At \(\rho\) local rank allows at most the support pair plus one other nonmask coordinate.

If the actual dirty fibre is just the support pair, its total \(q\)-pool is zero, so \(n=14\), with thirteen singleton dirties. The actual \(qh\)-moments through seven (true \(h,Ch,C^2h\in F_6\), scalar degree-five \(B_{11}\) pairing) give pooled polynomial \(H_q\) over \(\mu\) of degree at most five, while the scalar moments give \(D_q=a(x-\rho)\), \(a\ne0\). On the thirteen singleton dirty labels \(H_q=a P\); by degree this is the true polynomial identity, so the actual pooled \(qh\) at the support pair equals \(\mu_\rho aP(\rho)\). It is nonzero since the two actual \(h\)-values differ, their \(q\)-entries are opposite, and \(u\) is constant there. Hence
\[
                            P(\rho)\ne0
\]
in this pure-indicator zero-total-pool pair case. There is a genuine formal pole with a retained zero-base residual, not a divided dirty coordinate. A clean or terminal may share that label without becoming part of the dirty pool.

If there is also a third dirty row at \(\rho\), it has nonzero ordinary weight by the local invariant characterization. Then \(n=13\) (one triple only), all total numerical \(q\)-pools are nonzero, and (6) at the third dirty (outside \(u\)) forces \(P(\rho)=0\). Thus this is a proper fixed root distinct from clean and terminal clocks, and \(P'(\rho)\ne0\). The total \(q\)-pool is the third dirty coefficient because the supporting pair is opposite. The actual \(bh=qT_2\), \(\deg T_2\le2\), forces the third dirty \(h\)-value zero (the support pair is ordinary-zero). The scalar pool numerator is a nonzero constant \(D_q=a\); by the \(qh\)-moments through seven its pooled numerator \(H_q\) has degree at most four. The twelve singleton values and the scalar relation outside the fibre give \(H_q=a P/(x-\rho)\) identically. Thus the local actual moment at the triple is
\[
                   q_i(h_i-h_j)=(q_i+q_j+q_\ell) P'(\rho)
                                     =q_\ell P'(\rho)\ne0 .
\]
Here \(h_\ell=0\), and the projected zero-base residual and third base-live dirty share the actual label. Neither their chronological placement nor a full exclusion has been proved in this note.

These are all remaining two-ghost, two-clean cases of the stated reverse-core-free rank tuple. The proof leaves genuine physical local residuals rather than assigning unverified smaller RK order to a projected array.

## Verification

The shared verifier pins the exact full-eleven rank, invariant and escape packets. The new statements are local immutable rank/moment reductions and an elementary local variance contradiction using the actual two physical support entries, with no symbolic elimination needed. No standalone Lean proof or unrestricted stage-bound improvement is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
