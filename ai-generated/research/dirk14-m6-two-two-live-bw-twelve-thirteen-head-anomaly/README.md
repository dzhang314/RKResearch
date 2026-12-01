# Original real DIRK14 M6 (2,2): the regular-origin twelve/thirteen-head saturated cube test

**Exact scope.** Original real ordinary width-19 order-14 lower triangular RK, full \(E_{11}\), actual \(M_6\) double gain \(E_7\to E_8\), \((k,z)=(2,2)\), nonzero numerical pools of both actual \(q\) and \(bw\), actual \(f_5=4\), and genuine \(w\in F_4\). If \(m\) is 12 or 13, the tableau is impossible whenever the numeric origin is unheaded or the actual second reverse core \(e\) is not supported at clock zero. This covers constant and nonconstant residual denominators, repeated numeric endpoints, and any proper overlap of either reverse core. The headed \(e\)-origin, 11-head scope, and original \(w\notin F_4\) or unsaturated charts are not covered.

## 1. True numerical profile and actual guards

Use the [live-bw Gram and cleans](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md) and [no-extra-common-root proof](../dirk14-m6-two-two-live-bw-no-extra-common-roots/README.md). There are \(t=13-m\in\{0,1\}\) proper formal clean labels, with monic hull \(J\). The actual origin lift is
\[
 Z_0+e_s=D(c)+u_0+wP(c),\quad u_0\in U_f,\quad \deg P\le2,
 \quad \gcd(D,P)=J\ \text{up to scale}.
\]
Set \(f=D/J,\ g=P/J\); these are coprime and nonzero, \(\deg f=6-t,\ \deg g\le2-t\). Let \(K\) be the simple hull of the \(m\) distinct actual head labels and \(\sigma\) the actual nonzero measure on those labels with weights \(U/K'\), \(U\ne0\). Then the sharp identities are \(\mu_q=g\sigma,\ \mu_{qw}=-f\sigma\) and \(f\) is nonzero at every actual head. The measure \(\sigma\) kills degrees up to \(m-2\), independent of \(g\) and any possible root of \(g\) at a head.

The original saturation and true \(w\in F_4\) give the raw identities from the [eleven-head anomaly proof, §1](../dirk14-m6-two-two-live-bw-eleven-head-cubic-anomaly/README.md), which uses no eleven-head premise in that section:
\[
 bU_f\subset\mathbb R d,\qquad
 bw=\lambda(q+\alpha e)+\gamma d,\quad \lambda\ne0,\quad
 \mu_{bw}=\lambda g\sigma,\quad \mu_{bw^2}=-\lambda f\sigma .
\]
Here \(d=D_3\) is actually local and kills \(E_{10}\); any isolated \(d\)-only clock (different from the supported clock of \(e\)) has a true one-pair coordinate algebra, by annihilation of products of actual \(E_5\) restrictions. Any clock off both reverse cores has the full raw local trace. No such algebra is assumed at the clock of \(e\).

## 2. Denominator-free anomaly and two true moments

Define the actual numerical measure
\[
          \Psi=g\,\mu_{bw^3}-\lambda f^2\sigma.
\]
It is supported only on numeric origin and the \(t\) proper formal clean labels. Indeed the origin lift reads \(J(f+g w)=Z_0+e_s-u_0\) as literal raw vectors. On any other clock outside numeric \(1\), \(J\ne0\) and the restriction \(f+g w\) is a true localized \(U_f\) vector; its actual \(b\)-product is in \(\mathbb R d\) and is killed when tested against \(w^2\in E_8\subset E_{10}\). At numeric 1 the literal \(e_s/J(1)\) term gives zero on this same test by \(w_s=0\). Thus \(g\,\mu_{bw^3}+f\,\mu_{bw^2}=0\) at every such clock, which is exactly \(\Psi=0\). No division by \(g\) or any grade assignment to the potentially high-degree scalar \(f^2\) is used in this local proof.

At origin, if unheaded then both sides of \(\Psi\) vanish there. Otherwise the premise gives \(\theta\ne0\). Its actual local algebra is full or has a single real \(d\) pair as above; the formal-origin and head directions give exactly two nonzero ordinary class masses. The literal first raw coordinate has all \(U_f,w\) zero, so its class is not pure radical \(U_f\) (its indicator would be nonzero at literal origin). Hence one of these two actual live classes has amplitude zero; the other has distinct nonzero amplitude. If \(B_i=\sum b_j w_j^i\) at that label, it follows that \(B_1\ne0\) and \(B_3B_1=B_2^2\). The distribution formula gives \(B_1=\lambda g(0)\sigma(\{0\})\), so \(g(0)\ne0\) at a headed origin in this proof. It also gives \(B_2=-\lambda f(0)\sigma(\{0\})\). These two facts yield
\(g(0)B_3=\lambda f(0)^2\sigma(\{0\})\). Thus \(\Psi(0)=0\) using an actual ordinary live class at the literal raw origin, not a numerically declared zero.

If \(m=13\), no proper formal label is left, so \(\Psi=0\) already. If \(m=12\), \(t=1,\ \deg g\le1,\ \deg f^2=10=m-2\). Hence the zeroth moment of \(\Psi\) is zero: \(\mu_{bw^3}\) genuinely kills degrees 0 and 1 because \(w^3\) has grade 12 and \(12+1\le13\); \(\sigma\) genuinely kills degree 10 by its actual sharp support. The sole possible remaining coefficient at the one proper formal label is therefore zero. This uses no sign of an actual weight and no extra \(N e\) refund at a proper overlap.

## 3. Interpolate the measured rational values, with no pole or infinity loss

From \(\Psi=0\), at every head \(g\ne0\): if \(g\) vanished there, \(\lambda f^2\sigma\) would be nonzero at that very head, since \(f\ne0\) and \(\sigma\) has full support. This excludes a denominator collision before any division, even for a real repeated or complex pair of roots of \(g\). Thus on the actual head support
\[
             \mu_{bw^3}=\lambda (f^2/g)\,\sigma.
\]
Outside the heads both sides are zero. Let \(V\) be the unique degree-\(\le m-1\) interpolant of these \(f^2/g\) values at the actual \(m\) clocks. The two true ordinary moments of \(bw^3\) now imply \(\sigma(V)=\sigma(xV)=0\). The first is the \(U\)-scaled coefficient of \(x^{m-1}\) of \(V\) by the exact leading Lagrange identity, so \(\deg V\le m-2\). Now \(xV\) also has degree at most \(m-1\), and the second exact moment forces \(\deg V\le m-3\).

The polynomial \(gV-f^2\) vanishes at all \(m\) actual clocks and has degree bounded by
\[
       \max((2-t)+(m-3),\,2(6-t))<m
\]
for both \(m=12,13\). Hence it is identically zero. If \(g\) is nonconstant this contradicts coprimality of \(f,g\). If \(g\) is constant it contradicts \(2\deg f>m-3\). This covers all nonzero constant, affine and quadratic \(g\) with no slope/environmental assumptions or homogenization gap. In particular the potentially uncontrolled real coefficients of \(g\) were never specialized or reduced.

## 4. Reproduction

Both stdlib modes verify the three exact pinned mathematical inputs and independently check the paid leading-read degree ledger at exact rational test abscissae via Lagrange accumulation and a separate Vandermonde solve. The general coefficient characterization and local polynomial argument are proved above, rather than inferred from the sanity examples. No native Lean proof or unconditional stage bound is claimed.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
