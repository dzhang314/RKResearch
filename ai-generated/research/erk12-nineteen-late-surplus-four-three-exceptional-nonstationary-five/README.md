# Five distinct physical amplitudes at a nonstationary exceptional double

**Theorem.** Consider the real width-nineteen ordinary ERK12, aligned
late-surplus, full-spread, one-clock-escape chart with \((r,q)=(4,3)\).
Suppose the measured double \(\xi=2t\) is a proper fixed failure and
\(\mathbf d\odot\mathbf w\notin\mathbb R\mathbf d\), where
\(\mathbf d\) is the backward quadratic defect and \(\mathbf w\) the
normalized genuine forward cubic pure. Then \(\alpha=\xi\), and:

1. The support of \(\mathbf d\) consists of **five** original physical
   sites at \(\xi\), all forward nondirty, and their five amplitudes
   \(w_i\) are pairwise distinct. There is no other nondirty site there.
   One is physical 18. The first two measured doubled sites in reverse
   order are two more. Both remaining sites are physically **before**
   the fifth reverse score.
2. The amplitude at the exceptional break is always
   \(u=(p-T)/(1-\lambda)\), **independent of the nonstationarity
   parameter**. The first measured amplitude is
   \(f=T+\theta(1-\lambda)\), with \(f\ne u\).
   On the four non-18 sites the true third adjoint \(\mathbf g\) is
   either nonzero on all four or nonzero on just the first measurement.
   In the latter alternative the first two measured amplitudes are
   \(p=\pi(\xi)\) and \((p-T)/(1-\lambda)\), respectively, and all four
   sites have nonzero compensated ordinary weight. In the former
   alternative none of the four amplitudes equals \(p\), and at least
   three compensated weights are nonzero.
3. Let \(\ell_i\) be the four cardinal cubics of the non-18 amplitudes
   and \(\omega_\xi\) the fixed Lobatto mass. At these actual sites,
   \[
                          p B_i-Tg_i=\omega_\xi p\,\ell_i(0).       \tag{1}
   \]
   This formula at a proper failure holds also for the four scored
   amplitudes of the stationary case. A zero amplitude, or an
   amplitude equal to \(p\), need not be divided out.

This rules out a two-, three- or four-site nonstationary defect on
this exceptional fibre, not every tableau in the chart. It does not
raise the unrestricted lower bound.

## The relations that apply before and after the fifth score

Use the [true ordinary/adjoint product identities](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md)
and the measured normalization of the two
[independent doubled pairs](../erk12-nineteen-late-surplus-four-three-exceptional-stationary-fibre/README.md).
The reflected clock \(x_i=1-c_i\) of the first physical backward
defect at 18 is \(\alpha\), while \(K=\langle\mathbf d,\mathbf Z\rangle\)
and \(\mathbf Z\) is supported at \(\xi\). The exact product
\(\mathbf d\odot\mathbf w\) is localized at \(\alpha\) in \(K\)
by \(2+3+6=11\); if \(\alpha\ne\xi\) it would be proportional to
\(\mathbf d\). Thus \(\alpha=\xi\). Writing \(h=w_{18}\), the
normalization \(Z_{18}=0,\ d_{18}\ne0\) yields a nonzero \(\nu\) with
\[
            d_i(w_i-h)=\nu Z_i,\qquad \theta\coloneqq 2\nu .       \tag{2}
\]
The genuine compensated weight is \(\mathbf B=\mathbf v+2\mathbf d\);
\(g_{18}=B_{18}=0\). The exact ordinary product
\(\mathbf v\odot\mathbf w=T\mathbf g-2h\mathbf d\) gives the first
of the following identities. The other two require the actual
square, not an assumption on \(\mathbf B-\lambda\mathbf g\):
\[
 \begin{aligned}
 B_iw_i&=Tg_i+\theta Z_i,\\
 B_iw_i(w_i-p)&=(a+\theta w_i)Z_i,\\
 Tg_i(w_i-p)&=(a+\theta p)Z_i \qquad(x_i=\xi).                    \tag{3}
 \end{aligned}
\]
Indeed \(w^2-\pi(x)w\in U\), so the local ordinary product with it
lies in \(K^\xi\). Its 18th entry fixes the coefficient of \(d_i\)
as \(-2h(h-p)\). To pass from \(v_i\) to \(B_i\), use
\(d_iw_i(w_i-p)=h(h-p)d_i+\nu(w_i+h-p)Z_i\), which follows by
factoring the difference of this quadratic at \(w_i,h\).
The remaining constant in the coefficient of \(Z_i\) is denoted
by \(a\). Subtracting the first identity times \(w_i-p\) gives
the third. All 32 exceptional real inlet entries satisfy
\(p,T,\lambda,1-\lambda,T-p,T-\lambda p\ne0\).

At the first doubled measurement \(B_i=g_i\ne0\). Its successor
measurement, the exceptional break, has a \((B_i,g_i)\)-pair
independent of the first. Throughout the doubled prefix **strictly
before the fifth distinct reverse score** we have
\(Z_i=B_i-\lambda g_i\), as proved by the two genuine marked
quadratures in the [prefix calculation](../erk12-nineteen-late-surplus-four-three-exceptional-stationary-fibre/README.md).
This particular equality is not used on later doubled sites.
At the first measurement \(Z_i\ne0\); a zero \(Z_i\) at the break
would give \(B_i=\lambda g_i\ne0\), then \(w_i=T/\lambda\notin
\{0,p\}\) by (3), which contradicts its second identity. Thus
both measured sites have \(d_i\ne0,\ w_i\ne h\).

If the two measured amplitudes were equal to \(r\), the first
identity would read \((r-\theta)B_i=(T-\theta\lambda)g_i\) at
both. Their independence would give \(r=\theta=T/\lambda\),
hence \(r(r-p)\ne0\). The second identity would then make \(B_i\)
a fixed multiple of \(Z_i\), and therefore \(g_i\) a fixed multiple
of \(B_i\) at both (the multiple relating \(B_i\) to \(Z_i\) is
nonzero by the first measurement). This contradiction shows that
at least three distinct \(d\)-amplitudes occur, including \(h\).

## Count the physical coordinates before interpolating

The original relation \(\mathbf d\odot\mathbf d_f=(d_f)_{18}\mathbf d\)
is the [dirty-block identity](../erk12-nineteen-late-surplus-four-three-regular-coincident-pairs/README.md).
If one \(d\)-site were forward dirty, all its sites would be dirty
and have \(w_i=0\); this would make the product stationary. Thus
all \(d\)-sites, and by (2) all \(Z\)-sites, are nondirty. Any
other dirty site at this clock has \(B_i=0\) by
\(\mathbf B\odot\mathbf d_f=0\), hence \(g_i=0\) by (3).

On the nondirty physical coordinates at \(\xi\), the original local
carrier of \(E_6\) is spanned by \(1,w,u_*\): one has
\(U=\langle d_f,u_*,Cu_*\rangle\) and the clock is fixed.
Any functional supported on these sites and annihilating their
carrier belongs to \(K^\xi\), of dimension two. Thus there are
at most five nondirty sites. On the other hand \(\mathbf d\)
annihilates \(1,w,w^2,w^3\), which have grades \(0,3,6,9\),
since \(E_9=\ker\mathbf d\). If between three and four distinct
amplitudes were occupied by \(d\), the Vandermonde matrix of these
four moments would force the \(d\)-pool at each such amplitude
to be zero. Each occupied pool would require at least two distinct
nonzero \(d\)-entries: at least six sites, which is impossible.
This proves there are exactly five nondirty physical sites, each
a \(d\)-site, of five distinct amplitudes. The genuine square
\(w^2-pw\) cannot vanish identically on these amplitudes; as it
belongs to the one nondirty \(U\)-line, the true local \(E_6\)
carrier is now exactly \(\langle1,w,w^2\rangle\).
Likewise every true column of \(E_9\) restricts to a cubic
polynomial in \(w\) on these five sites: this is the one
hyperplane orthogonal to their fourth divided difference.

With \(Q(y)\coloneqq\prod_{d_i\ne0}(y-w_i)\), the same four moment
identities and interpolation give
\[
      d_i=\frac{\delta}{Q'(w_i)},\qquad
      Z_i=\frac{\delta}
        {\nu\prod_{j\ne i,18;\ d_j\ne0}(w_i-w_j)}\quad(i\ne18)    \tag{4}
\]
for a single \(\delta\ne0\). Hence \(Z\) has four nonzero entries.
Its moments of degrees 0, 1 and 2 vanish; that of degree 3 is
\(\delta/\nu\). These are leading coefficients in two elementary
Lagrange interpolation formulas, not signs of unknown tableau weights.

For a non-18 doubled site in the prefix, first suppose
\(T-\theta\lambda\ne0\). Then \(Z_i\ne0\) and (3) with the
prefix identity give \(B_i\ne0\) and
\(g_i/B_i=(w_i-\theta)/(T-\theta\lambda)\). Thus
\[
 (T-\theta\lambda)w_i(w_i-p)=(a+\theta w_i)(T-\lambda w_i).
\]
There is in fact no unfixed second root. The first identity in
(3) at the first measurement gives \(f=T+\theta(1-\lambda)\).
From the first two identities,
\(w_i(pB_i-Tg_i)=-aZ_i\); at that same measurement this gives
\(a=-uf\), where \(u=(p-T)/(1-\lambda)\).
The difference of the two sides is exactly
\(T(w_i-f)(w_i-u)\). Equivalently the global third equation in
(3) simplifies to \(g_i(w_i-p)=(\theta-u)Z_i\).
The difference has leading coefficient \(T\ne0\). Only the two
distinct measured roots can occur. If \(T=\theta\lambda\),
instead \(B_i\ne0\) implies \(w_i=\theta\), and \(B_i=0\)
implies \(w_i=-a/\theta=u\) by (3) since \(Z_i\ne0\) and \(f=\theta\) here. Again there
are at most two amplitudes. The fifth score itself is off-double.
Therefore the other two non-18 sites lie physically before it in
forward order.

## Which sites are scored? What are their individual weights?

If \(a+\theta p=0\), the last equation of (3) permits a nonzero
\(g_i\) only when \(w_i=p\). The first measurement must be that
unique site. Its calibrated \(Z_i=(1-\lambda)B_i\) gives
\(\theta=(p-T)/(1-\lambda)\). At each of the three other non-18
sites \(B_iw_i=\theta Z_i\ne0\), so \(B_i,w_i\) are nonzero.
At the measured break \(g_i=0\), hence \(B_i=Z_i\) and \(w_i=\theta\).
If \(a+\theta p\ne0\), all four non-18 sites have nonzero \(g_i\)
and \(w_i\ne p\); a zero \(B_i\) is possible only at the single
amplitude \(-a/\theta\). There are no other scored sites at the
double (18 is silent; dirty sites have already been accounted for).

For (1) the genuine ordinary residue at the proper fixed failure
is \(p\sum_i B_i-T\sum_i g_i=\omega_\xi p\). The first identity of
(3) and \(\sum_iZ_i=0\) give \(\sum_i B_i(p-w_i)=\omega_\xi p\).
For \(k=1,2,3\) the corresponding moment with \(w_i^k\) inserted
is, by the second identity, \(-a\sum_i Z_i w_i^{k-1}
-\theta\sum_i Z_iw_i^k\). These vanish for \(k=1,2\), and the
third is \(-\theta\delta/\nu=-2\delta\). Thus on cubics \(F\)
the weights \(B_i(p-w_i)\) represent
\(\omega_\xi pF(0)-2\delta[y^3]F\). Substituting the four
cardinal cubics and using (4) gives
\(B_i(p-w_i)=\omega_\xi p\,\ell_i(0)-\theta Z_i\); the first
identity of (3) converts this into (1). In the
[stationary alternative](../erk12-nineteen-late-surplus-four-three-exceptional-stationary-fibre/README.md)
(1) follows instead from \(B_i(p-w_i)=\omega_\xi p\ell_i(0)\)
and \(B_iw_i=Tg_i\) at the four scored sites.
In particular, if any non-18 amplitude is zero, it is the
first measured one: otherwise \(\ell_{\rm first}(0)=0\) even though
\((p-T)B_{\rm first}\ne0\). In the zero case
\(B_{\rm first}=\omega_\xi p/(p-T)\) and every other non-18
site satisfies \(pB_i=Tg_i\). No division by the
yet unknown \(p-w_i\) is needed.

The dependency-free exact replay checks the finite nonzero guards
and, after common-denominator multiplication, the five- and four-node
barycentric polynomial identities with symbolic integer coefficients.
These checks accompany the written original-coordinate implications;
they are not an end-to-end Lean proof.
