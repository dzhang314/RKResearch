# A late weighted pole in a live-pool triple forces six distinct strict tail rows

**Exact scope.** Take the original real ordinary width-twenty
DIRK14 tuple \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\)
with \(\dim U=0,\ f_5=3\), strict cyclic support
\(R=\operatorname{supp}\xi\), hidden cubic, and an active
affine zero of the true \(M_2\) generator at a live-\(\xi\)-pool
physical triple of clock \(\rho\). We cover two exterior
allocations: two ordinary weighted cleans with a literal
exterior ghost, or three ordinary weighted cleans including
the literal weighted origin. Let \(a,t\) be the two proper
exterior cleans ordered physically, and let \(\omega\) be
the unique ordinarily weighted pole raw. Assume physical
\(a<t<\omega\) and both unweighted pole peers strictly
before \(t\). These are earned for the relevant late-pole
residuals of the
[two-clean theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-reverse-complete/README.md)
and [weighted-origin dispatch](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-three-clean-weighted-origin-partial/README.md).

With numerical \(t\ne1\), at least six actual raws are strictly
after \(t\). When there are exactly six, all six column-\(t\)
taps are nonzero in the signed barycentric form below. The
two-clean fixed Gauss case and the three-clean fixed
\(\Lambda=0\) case also force the individual pole tap
\(A_{\omega,t}\ne0\) at any tail length. The three-clean numerical
\(t=1\) case has a separate conclusion: \(A_{tt}=A_{\omega,t}=0\)
at any tail length, and the entire actual column \(t\) is zero
if at most six rows follow it. This last case is not excluded.

## 1. The original suffix and its true signed moments

Use the [active-pole census](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-active-pole-census/README.md)
and the [common hidden-cubic flags, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md#1-common-hidden-cubic-and-raw-versus-pool-bounds).
The four exterior raws are the literal origin \(O\), the unique
nonfirst unweighted exterior axis \(s\), and cleans \(a,t\).
The actual nonzero cubic \(g=Ac^{\odot2}-c^{\odot3}/3\)
spans \(K_0=\mathbb R e_s\).
At the first actual nonzero clock \(d\), all strict predecessor
clocks are zero, so true \(C(2)\) makes its diagonal \(d/2\)
and gives \(g=d^3/6\ne0\) there. This first proper row is
therefore \(s\), strictly before \(a,t\).
Consequently every strict suffix raw after \(t\) is in \(R\),
with nonzero \(\xi\)-entry. All thirteen off-pole \(R\) raws
are singleton at distinct clocks, and only \(\omega\) of the
pole triple lies in the suffix. Thus all suffix clocks are
distinct. An additional actual \(R\) origin or a coincidence
with an earlier exterior clock does not add a repetition
inside this suffix.

The actual exterior axis \(e_t\) lies in \(E_7\). The column
\(Ae_t\) lies in \(E_8\) and is killed by the
true \(M_5=\operatorname{Ann}E_8=\xi\mathcal P_4(C)\).
Its earlier entries are zero by triangularity and \(\xi_t=0\).
Thus for the original strict suffix \(S=\{\ell:\ell>t\}\),
\[
                     \sum_{\ell\in S}\xi_\ell A_{\ell,t}c_\ell^k=0
                         \qquad(0\le k\le4).
\tag{1}
\]
These are signed, not ordinary, moments. The same
Vandermonde mechanism as in the
[zero-pool double tail](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-interleaved-moving-six-tail-cap/README.md)
now uses all the original live-triple support guards.
If \(|S|\le5\), every \(A_{\ell,t}\) for \(\ell\in S\) is zero.
If \(|S|=6\), put \(\Omega_S(X)=\prod_{\ell\in S}(X-c_\ell)\).
The interpolation coefficient of degree five shows that the
rank-five nullspace of (1) is spanned by \(1/\Omega_S'(c_\ell)\).
Therefore
\[
              \xi_\ell A_{\ell,t}=\kappa/\Omega_S'(c_\ell)
                              \qquad(\ell\in S)
\tag{2}
\]
for a scalar \(\kappa\), without yet asserting it is nonzero.

## 2. Why a zero actual suffix is impossible away from numerical one

The actual reverse contrast in either parent is
\(h=b\odot P(c)-\xi T_3(C)\in b\odot P(c)+M_4\).
It has scalar model \(P\) of degree at most four and physical
support only on the ordinarily weighted exterior cleans and
\(\omega\). Here \(P(t),P(\rho),b_t,b_\omega\ne0\) are paid
by the nominal profile and the ordinary-weight ingress.
Its signed term is zero at all pole raws by \(T_3(\rho)=0\).
In particular the only strict later possible support after
\(t\) is the actual weighted \(\omega\), whose entry is
\(b_\omega P(\rho)\ne0\).

Write \(B=A^\mathsf{T}\), \(D=I-C\), and
\(\mathcal J p(x)=\int_x^1 p\). The exact reverse step of the
parents spends \(j+1+(12-j)=13\) at reverse grade \(j\).
It sends the scalar model to \(\mathcal J p\), advances
\(M_j\) to \(M_{j+1}\), and \(D\) advances the clock model by
\(1-x\). Therefore \((DB-BD-B^2)h\in M_6\) by the
reverse integral identity. Both \(M_5,M_6\) are supported
on \(R\), and thus vanish at exterior \(t\).

If the entire strict suffix column \(t\) vanishes, row \(t\)
of \(B\) has just its diagonal, on every input (also \(Bh\)).
Its commutator entry is then \(-A_{tt}^2h_t=0\), and
\(h_t=b_tP(t)\ne0\) gives \(A_{tt}=0\). This uses a zero
physical column, not an assertion that \(h_\omega=0\).
The true reverse reads of \(h,Dh\) at \(t\) consequently
give \(\mathcal J P(t)=\mathcal J[(1-X)P](t)=0\).
In the two-clean allocation these exact *numerical* operands
are excluded by §§2–3 of the two-clean parent (including
center receiver \(1/2\)). In the weighted-origin allocation
they are excluded when \(\Lambda=0\) by the largest-root
Eisenstein argument and when \(\Lambda\ne0,\ t\ne1\) by the
full-degree reverse p131 norms, both in §3 of its parent.
Neither import uses the former physical location of
\(\omega\): the zero column has now repaid the two reads.

Therefore whenever numerical \(t\ne1\), (1) requires
\(|S|\ge6\), equivalently the physical index of \(t\) is at
most fourteen. If exactly six, \(\kappa=0\) in (2) would
give the already excluded zero suffix; hence \(\kappa\ne0\)
and every actual tail tap is nonzero. In particular this
does not assume any ordinary weight at the other five tail
rows, or any sign of a diagonal.

## 3. Actual diagonal and pole tap, with the numerical-one case separated

Independently of suffix length, apply the original true
reverse primitives of \(h\) (grade four) and
\((C-\rho I)h\) (grade five) at the exterior \(t\).
The latter kills the only later actual support.
Since the resulting \(M_5,M_6\) errors vanish at \(t\),
\[
 \begin{aligned}
 b_t\mathcal J P(t)&=A_{tt}b_tP(t)+A_{\omega,t}b_\omega P(\rho),\\
 b_t\mathcal J[(X-\rho)P](t)&=(t-\rho)A_{tt}b_tP(t).
 \end{aligned}
\tag{3}
\]
Eliminating the diagonal, with the actual \(t-\rho\ne0\),
gives
\[
 b_t\mathcal J[(t-X)P](t)
                    =(t-\rho)A_{\omega,t}\,b_\omega P(\rho).
\tag{4}
\]
If numerical \(t=1\), both left sides of (3) are zero.
Thus the actual \(A_{tt},A_{\omega,t}\) are zero at any tail
length. If \(|S|\le5\), (1) gives the entire zero column;
if \(|S|=6\), the zero \(\omega\) entry in (2) forces
\(\kappa=0\) and again the entire column is zero. At \(t=1\)
the normalized reverse norms are not used, and this gives
no exclusion.

For a weighted-origin fixed \(\Lambda=0\) role,
\(\mathcal J[(t-X)P](t)\ne0\) at every tail length.
Indeed \(H/2\) is Eisenstein at \(7\) as in the parent;
conjugate \(t\) to its largest root. The monic complementary
cubic is then strictly positive on \((t,1)\), and \(t-X\)
is strictly negative there. The actual scalar equation is
rational in roots, so no weight is conjugated.

For the two-clean fixed Gauss profile at \(t\ne1/2\),
the same argument uses the noncentral degree-six Eisenstein
polynomial \(G(Y)=429Y^6-693Y^4+315Y^2-35\) in the
two-clean parent, and the complementary monic quartic.
For \(t=1/2\), let \(p(Y)=2^4 P((Y+1)/2)\), and
\(u=2a-1,\ v=2\rho-1\). A zero left side in (4) would
give \(\int_0^1 y\,p(y)\,dy=0\), up to the nonzero
factor \(-2^{-6}\). The simultaneous sign automorphism
proved in the two-clean parent gives the same for
\(p(-y)\). Thus for the even part \(y^4+c_2 y^2+c_0\),
\[
                         2+3c_2+6c_0=0 .
\tag{5}
\]
The three squared roots of \(G\) are each degree three,
with sum \(A=21/13\), product \(Q=35/429\).
If the omitted pair is opposite, with square \(\tau\),
then \(c_2=\tau-A,\ c_0=Q/\tau\).
Equation (5) would make \(\tau\) satisfy the nonzero rational
quadratic \(3\tau^2+(2-3A)\tau+6Q=0\), impossible.
If the omitted squares differ, denote the third square
by \(w\). Then \(p(Y)=(Y^2-w)(Y+u)(Y+v)\), and
\(c_2=uv-w,\ c_0=-wuv\).
Squaring the consequence \(3uv(1-2w)=3w-2\) of (5),
using \(u^2v^2=Q/w\), gives
\[
                   429w(3w-2)^2-315(1-2w)^2=0 .
\]
Subtract \(9(429w^3-693w^2+315w-35)\); the remainder
is \(w(141-171w)\ne0\) by the true nonzero cubic-degree
root. This excludes the centered zero in (4) too,
without division by \(1-2w\). By (4) the pole tap is
therefore nonzero at every tail length in either fixed
family. Only when exactly six and away from numerical one
does this proof assert the full six-entry profile is live.

This is a necessary physical restriction, not an exclusion
of tails of length six or more, or a new unrestricted
stage bound. There is no numerical replay in this proof.
