# The actual \(E_7\) kernel excludes moving cleans 8,12 and a pole after 14

**Exact scope.** Use the real ordinary width-twenty DIRK14 tuple
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), hidden cubic, strict support
\(R=\operatorname{supp}\xi\), active affine pole at \(\rho\),
and live signed pole triple of the
[moving weighted-origin stage-window](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-stage-window/README.md).
The actual ordinarily weighted exterior rows are \(O,a,t\),
with literal weighted origin \(O\); the unique ordinarily weighted
pole \(\omega\) follows \(t\), and its two ordinarily unweighted
peers \(i,j\) precede \(t\). Assume \(\Lambda\ne0\), no nominal
\(a,t,\rho\) numerical one, physical \(a=8,\ t=12\),
and physical \(\omega\ge15\). This placement is impossible.
The proof uses only the diagonal of the original row 13,
not any claim that its entire commutator row vanishes.

## 1. The two actual prefix kernels

Put \(d=c_{13}\), the clock at actual row 13. By
[the terminal restriction, §4](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-stage-eight-terminal-pole-restrictions/README.md#4-a-strict-e_6-mark-for-physical-t12-and-omega-ge15),
there is a nonzero original \(f\in E_6\) vanishing through
actual row 12, and \(A_{13,13}=0\). Its data in
[the strict crop construction](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-stage-eight-twelve-thirteen-crop/README.md#1-exact-strict-prefix-kernel-and-restoration-at-the-weighted-pole)
are \(f=Q(c)+vD(C)+z\), where \(Q+PD=W_6\), \(\deg Q\le6\),
\(\deg D\le2\), \(z\in Z=\mathbb R e_s+\mathbb R z_\rho\).
Here \(W_6\) is the monic hull of the six off-pole \(R\)
singleton clocks before \(t\); \(P\) is the complementary
quartic with \(P(0)P(a)P(t)P(\rho)\ne0\).
Both \(i,j\) are before \(a\); \(v=P(c)\) at off-pole \(R\),
and \(v,Z\) vanish on \(O,a,t,\omega\).
The signed sum at \(i,j\) is
\(\xi_i v_i+\xi_j v_j=S P(\rho)\), with
\(S=\xi_i+\xi_j+\xi_\omega\ne0\), and \(z_\rho\) is
supported on \(i,j\) with signed sum zero.
Row 13 is another off-pole \(R\) singleton, so
\(d\ne\rho\) and \(W_6(d)\ne0\). It is not necessary
to suppose that \(d\) differs from the exterior clocks.

The actual grade-seven band is
\[
 E_7=\mathcal P_7(c)+F_7,\qquad F_7=Z+v\mathcal P_3(C)
\]
by the stage-window ingress. Consider
\(g=q(c)+vD_3(C)+z'\in E_7\) zero on the entire physical
prefix through row 13. The polynomial \(q+PD_3\) of
degree at most seven is zero at the seven distinct
off-pole \(R\) labels in that prefix. Hence it is a
scalar multiple of \((X-d)W_6(X)\).
For a given such polynomial, the three actual
exterior zeros fix \(q(0)=q(a)=q(t)=0\) and thus fix
\(D_3\) at \(0,a,t\), since \(P\) is nonzero there.
The actual signed zero at \(i,j\) fixes its fourth value:
\[
    0=S_{12}(q+PD_3)(\rho)+\xi_\omega P(\rho)D_3(\rho),
    \qquad S_{12}=\xi_i+\xi_j .
\]
Its coefficient is nonzero, independently of any off-pole
ordinary weights. The four interpolation nodes \(0,a,t,\rho\)
are distinct. Once \(D_3,q\) are fixed, \(z'\) is determined
by the two pole raws and the separate actual row \(s\);
restriction of \(Z\) to \(s,i,j\) is injective.
In particular a zero polynomial \(q+PD_3\) gives \(g=0\).
The kernel through row 13 therefore has dimension at most one.

It contains \((C-dI)f\) by the genuine grade step
\(CE_6\subset E_7\) and the actual zero prefix. This
vector is nonzero: the strict crop formula gives
\(f_\omega=(S/\xi_\omega)W_6(\rho)\ne0\), and
\(\rho-d\ne0\). That expression for \(f_\omega\)
uses only the actual two earlier pole values and
\(v,Z=0\) at \(\omega\), not adjacency.
Thus the kernel is exactly \(\mathbb R(C-dI)f\).
Triangularity and \(A_{13,13}=0\) give \(Af=0\) on
the same prefix. Since \(Af\in E_7\), globally
\[
                         Af=u(C-dI)f
\tag{1}
\]
for a real scalar \(u\).

## 2. Exact scalar model transport and its contradiction

The grade-seven polynomial component here is an actual
rooted-order model, not a fit on the prefix. For clarity,
if \(q(c)\in F_7\) for \(\deg q\le7\), the original
order-fourteen pairing against \(b\odot c^{\odot j}\),
\(0\le j\le6\), gives
\(\int_0^1 q(X)X^j\,dX=0\): a true pure grade-seven
error is annihilated in grades \(7+j\le13\), and the
ordinary scalar moments are exact in the same range.
Thus \(q\) is a multiple of the shifted Legendre \(L_7\).
At the actual first zero \(O\), all pure values vanish,
so \(q(0)=0\) and \(q=0\) because \(L_7(0)\ne0\).
Consequently the polynomial component modulo true \(F_7\)
is unique. The true grade steps \(AF_6,CF_6\subset F_7\)
and the bush errors
\[
       A c^{\odot j}-c^{\odot(j+1)}/(j+1)\in F_{j+1},
                          \qquad 0\le j\le6 ,
\]
give the two polynomial components in (1) as \(JQ\) and
\(u(X-d)Q\), respectively, where \(JQ(X)=\int_0^X Q\).
In particular
\[
                           JQ=u(X-d)Q .
\tag{2}
\]

Here \(Q\ne0\). Otherwise \(Q+PD=W_6\) and the actual
signed relation at \(i,j\) give \(D(\rho)=0\);
the earlier live off-pole heads give at least two more
distinct roots of \(D\). There are at least four live
ones by the terminal restriction, though two suffice.
The quadratic \(D\) would be zero, impossible since
\(W_6\ne0\). Moreover \(Q(0)=Q(a)=Q(t)=0\) at the
three actual exterior zeros of \(f\).

If \(u=0\), (2) directly gives \(Q=0\), impossible.
Otherwise let \(n=\deg Q\); comparison of leading
coefficients gives \(u=1/(n+1)\).
Differentiate (2) to obtain
\((X-d)Q'=nQ\). In powers of \(X-d\), every
coefficient of degree other than \(n\) is zero.
Thus \(Q\) is a nonzero multiple of \((X-d)^n\);
it cannot have the three distinct roots \(0,a,t\),
even if \(d\) equals one of them. This contradiction
excludes exactly the stated \((8,12,\omega\ge15)\)
placement. No arithmetic replay was run.
