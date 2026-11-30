# Seven original reverse rows with an exact zero-self quadratic

At the smaller positive Boole alias from the
[moving paired-cofactor construction](../dirk14-boole-quadratic-alias-polynomial-cofactor/README.md),
there is a real fifteen-site scalar rule integrating \(P_{13}\),
with all weights live, coupled to **seven literal chronological
reverse rows**. The first four proper rows are kept. A new fifth
proper clock is exactly \(3/5\), and the sixth proper clock is an
isolated simple root of a true **quadratic**, not a squared residual.
Its literal self coefficient is exactly zero. The seven rows
satisfy 63 actual scalar/marked read identities. The remaining
four repaired roots and the omitted coordinate are scalar sites,
not paid physical reverse rows. No actual full \(W_8\), ordinary
order-fourteen upper, or width change is claimed.

## 1. Exact reduction to zero self

Retain the physical construction through the first six reverse
rows, including the zero origin and five proper rows. The two
true weighted top laws are \(hT_5=hS_5+\alpha p\) and
\(hR_2=hS_2+\beta p\), with cubic \(S_5,S_2\), as in
the moving-cofactor packet. At the actual five proper donors,
the ordinary cubic values and \(p/h\) are independent:
the cubic is uniquely determined on the first four, and the
fifth normalized weighted pivot is nonzero. Thus a polynomial
in \(P_3\) plus a constant multiple of \(p/h\) that vanishes
on all five has both coefficients zero.

Let \(M\) be the monic hull of the six paid donors. For
\(j=0,1,2\), let \(H_j\in P_5\) interpolate their true
profiles \(X^j h\). Write \(H=H_0\), \(e=[X^5]H\ne0\),
\(\varphi=[X^5]H_1/e\), and
\[
         \Psi=H_1-\varphi H=(X-\varphi)H-eM .
\]
It has degree at most four, and \(H_2-\varphi H_1=X\Psi\)
exactly, by same-value polynomial interpolation on the six
actual donors. Use \(\widehat{\mathcal T}\) for the scalar
operator with the unweighted cubic part \(S_5\) in its top
slot. Let \(S_0=R_0, S_1=R_1\) in the marked read family
and write
\[
 C_j=S_j-\widehat{\mathcal T} H_j,\qquad
 \delta_j=\mathbf1_{j=2}\beta-\alpha[X^5]H_j,
 \qquad A_j=h C_j-JH_j+\delta_j p .
\]
For a prospective row with self \(d\) the three marked
reads are \(d E_j=A_j\), where
\(E_j=x^j h-H_j(x)\). The old six coefficients are otherwise
set by the six true scalar evaluations. Note that
\(\delta_1-\varphi\delta_0=0\) by its definition.

Put \(\kappa=C_1-\varphi C_0\in P_2\). The true old
marked identities say \(J\Psi=\kappa H+B M\) for some
affine \(B\), from divisibility on the six donors and the
degree bound. Write \(P=B/e\); substituting the formula for
\(\Psi\) gives \(J\Psi=kH-P\Psi\), where
\(k=\kappa+(X-\varphi)P\) must be constant by degree
(the nonzero leading coefficient of \(H\) is used).
With \(\lambda=1-P'\), complete integration by parts is
\[
               \lambda J^2\Psi=k JH-P J\Psi .
\]
Here the primitives are from zero, so the boundary at zero
is zero; no endpoint term at the prospective clock is omitted.

Let \(\sigma=C_2-\varphi C_1-X\kappa\in P_3\) and
\(\Gamma=\delta_2-\varphi\delta_1\). Then the key contrast is
\(A_2-(x+\varphi)A_1+\varphi x A_0=
h\sigma+J^2\Psi+\Gamma p\).
Evaluate the integrated identity on the actual five live
proper donors. At them \(JH=C_0 h+\delta_0p\),
\(J\Psi=\kappa h\), and the contrast is zero. The independent
cubic/\(p/h\) fit therefore gives the global identities
\[
            \lambda\sigma=P\kappa-k C_0,\qquad
            \lambda\Gamma=-k\delta_0 .
\]
Consequently at any prospective \(x,h\) the true contrast
satisfies
\[
 \lambda\bigl(A_2-(x+\varphi)A_1+\varphi x A_0\bigr)
            =P(A_1-\varphi A_0)-k A_0 .
\]
If the three reads hold, let \(E=h-H(x)\) and
\(\xi=(x-\varphi)h-\Psi(x)\). The left contrast of the three
self differences vanishes because \(H_2-\varphi H_1=X\Psi\).
Also \(A_1-\varphi A_0=kE-P\xi\), so
\((d+P)\xi=kE\) and \(d(P\xi-kE)=0\).
These imply \(d^2\xi=0\). At a separated clock with
\(k e M(x)\ne0\), \(\xi=0\) would give \(E=0\), whereas
\(\xi=(x-\varphi)E+eM(x)\), a contradiction. The true
seventh self is therefore zero.

For sufficiency, take \(d=0\), require
\(h=J\Psi(x)/\kappa(x)\), and set
\[
         \mathcal Q=
              \frac{(J\Psi) C_0-\kappa(JH-\delta_0p)}{M} .
\]
The numerator vanishes at the six donors and has degree at most
eight, so this is a genuine quadratic-degree gate. On its root
the first mark and the first contrast vanish. With \(\lambda\ne0\),
the exact global identity pays the final true mark as well.
This proof avoids inferring either a physical root or zero self
from an approximately squared polynomial.

## 2. Literal seventh and one linear scalar height rule

Use the fixed fifth proper \(E=3/5\) on the lower branch of
the previous true quadratic. Its discriminant and independent
weighted pivot are strictly live. The already paid literal
heads do not depend on the quadratic cofactor \(U\): their
weighted read directions are \(p\), not independently chosen
extra input ratios.

The new \(\mathcal Q\) has a simple root in
\((.47295,.47298)\), approximately \(.4729622068895962\).
Its enclosed derivative is approximately \(-.01435641855186\).
All divisions above, including \(k,e,\lambda,\kappa(x)\),
are guarded, and the prospective height is approximately
\(.01856005863548318\). The replay directly solves the seventh
physical row on the earlier six donors, appends an exact zero
self, and re-encloses all 63 primitive and marked identities.
These are six scalar inputs and three marked inputs on each of
the seven original rows, not all rooted-tree conditions.

For the scalar attachment, let \(M_+\) be the hull of the first
five proper contacts. The degree-five polynomial with leading
coefficient \(-1\) that encodes those heights is
\[
  L=-M_+ + I_4\left[x_i U(x_i)T(x_i)/h_i\right]
\]
using the notation from the moving paired-cofactor packet. The
new height equation \(h L(x)=xU(x)T(x)\) is affine in the
three coefficients of \(U\). Set its constant and linear
coefficients to \(10^{-8}\) and \(-10^{-8}\), respectively,
and solve that exact affine equation for the live quadratic
coefficient (approximately \(7.5988135195551\cdot10^{-8}\)).
The discriminant is strictly negative with positive leading
coefficient, so \(U\) is positive on the reals. The genuine
spare residue \(Q\bmod U\ne0\) is independently checked.

Now choose \(Q=I_4[p(x_i)U(x_i)/h_i]+\eta M_+\)
to make the sixth proper contact an exact root of
\(K=QT-\pi L\); \(M_+(x)T(x)\ne0\) guards this
affine solve. The other four repaired roots come from the
monic quartic obtained by removing the six exact paid
contacts. Four disjoint rational sign brackets give the simple
real roots near \(-1.26502,.166127,.658309,.885526\).
All roots and reference sites are disjoint, all scalar denominators
and weights live, and the original scalar degree-thirteen
identity and paired old-band target are replayed on this
single joint fixture.

## Replay

With SymPy and python-flint:

    python3 -B replay.py
    sha256sum -c SHA256SUMS

The only direct predecessor is the
[moving paired-cofactor replay](../dirk14-boole-quadratic-alias-polynomial-cofactor/README.md).
