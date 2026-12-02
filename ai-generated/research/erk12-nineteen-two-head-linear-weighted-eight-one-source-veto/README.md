# Weighted order eight forces two more literal tail edges

**Result.** Retain real protected strict nineteen-stage ordinary
order-twelve ERK, nonneutral \((r,q)=(2,3)\), nonzero linear
marker and actual noninvariant rank-seventeen \(E_8\).
In every earlier redundancy placement \(j=15,16,17\),
\[
                 Y_{13}\ne0,\qquad A_{14,13} A_{13,12}\ne0 .
\]
This uses the actual weighted order-eight decoder on the
literal first fourteen, not ordinary order there or weight
positivity. In the live \(j=17\) and silent \(g_{16}=0\)
cases it gives **seven** consecutive nonzero original taps
from \(A_{13,12}\) through \(A_{19,18}\), using their
separate five-edge results. The unrestricted width-nineteen
case remains open.

## 1. Consecutive vanishing decoder reads are impossible

Use the original support, weighted decoder and rank-one
primitive of the
[weighted prefix theorem](../erk12-nineteen-two-head-linear-weighted-eight-prefix-unit/README.md).
In units \(u=Y\) of the latest retained detector, let \(1,t,P,Q,X\)
be the actual distinct reverse detector clocks, with
\(P,Q,X\) at physical \(14,13,12\), and \(N=A/u,\ y=Y/u\).
The latest folded marked score is nonzero, so the per-stage
folded score/head ratios may be normalized by its true
nonzero ratio to give \(f_1=1,\ f_t=\psi\).
Write \(L(z)=(z-1)(z-t)\), \(\kappa(z)=P L(z)/L(P)\),
and use \(\mathcal P=y\mathbb R[y]_{\le3}\) for the
four-dimensional density polynomials (factor \(y\), degree
at most four). For \(\rho\in\mathcal P\) let \(p_\rho\)
be the affine interpolation of \(\rho(1),\psi\rho(t)\)
at \(1,t\), and \(T_z(\rho)=f_z\rho(z)-p_\rho(z)\)
at a true retained detector \(z\). The original
density decoder has row
\(\lambda_\rho=\bar b\,\rho(y)/f_{\rm last}^{\rm old}-s_0p_\rho(y)\),
where \(f_{\rm last}^{\rm old}\) is the unnormalized
latest folded score/head ratio. It is supported through 14,
and its read there in units \(s_{0,14}\) is \(T_P(\rho)\).
The normalization applies to the entire row, not just
its measured columns.

Let \(\lambda_j=\lambda_{y^j}\), \(1\le j\le4\).
If \(\lambda_j(14)=\lambda_{j+1}(14)=0\) for some \(j<4\),
then \(y\,p_{y^j}(y)-p_{y^{j+1}}(y)\) is a quadratic
vanishing at \(1,t,P\). The first two roots follow
from interpolation and the third from the two
genuine zero reads. Hence
\(\lambda_{j+1}=\lambda_j y\) as full supported rows.
Also the unit correction term of the true primitive
vanishes for \(\lambda_{j+1}\) since its 14-read is zero:
\(\lambda_{j+1}N=\lambda_{j+1}y/(j+2)\).
The latter row is nonzero by its paid scalar moment
for density \((Y/u)^{j+1}\), scaled by a nonzero
constant. The equality \(\lambda_{j+1}=\lambda_j y\)
makes it zero at every numerical unit.
Therefore its **latest** nonzero coefficient lies at
a nonunit. The exact primitive at that literal column
has zero advance by strictness, but a nonzero marked
right side, impossible.
Thus there is no consecutive pair of zero 14-reads
among the four \(\lambda_j\). In particular at least
two of the four 14-reads are nonzero.

## 2. Physical 13 is a nonunit and receives a literal tap

Here \(P\ne0\) by the weighted unit theorem, and
\(f_P\ne0\) by the
[third folded score](../erk12-nineteen-two-head-linear-weighted-eight-third-score/README.md).
Let the normalized tap from physical14 to 13 be
\(a=s_{0,14}N_{14,13}/s_{0,13}\).
By actual strictness the only later row in the
support of the decoder is 14. The primitive gives,
for \(j=1,\ldots,4\),
\[
       Q\,T_Q(y^j)=[(j+1)a+\kappa(Q)]T_P(y^j).                \tag{1}
\]
If \(Q=0\), then \(t\ne0\) by distinctness,
\(\kappa(0)=Pt/L(P)\ne0\), and two nonzero values of
\(T_P(y^j)\) are enough to contradict (1):
subtract the two affine equations in \(j+1\).
Thus \(Q\ne0\).

If \(a=0\), (1) expresses
\(Q f_Q Q^j-\kappa(Q) f_P P^j\) as a linear combination of
\(1,t^j\). Its constant coefficient is exactly
\[
 \frac{Q(t-Q)-\kappa(Q)(t-P)}{t-1}
                           =\frac{(Q-t)(Q-P)}{(t-1)(P-1)}\ne0 .
\]
When \(t\ne0\) the four distinct nonzero bases
\(1,t,P,Q\) give independent columns for \(j=1,\ldots,4\)
by the ordinary Vandermonde determinant with an
additional nonzero product of the bases.
When \(t=0\) its \(t^j\) term vanishes and the three
remaining nonzero bases are still independent.
The required nonzero constant is impossible in either
case. Hence \(A_{14,13}\ne0\).

## 3. At most one nonunit detector can have that sole source

The differential operator \(\mathscr D\rho=\rho+y\rho'\)
preserves \(\mathcal P\). It is the weighted primitive
multiplier \(j+1\) on every monomial \(y^j\); thus an actual
nonzero clock target \(z\), with sole possible later input
14 in the support of the decoder, satisfies
\[
 z\,T_z(\rho)=\kappa(z)\,T_P(\rho)+a_z T_P(\mathscr D\rho),
                         \quad \rho\in\mathcal P .              \tag{2}
\]
Here \(a_z\) is the corresponding actual normalized tap,
and both sides use the original primitive (2) of the
weighted prefix theorem, evaluated on raw columns.
Let
\(\mathcal M=\ker T_P\cap\ker(T_P\mathscr D)\subset\mathcal P\),
of dimension at least two. Every such target \(z\ne0\)
therefore satisfies \(f_z\rho(z)=p_\rho(z)\) for all
\(\rho\in\mathcal M\).

There exist \(\rho,\sigma\in\mathcal M\) with nonzero
cross polynomial \(p_\sigma\rho-p_\rho\sigma\).
Here are all rank guards for that assertion.

* First, interpolation is not identically zero on
  \(\mathcal M\). If it were, every \(\rho\in\mathcal M\)
  would vanish at \(1,P\), since \(f_P\ne0\), as well
  as at zero. If \(t\ne0,\psi\ne0\) it would also
  vanish at \(t\), leaving dimension at most one.
  Otherwise (either \(t=0\) or \(\psi=0\))
  the three-root space has dimension two and would
  equal \(\mathcal M\). Apply \(T_P\mathscr D\)
  to \(\rho_0=y(y-1)(y-P)\) and \(y\rho_0\).
  Their interpolating values at \(t\) are zero
  (for \(t=0\), both transformed polynomials vanish
  there); their derivative readings at 1 are equal.
  Their defects at \(P\) differ by
  \(f_P P(P-1)\rho'_0(P)\ne0\), impossible.
* Now assume all cross polynomials vanish. Choose
  \(\rho\) with nonzero interpolant; vanishing with it
  would force every member of the interpolation kernel
  to be the zero polynomial. Thus the affine interpolation
  on \(\mathcal M\) is injective and has rank two, and
  in particular \(t,\psi\ne0\).
  The two independent affine interpolants are coprime,
  so their cross equality gives
  \(\mathcal M=H\mathbb R[y]_{\le1}\) for a common actual
  polynomial \(H\) of degree at most three.
  Because the affine factors are independent, evaluation
  gives \(H(0)=0,\ H(1)=1,\ H(t)=1/\psi,\ H(P)=1/f_P\).
  These three nonzero values are especially important:
  for any affine \(\ell\), in \(T_P\mathscr D(H\ell)\)
  the \(yH\ell'\) term cancels exactly by affine
  interpolation, since the scores multiply \(H\) to one
  at \(1,t,P\). The remaining term requires interpolation of
  \(s(y)\ell(y)\) at those three nodes, where
  \(s(y)=1+yH'(y)/H(y)\) at the nodes.
  Choosing \(\ell=y-1\) and \(\ell=y-t\) shows that
  \(s(1)=s(t)=s(P)\). Thus \(yH'-mH\) for
  \(m=s(P)-1\) vanishes at \(0,1,t,P\) in degree at most
  three. It is identically zero; comparison of coefficients
  over the reals gives \(H=y^m\) for an integer \(1\le m\le3\).
  In particular the two consecutive monomial densities
  \(y^m,y^{m+1}\) lie in \(\mathcal M\), against §1.

Take a nonzero cross polynomial as just earned.
Its degree is at most five, and it vanishes at \(0,1,t,P\).
If \(t=0\), the two root counts at zero are still valid
with multiplicity: each density and each affine interpolant
is separately divisible by \(y\) since \(p_\rho(t)=0\).
It also vanishes at **every** target in (2) by the actual
score identity. Thus two distinct nonzero targets
distinct from \(1,t,P\) are impossible by degree counting.

## 4. Apply that restriction to physical 12

If \(A_{13,12}=0\) and \(X\ne0\), then 13 and 12 are
two distinct nonunit targets of exactly the kind in
§3: inside the actual decoder support through 14,
their only possible later input is 14.
This has just been excluded.
If \(X=0\), distinctness implies \(t\ne0\).
When the 13-tap into 12 is zero, its four genuine equations
are instead
\[
      [(j+1)a_{14,12}+\kappa(0)] T_P(y^j)=0
                             \quad (1\le j\le4)
\]
with \(a_{14,12}\) the normalized physical tap.
At least two true \(T_P(y^j)\) are nonzero by §1,
while \(\kappa(0)=Pt/L(P)\ne0\), again impossible.
Thus \(A_{13,12}\ne0\) in all cases.

For clarity, this does **not** exclude a unit \(X=0\)
with both later taps active. In that remaining event
at least two of the \(T_P(y^j)\) must vanish:
eliminate \(T_Q(y^j)\) by (1) in the column12 equation
and the factor on \(T_P(y^j)\) is quadratic in \(j+1\),
with nonzero constant \(\kappa(0)\).
The zeros can only be \(j=1,4\). Consecutive pairs are
already impossible; a pair with gap two would give
\(p_{y^j}(y)y^2-p_{y^{j+2}}(y)\) zero at \(1,t,P,Q\),
because both weights also vanish at 13 by (1).
Its degree is at most three, making the later row a
clock-mark of the earlier, and hence impossible by
the same exact primitive argument as §1.
The surviving gap-three condition is not a complete exit.

Together with the literal adjacent-edge packets for
[silent j16](../erk12-nineteen-two-head-linear-noninvariant-silent-sixteen-fifth-edge/README.md)
and [live j17](../erk12-nineteen-two-head-linear-noninvariant-live-seventeen-adjacent/README.md),
this gives the asserted seven-edge paths within their
stated scopes. The generic proof of the two new edges
does not require these earlier edge hypotheses.
[replay.py](replay.py) checks the elementary polynomial
and linear-system scale identities; the rank and
chronology argument is written, with no native Lean claim.
